import argparse
import hashlib
import os
import subprocess
import sys
import tomllib

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.dirname(os.path.dirname(SCRIPT_DIR))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import verify_security_crypto_mutants as vscm

LOCAL_STV = os.path.join(REPO_ROOT, "security", "local_pkg_perm", "src", "lib.stv")
HASH_CH = chr(35)
SLASH2 = "/" + "/"
BOPEN = "/" + "*"
BCLOSE = "*" + "/"
DASHDASH = "-" + "-"
LOPEN = "/" + "-"


def err_variant(name):
    return vscm.StvVariant("Result", "Err", vscm.StvVariant("LocalSecError", name, None))


def check_hygiene():
    r = subprocess.run(
        [sys.executable, os.path.join(REPO_ROOT, "tools", "lint_stave.py"), "security/local_pkg_perm"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"lint_stave failed:\n{r.stdout}\n{r.stderr}"
    for p in (LOCAL_STV, os.path.abspath(__file__)):
        txt = vscm.read_text(p)
        for lineno, line in enumerate(txt.splitlines(), 1):
            assert SLASH2 not in line, f"line comment in {p}:{lineno}"
            assert BOPEN not in line and BCLOSE not in line, f"block comment in {p}:{lineno}"
            assert HASH_CH not in line, f"hash comment in {p}:{lineno}"
            assert DASHDASH not in line, f"dash-dash in {p}:{lineno}"
            assert LOPEN not in line, f"lean comment in {p}:{lineno}"


def py_bundle_digest(app_id, version_code, manifest, dex_payload, elf_payload):
    manifest_b = bytes(manifest)
    dex_b = bytes(dex_payload)
    elf_b = bytes(elf_payload)
    h = hashlib.sha384()
    h.update(b"BRBND001")
    h.update(app_id.to_bytes(4, "little"))
    h.update(version_code.to_bytes(8, "little"))
    h.update(len(manifest_b).to_bytes(8, "little"))
    h.update(manifest_b)
    h.update(len(dex_b).to_bytes(8, "little"))
    h.update(dex_b)
    h.update(len(elf_b).to_bytes(8, "little"))
    h.update(elf_b)
    return h.digest()


def build_local_bundle(seed, app_id, version_code, manifest, dex_payload, elf_payload, magic=0x31444E4244455242, scheme=0x42525051, embed_digest=False):
    digest = py_bundle_digest(app_id, version_code, manifest, dex_payload, elf_payload)
    pk, sig = vscm.py_ml_dsa_87_keygen_sign(seed, digest)
    raw = bytearray()
    raw.extend(magic.to_bytes(8, "little"))
    raw.extend(scheme.to_bytes(4, "little"))
    raw.extend(pk)
    raw.extend(sig)
    if embed_digest:
        raw.extend(digest)
    return list(raw), list(pk), list(hashlib.sha384(pk).digest()), list(sig), list(digest)


def build_packed_bundle(seed, app_id, version_code, manifest, dex_payload, elf_payload, magic=0x31444E4244455242, scheme=0x42525051):
    digest = py_bundle_digest(app_id, version_code, manifest, dex_payload, elf_payload)
    pk, sig = vscm.py_ml_dsa_87_keygen_sign(seed, digest)
    raw = bytearray()
    raw.extend(magic.to_bytes(8, "little"))
    raw.extend(scheme.to_bytes(4, "little"))
    raw.extend(pk)
    raw.extend(sig)
    raw.extend(app_id.to_bytes(4, "little"))
    raw.extend(version_code.to_bytes(8, "little"))
    raw.extend(len(manifest).to_bytes(8, "little"))
    raw.extend(len(dex_payload).to_bytes(8, "little"))
    raw.extend(len(elf_payload).to_bytes(8, "little"))
    raw.extend(manifest)
    raw.extend(dex_payload)
    raw.extend(elf_payload)
    return list(raw), list(pk), list(hashlib.sha384(pk).digest()), list(sig), list(digest)


def init_tables(loc, dev_pk):
    reg = loc.call("empty_app_registry", [])
    loc.call("registry_init", [reg])
    perms = loc.call("empty_perm_table", [])
    loc.call("perm_table_init", [perms])
    pickers = loc.call("empty_picker_table", [])
    loc.call("picker_table_init", [pickers])
    qtab = loc.call("empty_quarantine_table", [])
    assert loc.call("pkg_quarantine_table_init", [qtab, dev_pk]).tag == "Ok"
    return qtab, reg, perms, pickers


def sign_aot_seal(loc, qtab, slot, aot_digest, seg_flags, dev_seed):
    tr = loc.call("pkg_aot_seal_transcript_sha384", [qtab, slot, aot_digest, seg_flags]).value
    pk, sig = vscm.py_ml_dsa_87_keygen_sign(dev_seed, bytes(tr))
    return list(pk), list(sig)


def sign_aot_seal_elf(loc, qtab, slot, aot_digest, elf_p_flags, dev_seed):
    prot_flags = [loc.call("pkg_elf_pflags_to_prot", [f]) for f in elf_p_flags]
    return sign_aot_seal(loc, qtab, slot, aot_digest, prot_flags, dev_seed)


def check_no_unauthenticated_pub_seal(loc):
    assert "pkg_record_aot_verification_inner" in loc.fns
    assert loc.fns["pkg_record_aot_verification_inner"][3] is False
    src = vscm.read_text(LOCAL_STV)
    assert "pub fn pkg_record_aot_verification_inner" not in src
    for fn_name in ("pkg_record_aot_verification", "pkg_record_aot_verification_elf", "pkg_record_aot_verification_mldsa87"):
        assert loc.fns[fn_name][3] is True
        params = [p[0] for p in loc.fns[fn_name][0]]
        assert "device_pk" in params and "device_sig" in params
    init_params = [p[0] for p in loc.fns["pkg_quarantine_table_init"][0]]
    assert init_params == ["qtab", "device_pk"]


def make_vectors():
    dev_seed = bytes(range(40, 72))
    dev_pk, _ = vscm.py_ml_dsa_87_keygen_sign(dev_seed, b"dev-init")
    dev_key = list(hashlib.sha384(dev_pk).digest())

    manifest = b"pkg=com.brace.test;ver=1"
    dex = b"dex\n035\x00" + b"DEXCODE_TEST_PAYLOAD"
    elf = b"\x7fELF\x02\x01\x01\x00" + b"AOT_ELF_PAYLOAD"
    aot_digest = list(hashlib.sha384(elf).digest())

    seed_a = bytes(range(1, 33))
    seed_b = bytes(range(101, 133))

    b1, pk1, sd1, sig1, bd1 = build_local_bundle(seed_a, 101, 1, manifest, dex, elf)
    b1_emb, _, _, _, _ = build_local_bundle(seed_a, 101, 1, manifest, dex, elf, embed_digest=True)
    b2, _, _, _, _ = build_local_bundle(seed_a, 101, 2, b"pkg=com.brace.test;ver=2", dex, elf)
    b2_bad_signer, _, _, _, _ = build_local_bundle(seed_b, 101, 2, b"pkg=com.brace.test;ver=2", dex, elf)
    b1_rollback, _, _, _, _ = build_local_bundle(seed_a, 101, 1, b"pkg=com.brace.test;ver=1", dex, elf)
    b_packed, _, _, _, _ = build_packed_bundle(seed_a, 102, 1, manifest, dex, elf)

    return {
        "dev_seed": dev_seed,
        "dev_pk": list(dev_pk),
        "dev_key": dev_key,
        "manifest": list(manifest),
        "dex": list(dex),
        "elf": list(elf),
        "aot_digest": aot_digest,
        "alt_aot_digest": list(hashlib.sha384(b"DIFFERENT_AOT_ELF").digest()),
        "seed_a": seed_a,
        "seed_b": seed_b,
        "b1": b1,
        "b1_emb": b1_emb,
        "sd1": sd1,
        "b2": b2,
        "b2_bad_signer": b2_bad_signer,
        "b1_rollback": b1_rollback,
        "b_packed": b_packed,
    }


def run_golden_and_negative_vectors(loc, vec):
    assert loc.consts["INSTALLER_CONFIRM_DWELL_MS"] == 1500
    assert loc.consts["LOCAL_DEV_BUNDLE_MAGIC"] == 0x31444E4244455242
    assert loc.consts["CNSA2_ML_DSA_87_SCHEME_ID"] == 0x42525051

    check_no_unauthenticated_pub_seal(loc)

    qtab, reg, perms, pickers = init_tables(loc, vec["dev_pk"])

    res_begin = loc.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000])
    assert res_begin.tag == "Ok"
    slot = res_begin.value
    assert loc.call("quarantine_table_count", [qtab]) == 1
    e0 = loc.call("quarantine_table_entry", [qtab, slot]).value
    assert loc.call("quarantine_entry_occupied", [e0]) is True
    assert loc.call("quarantine_entry_committed", [e0]) is False
    assert loc.call("quarantine_entry_sealed", [e0]) is False
    assert loc.call("quarantine_entry_aot_verified", [e0]) is False
    assert loc.call("quarantine_entry_signer_digest", [e0]) == vec["sd1"]

    assert loc.call("grant_scoped_perm", [perms, reg, 101, loc.consts["PERM_CAMERA"], loc.consts["GRANT_ONE_TIME"], loc.consts["APP_STATE_FOREGROUND"]]) == err_variant("AppNotInstalled")
    assert loc.call("picker_table_insert", [pickers, reg, 101, 9001]) == err_variant("AppNotInstalled")
    assert loc.call("grant_scoped_perm_unquarantined", [perms, reg, qtab, 101, loc.consts["PERM_CAMERA"], loc.consts["GRANT_ONE_TIME"], loc.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")
    assert loc.call("mint_picker_cap_unquarantined", [pickers, reg, qtab, 101, 9001]) == err_variant("QuarantinePending")

    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 3000, True]) == err_variant("UnverifiedAot")

    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("QuarantinePending")

    dpk, dsig = sign_aot_seal(loc, qtab, slot, vec["aot_digest"], [5, 1, 3], vec["dev_seed"])
    assert dpk == vec["dev_pk"]
    bad_dsig = list(dsig)
    bad_dsig[0] ^= 0x01
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], [0] * 2592, dsig]) == err_variant("InvalidDeviceSealKey")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], dpk, [0] * 4627]) == err_variant("SignatureNotVerified")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], dpk, bad_dsig]) == err_variant("SignatureNotVerified")
    raw_aot_pk, raw_aot_sig = vscm.py_ml_dsa_87_keygen_sign(vec["dev_seed"], bytes(vec["aot_digest"]))
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], list(raw_aot_pk), list(raw_aot_sig)]) == err_variant("SignatureNotVerified")
    alt_pk, alt_sig = vscm.py_ml_dsa_87_keygen_sign(vec["seed_b"], bytes(vec["aot_digest"]))
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], list(alt_pk), list(alt_sig)]) == err_variant("DeviceSealMismatch")

    assert loc.call("pkg_record_aot_verification", [qtab, slot, [0] * 48, [5, 1, 3], dpk, dsig]) == err_variant("ZeroAotDigest")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [], dpk, dsig]) == err_variant("MissingExecutableSegment")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [0], dpk, dsig]) == err_variant("MissingExecutableSegment")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [1, 3], dpk, dsig]) == err_variant("MissingExecutableSegment")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [4], dpk, dsig]) == err_variant("MissingExecutableSegment")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [7], dpk, dsig]) == err_variant("WxViolation")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [6], dpk, dsig]) == err_variant("WxViolation")
    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [0x15], dpk, dsig]) == err_variant("WxViolation")
    assert loc.call("pkg_record_aot_verification_elf", [qtab, slot, vec["aot_digest"], [3, 4], dpk, dsig]) == err_variant("WxViolation")
    assert loc.call("pkg_record_aot_verification_elf", [qtab, slot, vec["aot_digest"], [7, 4], dpk, dsig]) == err_variant("WxViolation")

    assert loc.call("pkg_record_aot_verification", [qtab, slot, vec["aot_digest"], [5, 1, 3], dpk, dsig]).tag == "Ok"
    e1 = loc.call("quarantine_table_entry", [qtab, slot]).value
    assert loc.call("quarantine_entry_aot_verified", [e1]) is True
    assert loc.call("quarantine_entry_sealed", [e1]) is True
    assert loc.call("quarantine_entry_committed", [e1]) is False
    assert loc.call("quarantine_entry_seal_scheme_id", [e1]) == 0x42525051
    assert loc.call("quarantine_entry_seal_sig_digest", [e1]) != [0] * 48

    saved_sig_digest = list(qtab.entries[slot].seal_sig_digest)
    qtab.entries[slot].seal_sig_digest = [0] * 48
    assert loc.call("pkg_quarantine_verify_aot_digest", [qtab, slot, vec["aot_digest"]]) == err_variant("UnverifiedAot")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 3000, True]) == err_variant("UnverifiedAot")
    qtab.entries[slot].seal_sig_digest[0] = 1
    assert loc.call("pkg_quarantine_verify_aot_digest", [qtab, slot, vec["aot_digest"]]) == err_variant("DeviceSealMismatch")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 3000, True]) == err_variant("DeviceSealMismatch")
    qtab.entries[slot].seal_sig_digest = saved_sig_digest

    assert loc.call("pkg_quarantine_verify_aot_digest", [qtab, slot, vec["aot_digest"]]).tag == "Ok"
    assert loc.call("pkg_quarantine_verify_aot_digest", [qtab, slot, vec["alt_aot_digest"]]) == err_variant("AotDigestMismatch")
    assert loc.call("pkg_quarantine_commit_checked", [qtab, reg, perms, pickers, slot, vec["alt_aot_digest"], 3000, True]) == err_variant("AotDigestMismatch")

    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 2499, True]) == err_variant("InsufficientDwell")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 999, True]) == err_variant("InsufficientDwell")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 0, True]) == err_variant("InsufficientDwell")
    assert loc.call("pkg_quarantine_sample_surface", [qtab, slot, 1500, True]).tag == "Ok"

    slot_occ = loc.call("pkg_quarantine_begin", [qtab, reg, 190, 1, build_local_bundle(vec["seed_a"], 190, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
    dpk_o, dsig_o = sign_aot_seal(loc, qtab, slot_occ, vec["aot_digest"], [5, 1, 3], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification", [qtab, slot_occ, vec["aot_digest"], [5, 1, 3], dpk_o, dsig_o]).tag == "Ok"
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot_occ, 2500, False]) == err_variant("UiOccluded")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot_occ, 2600, True]) == err_variant("UiOccluded")
    assert loc.call("pkg_quarantine_abort", [qtab, slot_occ]).tag == "Ok"

    slot_samp = loc.call("pkg_quarantine_begin", [qtab, reg, 191, 1, build_local_bundle(vec["seed_a"], 191, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
    dpk_sp, dsig_sp = sign_aot_seal(loc, qtab, slot_samp, vec["aot_digest"], [5, 1, 3], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification", [qtab, slot_samp, vec["aot_digest"], [5, 1, 3], dpk_sp, dsig_sp]).tag == "Ok"
    assert loc.call("pkg_quarantine_sample_surface", [qtab, slot_samp, 1600, False]) == err_variant("UiOccluded")
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot_samp, 2600, True]) == err_variant("UiOccluded")
    assert loc.call("pkg_quarantine_abort", [qtab, slot_samp]).tag == "Ok"
    assert loc.call("lookup_installed_app", [reg, 101]).tag == "None"

    res_commit = loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 2500, True])
    assert res_commit.tag == "Ok"
    assert loc.call("quarantine_table_count", [qtab]) == 0
    e2 = loc.call("quarantine_table_entry", [qtab, slot]).value
    assert loc.call("quarantine_entry_committed", [e2]) is True
    assert loc.call("quarantine_entry_occupied", [e2]) is False
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, slot, 2600, True]) == err_variant("QuarantineAlreadyCommitted")

    app_opt = loc.call("lookup_installed_app", [reg, 101])
    assert app_opt.tag == "Some"
    assert loc.call("installed_app_version_code", [app_opt.value]) == 1
    assert loc.call("installed_app_signer_digest", [app_opt.value]) == vec["sd1"]

    g_res = loc.call("grant_scoped_perm_unquarantined", [perms, reg, qtab, 101, loc.consts["PERM_CAMERA"], loc.consts["GRANT_ONE_TIME"], loc.consts["APP_STATE_FOREGROUND"]])
    assert g_res.tag == "Ok"
    p_res = loc.call("mint_picker_cap_unquarantined", [pickers, reg, qtab, 101, 9001])
    assert p_res.tag == "Ok"
    assert loc.call("authorize_picker_table_access", [pickers, reg, 101, p_res.value, 9001, False]) is True

    qtab2, reg2, perms2, pickers2 = init_tables(loc, vec["dev_pk"])
    assert loc.call("pkg_quarantine_table_init_mldsa87", [qtab2, vec["dev_pk"]]).tag == "Ok"
    s2 = loc.call("pkg_quarantine_begin_packed", [qtab2, reg2, 102, 1, vec["b_packed"], False, 5000]).value
    transcript = loc.call("pkg_aot_seal_transcript_sha384", [qtab2, s2, vec["aot_digest"], [5, 1, 3]]).value
    dev_pk_rt, dev_sig = vscm.py_ml_dsa_87_keygen_sign(vec["dev_seed"], bytes(transcript))
    assert list(dev_pk_rt) == vec["dev_pk"]
    bad_dev_sig = list(dev_sig)
    bad_dev_sig[0] ^= 0x01
    assert loc.call("pkg_record_aot_verification_mldsa87", [qtab2, s2, vec["aot_digest"], [5, 1, 3], vec["dev_pk"], bad_dev_sig]) == err_variant("SignatureNotVerified")
    other_pk, _ = vscm.py_ml_dsa_87_keygen_sign(vec["seed_b"], bytes(transcript))
    assert loc.call("pkg_record_aot_verification_mldsa87", [qtab2, s2, vec["aot_digest"], [5, 1, 3], list(other_pk), list(dev_sig)]) == err_variant("DeviceSealMismatch")
    assert loc.call("pkg_record_aot_verification_mldsa87", [qtab2, s2, vec["aot_digest"], [5, 1, 3], vec["dev_pk"], list(dev_sig)]).tag == "Ok"
    assert loc.call("pkg_quarantine_commit_checked", [qtab2, reg2, perms2, pickers2, s2, vec["aot_digest"], 6500, True]).tag == "Ok"
    assert loc.call("lookup_installed_app", [reg2, 102]).tag == "Some"

    s3 = loc.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 10000]).value
    assert loc.call("grant_scoped_perm_unquarantined", [perms, reg, qtab, 101, loc.consts["PERM_MIC"], loc.consts["GRANT_ONE_TIME"], loc.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")
    loc.call("pkg_sync_quarantine_flag", [reg, qtab, 101])
    assert loc.call("grant_scoped_perm", [perms, reg, 101, loc.consts["PERM_MIC"], loc.consts["GRANT_ONE_TIME"], loc.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")
    assert loc.call("picker_table_insert", [pickers, reg, 101, 9002]) == err_variant("QuarantinePending")
    assert loc.call("check_or_consume_perm", [perms, reg, 101, g_res.value, loc.consts["PERM_CAMERA"], loc.consts["APP_STATE_FOREGROUND"]]) is False
    assert loc.call("check_or_consume_perm_unquarantined", [perms, reg, qtab, 101, g_res.value, loc.consts["PERM_CAMERA"], loc.consts["APP_STATE_FOREGROUND"]]) is False
    dpk3, dsig3 = sign_aot_seal_elf(loc, qtab, s3, vec["aot_digest"], [5, 4, 6], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification_elf", [qtab, s3, vec["aot_digest"], [5, 4, 6], dpk3, dsig3]).tag == "Ok"
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s3, 12000, True]).tag == "Ok"
    assert loc.call("installed_app_version_code", [loc.call("lookup_installed_app", [reg, 101]).value]) == 2
    assert loc.call("check_or_consume_perm_unquarantined", [perms, reg, qtab, 101, g_res.value, loc.consts["PERM_CAMERA"], loc.consts["APP_STATE_FOREGROUND"]]) is True

    epoch_before = qtab.device_seal_epoch
    assert loc.call("pkg_quarantine_table_init", [qtab, vec["dev_pk"]]).tag == "Ok"
    assert qtab.device_seal_epoch == epoch_before + 1
    assert loc.call("quarantine_entry_committed", [loc.call("quarantine_table_entry", [qtab, slot]).value]) is True
    assert loc.call("pkg_quarantine_release_committed", [qtab, slot]).tag == "Ok"
    assert loc.call("quarantine_entry_committed", [loc.call("quarantine_table_entry", [qtab, slot]).value]) is False

    tr_a = loc.call("pkg_aot_seal_transcript_sha384", [qtab2, s2, vec["aot_digest"], [5, 1, 3]])
    assert tr_a == err_variant("QuarantineAlreadyCommitted")

    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1_rollback"], list(b"pkg=com.brace.test;ver=1"), vec["dex"], vec["elf"], False, 13000]) == err_variant("RollbackViolation")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2_bad_signer"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 13000]) == err_variant("SignerMismatch")

    assert loc.call("pkg_quarantine_begin", [qtab, reg, 103, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 20000]) == err_variant("SignatureNotVerified")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 103, 1, vec["b1_emb"], vec["manifest"], vec["dex"], vec["elf"], False, 20000]) == err_variant("InvalidBundlePayload")
    b103, _, _, _, _ = build_local_bundle(vec["seed_a"], 103, 1, vec["manifest"], vec["dex"], vec["elf"], embed_digest=True)
    s103 = loc.call("pkg_quarantine_begin", [qtab, reg, 103, 1, b103, vec["manifest"], vec["dex"], vec["elf"], False, 20000]).value
    assert loc.call("pkg_quarantine_abort", [qtab, s103]).tag == "Ok"
    assert loc.call("pkg_quarantine_abort", [qtab, s103]) == err_variant("QuarantineNotActive")
    assert loc.call("lookup_installed_app", [reg, 103]).tag == "None"

    for cid in (0x7109871A, 0xF05368C0, 0x42524544):
        cb = list((0x31444E4244455242).to_bytes(8, "little")) + list(cid.to_bytes(4, "little")) + [0] * 7219
        assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, cb, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("ClassicalCryptoForbidden")
    for sid in (0x00000002, 0x00000003, 0x45443235, 0x1B93AD61):
        unk_b = list((0x31444E4244455242).to_bytes(8, "little")) + list(sid.to_bytes(4, "little")) + [0] * 7219
        assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, unk_b, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("InvalidSchemeId")
    bad_mag = list((0x31444E4244455241).to_bytes(8, "little")) + list((0x42525051).to_bytes(4, "little")) + [0] * 7219
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, bad_mag, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleBadMagic")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, vec["b1"][:7230], vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleTooSmall")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, vec["b1"][:11], vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleTooSmall")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, vec["b1"], [], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleTooSmall")
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 200, 1, vec["b1"], vec["manifest"], [], [], False, 1000]) == err_variant("BundleTooSmall")
    assert loc.call("pkg_quarantine_begin_packed", [qtab, reg, 102, 1, vec["b_packed"][:-1], False, 1000]) == err_variant("BundleTooSmall")
    assert loc.call("pkg_quarantine_begin_packed", [qtab, reg, 102, 1, vec["b_packed"] + [0], False, 1000]) == err_variant("InvalidBundlePayload")

    tamper_sig = list(vec["b1"])
    tamper_sig[2604] ^= 1
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 3, tamper_sig, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("SignatureNotVerified")
    tamper_dex = list(vec["dex"])
    tamper_dex[0] ^= 1
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 3, vec["b1"], vec["manifest"], tamper_dex, vec["elf"], False, 1000]) == err_variant("SignatureNotVerified")
    tamper_elf = list(vec["elf"])
    tamper_elf[0] ^= 1
    assert loc.call("pkg_quarantine_begin", [qtab, reg, 101, 3, vec["b1"], vec["manifest"], vec["dex"], tamper_elf, False, 1000]) == err_variant("SignatureNotVerified")

    s_toctou_r = loc.call("pkg_quarantine_begin", [qtab, reg, 104, 1, build_local_bundle(vec["seed_a"], 104, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 30000]).value
    dpk_r, dsig_r = sign_aot_seal(loc, qtab, s_toctou_r, vec["aot_digest"], [5, 1], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification", [qtab, s_toctou_r, vec["aot_digest"], [5, 1], dpk_r, dsig_r]).tag == "Ok"
    vp_r = vscm.StvStruct({"app_id": 104, "signer_digest": vec["sd1"], "version_code": 2, "scheme_id": 0x42525051, "proof_tag": 0x5645524946494544})
    assert loc.call("local_install_or_reinstall", [reg, perms, pickers, vp_r, False]).tag == "Ok"
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s_toctou_r, 32000, True]) == err_variant("RollbackViolation")
    assert loc.call("pkg_quarantine_abort", [qtab, s_toctou_r]).tag == "Ok"

    s_toctou_s = loc.call("pkg_quarantine_begin", [qtab, reg, 105, 1, build_local_bundle(vec["seed_a"], 105, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 40000]).value
    dpk_s, dsig_s = sign_aot_seal(loc, qtab, s_toctou_s, vec["aot_digest"], [5, 1], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification", [qtab, s_toctou_s, vec["aot_digest"], [5, 1], dpk_s, dsig_s]).tag == "Ok"
    sd_other = list(hashlib.sha384(b"OTHER_SIGNER").digest())
    vp_s = vscm.StvStruct({"app_id": 105, "signer_digest": sd_other, "version_code": 1, "scheme_id": 0x42525051, "proof_tag": 0x5645524946494544})
    assert loc.call("local_install_or_reinstall", [reg, perms, pickers, vp_s, False]).tag == "Ok"
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s_toctou_s, 42000, True]) == err_variant("SignerMismatch")

    s_tamper = loc.call("pkg_quarantine_begin", [qtab, reg, 106, 1, build_local_bundle(vec["seed_a"], 106, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 50000]).value
    dpk_t, dsig_t = sign_aot_seal(loc, qtab, s_tamper, vec["aot_digest"], [5, 1], vec["dev_seed"])
    assert loc.call("pkg_record_aot_verification", [qtab, s_tamper, vec["aot_digest"], [5, 1], dpk_t, dsig_t]).tag == "Ok"
    qtab.entries[s_tamper].aot_digest[0] ^= 0xFF
    assert loc.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s_tamper, 52000, True]) == err_variant("DeviceSealMismatch")


def run_mutants(vec):
    src = vscm.read_text(LOCAL_STV)

    def mutate(old, new):
        assert old in src, f"Mutant target not found: {old!r}"
        return src.replace(old, new, 1)

    def check_mut(old, new, tfn):
        m = vscm.make_interpreter(mutate(old, new))
        try:
            tfn(m)
            return False
        except AssertionError:
            return True
        except Exception:
            return True

    def t_bad_magic(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        bad = list((0x31444E4244455241).to_bytes(8, "little")) + list((0x42525051).to_bytes(4, "little")) + [0] * 7219
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, bad, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleBadMagic")

    def t_classical_scheme(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        cb = list((0x31444E4244455242).to_bytes(8, "little")) + list((0x7109871A).to_bytes(4, "little")) + [0] * 7219
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, cb, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("ClassicalCryptoForbidden")

    def t_unknown_scheme(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        ub = list((0x31444E4244455242).to_bytes(8, "little")) + list((0x1B93AD61).to_bytes(4, "little")) + [0] * 7219
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, ub, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("InvalidSchemeId")

    def t_trunc_bundle(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"][:7230], vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("BundleTooSmall")

    def t_bad_sig(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        ts = list(vec["b1"])
        ts[2604] ^= 1
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, ts, vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("SignatureNotVerified")

    def t_dex_hash_bound(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).tag == "Ok"
        td = list(vec["dex"])
        td[0] ^= 1
        assert m.call("pkg_quarantine_begin", [qtab, reg, 102, 1, vec["b1"], vec["manifest"], td, vec["elf"], False, 1000]) == err_variant("SignatureNotVerified")

    def t_elf_hash_bound(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).tag == "Ok"
        te = list(vec["elf"])
        te[0] ^= 1
        assert m.call("pkg_quarantine_begin", [qtab, reg, 102, 1, vec["b1"], vec["manifest"], vec["dex"], te, False, 1000]) == err_variant("SignatureNotVerified")

    def t_begin_tofu_and_rollback(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]).tag == "Ok"
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2_bad_signer"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 4000]) == err_variant("SignerMismatch")
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1_rollback"], list(b"pkg=com.brace.test;ver=1"), vec["dex"], vec["elf"], False, 4000]) == err_variant("RollbackViolation")

    def t_wx_and_rx(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [7], dpk, dsig]) == err_variant("WxViolation")
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [1, 3], dpk, dsig]) == err_variant("MissingExecutableSegment")
        assert m.call("pkg_record_aot_verification", [qtab, s, [0] * 48, [5, 1], dpk, dsig]) == err_variant("ZeroAotDigest")

    def t_mldsa_device_seal(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        bad_sig = list(dsig)
        bad_sig[0] ^= 1
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, bad_sig]) == err_variant("SignatureNotVerified")
        assert m.call("pkg_record_aot_verification_mldsa87", [qtab, s, vec["aot_digest"], [5, 1], dpk, bad_sig]) == err_variant("SignatureNotVerified")
        alt_pk, alt_sig = vscm.py_ml_dsa_87_keygen_sign(vec["seed_b"], bytes(vec["aot_digest"]))
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], list(alt_pk), list(alt_sig)]) == err_variant("DeviceSealMismatch")
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"

    def t_dwell_underflow_and_1499(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 999, True]) == err_variant("InsufficientDwell")
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 2499, True]) == err_variant("InsufficientDwell")

    def t_occlusion(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, False]) == err_variant("UiOccluded")
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3100, True]) == err_variant("UiOccluded")

    def t_sample_occlusion_and_epoch(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        e0 = qtab.device_seal_epoch
        assert m.call("pkg_quarantine_table_init", [qtab, vec["dev_pk"]]).tag == "Ok"
        assert qtab.device_seal_epoch == e0 + 1
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_sample_surface", [qtab, s, 1500, False]) == err_variant("UiOccluded")
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("UiOccluded")

    def t_committed_slot_preserved_and_perm_block(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]).tag == "Ok"
        s_next = m.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 4000]).value
        assert s_next != s
        m.call("pkg_sync_quarantine_flag", [reg, qtab, 101])
        assert m.call("grant_scoped_perm", [perms, reg, 101, m.consts["PERM_CAMERA"], m.consts["GRANT_ONE_TIME"], m.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")

    def t_unverified_aot_and_seal_tamper(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("UnverifiedAot")
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        saved_sig_d = list(qtab.entries[s].seal_sig_digest)
        qtab.entries[s].seal_sig_digest = [0] * 48
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("UnverifiedAot")
        qtab.entries[s].seal_sig_digest[0] = 1
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("DeviceSealMismatch")
        qtab.entries[s].seal_sig_digest = saved_sig_d
        qtab.entries[s].aot_verified = False
        assert m.call("pkg_quarantine_verify_aot_digest", [qtab, s, vec["aot_digest"]]) == err_variant("UnverifiedAot")
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("UnverifiedAot")
        qtab.entries[s].aot_verified = True
        qtab.entries[s].sealed = False
        assert m.call("pkg_quarantine_verify_aot_digest", [qtab, s, vec["aot_digest"]]) == err_variant("UnverifiedAot")
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("UnverifiedAot")
        qtab.entries[s].sealed = True
        qtab.entries[s].aot_digest[0] ^= 1
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]) == err_variant("DeviceSealMismatch")

    def t_commit_toctou_tofu_and_rollback(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s1 = m.call("pkg_quarantine_begin", [qtab, reg, 104, 1, build_local_bundle(vec["seed_a"], 104, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk1, dsig1 = sign_aot_seal(m, qtab, s1, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s1, vec["aot_digest"], [5, 1], dpk1, dsig1]).tag == "Ok"
        vp_r = vscm.StvStruct({"app_id": 104, "signer_digest": vec["sd1"], "version_code": 2, "scheme_id": 0x42525051, "proof_tag": 0x5645524946494544})
        assert m.call("local_install_or_reinstall", [reg, perms, pickers, vp_r, False]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s1, 3000, True]) == err_variant("RollbackViolation")

        s2 = m.call("pkg_quarantine_begin", [qtab, reg, 105, 1, build_local_bundle(vec["seed_a"], 105, 1, vec["manifest"], vec["dex"], vec["elf"])[0], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk2, dsig2 = sign_aot_seal(m, qtab, s2, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s2, vec["aot_digest"], [5, 1], dpk2, dsig2]).tag == "Ok"
        vp_s = vscm.StvStruct({"app_id": 105, "signer_digest": list(hashlib.sha384(b"ALT").digest()), "version_code": 1, "scheme_id": 0x42525051, "proof_tag": 0x5645524946494544})
        assert m.call("local_install_or_reinstall", [reg, perms, pickers, vp_s, False]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s2, 3000, True]) == err_variant("SignerMismatch")

    def t_double_commit_and_perm_gate(m):
        qtab, reg, perms, pickers = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        assert m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]) == err_variant("QuarantinePending")
        assert m.call("grant_scoped_perm_unquarantined", [perms, reg, qtab, 101, m.consts["PERM_CAMERA"], m.consts["GRANT_ONE_TIME"], m.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")
        dpk, dsig = sign_aot_seal(m, qtab, s, vec["aot_digest"], [5, 1], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification", [qtab, s, vec["aot_digest"], [5, 1], dpk, dsig]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 3000, True]).tag == "Ok"
        assert m.call("pkg_quarantine_commit", [qtab, reg, perms, pickers, s, 4000, True]) == err_variant("QuarantineAlreadyCommitted")
        s_upd = m.call("pkg_quarantine_begin", [qtab, reg, 101, 2, vec["b2"], list(b"pkg=com.brace.test;ver=2"), vec["dex"], vec["elf"], False, 5000]).value
        assert m.call("grant_scoped_perm_unquarantined", [perms, reg, qtab, 101, m.consts["PERM_CAMERA"], m.consts["GRANT_ONE_TIME"], m.consts["APP_STATE_FOREGROUND"]]) == err_variant("QuarantinePending")
        assert m.call("pkg_quarantine_abort", [qtab, s_upd]).tag == "Ok"

    def t_elf_pflags_conv(m):
        qtab, reg, _, _ = init_tables(m, vec["dev_pk"])
        s = m.call("pkg_quarantine_begin", [qtab, reg, 101, 1, vec["b1"], vec["manifest"], vec["dex"], vec["elf"], False, 1000]).value
        dpk, dsig = sign_aot_seal_elf(m, qtab, s, vec["aot_digest"], [5, 4, 6], vec["dev_seed"])
        assert m.call("pkg_record_aot_verification_elf", [qtab, s, vec["aot_digest"], [5, 4, 6], dpk, dsig]).tag == "Ok"

    mutants = [
        ("q_bad_magic_bypass", "if magic != LOCAL_DEV_BUNDLE_MAGIC {\n        return Result.Err(LocalSecError.BundleBadMagic);\n    }\n    let Option.Some(scheme_id) = read_le_u32(bundle_buf, 8usize) else {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    };\n    if is_forbidden_classical_scheme_id(scheme_id) {\n        return Result.Err(LocalSecError.ClassicalCryptoForbidden);\n    }\n    if scheme_id != CNSA2_ML_DSA_87_SCHEME_ID {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", "if false {\n        return Result.Err(LocalSecError.BundleBadMagic);\n    }\n    let Option.Some(scheme_id) = read_le_u32(bundle_buf, 8usize) else {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    };\n    if is_forbidden_classical_scheme_id(scheme_id) {\n        return Result.Err(LocalSecError.ClassicalCryptoForbidden);\n    }\n    if scheme_id != CNSA2_ML_DSA_87_SCHEME_ID {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", t_bad_magic),
        ("q_classical_scheme_allow", "if is_forbidden_classical_scheme_id(scheme_id) {\n        return Result.Err(LocalSecError.ClassicalCryptoForbidden);\n    }\n    if scheme_id != CNSA2_ML_DSA_87_SCHEME_ID {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", "if false {\n        return Result.Err(LocalSecError.ClassicalCryptoForbidden);\n    }\n    if scheme_id != CNSA2_ML_DSA_87_SCHEME_ID {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", t_classical_scheme),
        ("q_unknown_scheme_allow", "if scheme_id != CNSA2_ML_DSA_87_SCHEME_ID {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", "if false {\n        return Result.Err(LocalSecError.InvalidSchemeId);\n    }\n    if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", t_unknown_scheme),
        ("q_bundle_min_size_skip", "if bundle_buf.len() < LOCAL_DEV_BUNDLE_MIN_SIZE {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", "if false {\n        return Result.Err(LocalSecError.BundleTooSmall);\n    }\n    if manifest.len() == 0usize {", t_trunc_bundle),
        ("q_mldsa_sig_bypass", "let signer_digest: [u8; 48] = sha384_bytes(pubkey);\n    if is_zero_digest_48(&signer_digest) {\n        return Result.Err(LocalSecError.ZeroSignerDigest);\n    }\n    if !verify_mldsa87_slice_primitive(pubkey, &bundle_digest, sig) {", "let signer_digest: [u8; 48] = sha384_bytes(pubkey);\n    if is_zero_digest_48(&signer_digest) {\n        return Result.Err(LocalSecError.ZeroSignerDigest);\n    }\n    if false {", t_bad_sig),
        ("q_hash_omit_dex", "sha512_update(&mut ctx, dex_payload);", "let _ = dex_payload;", t_dex_hash_bound),
        ("q_hash_omit_elf", "sha512_update(&mut ctx, elf_payload);", "let _ = elf_payload;", t_elf_hash_bound),
        ("q_begin_tofu_bypass", "if !ct_digest_eq_48(&installed.signer_digest, &signer_digest) {\n                    return Result.Err(LocalSecError.SignerMismatch);\n                }", "if false {\n                    return Result.Err(LocalSecError.SignerMismatch);\n                }", t_begin_tofu_and_rollback),
        ("q_begin_rollback_bypass", "if version_code < installed.version_code {\n                    return Result.Err(LocalSecError.RollbackViolation);\n                }", "if false {\n                    return Result.Err(LocalSecError.RollbackViolation);\n                }", t_begin_tofu_and_rollback),
        ("q_wx_check_bypass", "if (flags & AOT_SEG_WX_MASK) == AOT_SEG_WX_MASK {\n            return Result.Err(LocalSecError.WxViolation);\n        }", "if false {\n            return Result.Err(LocalSecError.WxViolation);\n        }", t_wx_and_rx),
        ("q_rx_required_bypass", "if !has_rx {\n        return Result.Err(LocalSecError.MissingExecutableSegment);\n    }", "if false {\n        return Result.Err(LocalSecError.MissingExecutableSegment);\n    }", t_wx_and_rx),
        ("q_zero_aot_allow", "if is_zero_digest_48(aot_digest) {\n        return Result.Err(LocalSecError.ZeroAotDigest);\n    }\n    match validate_aot_seg_flags_wx", "if false {\n        return Result.Err(LocalSecError.ZeroAotDigest);\n    }\n    match validate_aot_seg_flags_wx", t_wx_and_rx),
        ("q_device_seal_mldsa_bypass", "if !ml_dsa_87_verify_strict(device_pk, &transcript, device_sig) {", "if false {", t_mldsa_device_seal),
        ("q_device_seal_pk_match_bypass", "if !ct_digest_eq_48(&qtab.device_seal_key_digest, &pk_digest) {", "if false {", t_mldsa_device_seal),
        ("q_commit_seal_sig_zero_bypass", "if is_zero_digest_48(&entry.seal_sig_digest) {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    let expected_seal", "if false {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    let expected_seal", t_unverified_aot_and_seal_tamper),
        ("q_seal_sig_tag_omit", "sha512_update(&mut ctx, seal_sig_digest);", "let _ = seal_sig_digest;", t_unverified_aot_and_seal_tamper),
        ("q_dwell_underflow_bug", "if now_ms < entry.started_ms || (now_ms - entry.started_ms) < INSTALLER_CONFIRM_DWELL_MS {", "if (now_ms -% entry.started_ms) < INSTALLER_CONFIRM_DWELL_MS {", t_dwell_underflow_and_1499),
        ("q_dwell_off_by_one", "if now_ms < entry.started_ms || (now_ms - entry.started_ms) < INSTALLER_CONFIRM_DWELL_MS {", "if now_ms < entry.started_ms || (now_ms - entry.started_ms) < 1499u64 {", t_dwell_underflow_and_1499),
        ("q_occlusion_bypass", "if entry.occluded_during_dwell {\n        return Result.Err(LocalSecError.UiOccluded);\n    }\n    if !top_surface_unoccluded {", "if entry.occluded_during_dwell {\n        return Result.Err(LocalSecError.UiOccluded);\n    }\n    if false {", t_occlusion),
        ("q_occlusion_latch_bypass", "if entry.occluded_during_dwell {\n        return Result.Err(LocalSecError.UiOccluded);\n    }", "if false {\n        return Result.Err(LocalSecError.UiOccluded);\n    }", t_occlusion),
        ("q_sample_latch_bypass", "if now_ms < entry.started_ms {\n        return Result.Err(LocalSecError.InsufficientDwell);\n    }\n    if !top_surface_unoccluded {", "if now_ms < entry.started_ms {\n        return Result.Err(LocalSecError.InsufficientDwell);\n    }\n    if false {", t_sample_occlusion_and_epoch),
        ("q_epoch_reset_1", "qtab.device_seal_epoch = qtab.device_seal_epoch + 1u64;", "qtab.device_seal_epoch = 1u64;", t_sample_occlusion_and_epoch),
        ("q_committed_slot_overwrite", "if !qtab.entries[i].occupied && !qtab.entries[i].committed {", "if !qtab.entries[i].occupied {", t_committed_slot_preserved_and_perm_block),
        ("q_grant_quarantine_active_bypass", "if app.quarantine_active {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }", "if false {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }", t_committed_slot_preserved_and_perm_block),
        ("q_verify_aot_verified_bypass", "if !entry.aot_verified || !entry.sealed {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    if is_zero_digest_48(&entry.seal_sig_digest)", "if false {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    if is_zero_digest_48(&entry.seal_sig_digest)", t_unverified_aot_and_seal_tamper),
        ("q_aot_verified_bypass", "if !entry.aot_verified || !entry.sealed {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    if is_zero_digest_48(&entry.aot_digest)", "if false {\n        return Result.Err(LocalSecError.UnverifiedAot);\n    }\n    if is_zero_digest_48(&entry.aot_digest)", t_unverified_aot_and_seal_tamper),
        ("q_commit_seal_tag_bypass", "if !ct_digest_eq_48(&entry.seal_tag, &expected_seal) {\n        return Result.Err(LocalSecError.DeviceSealMismatch);\n    }\n    if entry.app_id == 0u32 {", "if false {\n        return Result.Err(LocalSecError.DeviceSealMismatch);\n    }\n    if entry.app_id == 0u32 {", t_unverified_aot_and_seal_tamper),
        ("q_commit_toctou_tofu_bypass", "if !ct_digest_eq_48(&installed.signer_digest, &entry.signer_digest) {\n                    return Result.Err(LocalSecError.SignerMismatch);\n                }", "if false {\n                    return Result.Err(LocalSecError.SignerMismatch);\n                }", t_commit_toctou_tofu_and_rollback),
        ("q_commit_toctou_rollback_bypass", "if entry.version_code < installed.version_code {\n                    return Result.Err(LocalSecError.RollbackViolation);\n                }", "if false {\n                    return Result.Err(LocalSecError.RollbackViolation);\n                }", t_commit_toctou_tofu_and_rollback),
        ("q_double_commit_allow", "if entry.committed {\n        return Result.Err(LocalSecError.QuarantineAlreadyCommitted);\n    }\n    if !entry.occupied {\n        return Result.Err(LocalSecError.QuarantineNotActive);\n    }\n    if now_ms < entry.started_ms || (now_ms - entry.started_ms) < INSTALLER_CONFIRM_DWELL_MS", "if false {\n        return Result.Err(LocalSecError.QuarantineAlreadyCommitted);\n    }\n    if !entry.occupied {\n        return Result.Err(LocalSecError.QuarantineNotActive);\n    }\n    if now_ms < entry.started_ms || (now_ms - entry.started_ms) < INSTALLER_CONFIRM_DWELL_MS", t_double_commit_and_perm_gate),
        ("q_dup_quarantine_bypass", "if pkg_has_active_quarantine(qtab, app_id) {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }\n    if bundle_buf.len() < 12usize", "if false {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }\n    if bundle_buf.len() < 12usize", t_double_commit_and_perm_gate),
        ("q_perm_while_quarantined_bypass", "if pkg_has_active_quarantine(qtab, app_id) {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }\n    return grant_scoped_perm", "if false {\n        return Result.Err(LocalSecError.QuarantinePending);\n    }\n    return grant_scoped_perm", t_double_commit_and_perm_gate),
        ("q_elf_pflags_identity", "return high_bits | r_bit | w_bit | x_bit;", "return p_flags;", t_elf_pflags_conv),
    ]

    killed = 0
    survived = []
    for name, old, new, tfn in mutants:
        if check_mut(old, new, tfn):
            killed += 1
        else:
            survived.append(name)
    assert not survived, f"Surviving mutants ({len(survived)}/{len(mutants)}): {survived}"
    return killed, len(mutants)


def run_native_stave_harness_lima():
    with open(os.path.join(REPO_ROOT, "stave-toolchain.toml"), "rb") as fh:
        tc_data = tomllib.load(fh)
    tag = tc_data["toolchain"]["tag"]
    asset = tc_data["archives"]["aarch64_linux"]["asset"]
    arch = os.path.expanduser(f"~/.cache/brace-os/stave/{tag}/{asset}")
    if not os.path.isfile(arch):
        raise RuntimeError(f"missing pinned stave archive at {arch}")
    harness_toml = (
        'name = "local_pkg_seal_probe"\n'
        'kind = "bin"\n\n'
        '[dependencies]\n'
        'local_pkg_perm = { path = "../../security/local_pkg_perm" }\n'
    )
    harness_stv = (
        'import local_pkg_perm;\n\n'
        'fn main() -> i32 {\n'
        '    let dev_pk: [u8; 2592] = [1u8; 2592];\n'
        '    let dev_sig: [u8; 4627] = [2u8; 4627];\n'
        '    let mut qtab: local_pkg_perm.InstallQuarantineTable = local_pkg_perm.empty_quarantine_table();\n'
        '    match local_pkg_perm.pkg_quarantine_table_init(&mut qtab, &dev_pk) {\n'
        '        Result.Ok(_) => {}\n'
        '        Result.Err(_) => { return 1i32; }\n'
        '    }\n'
        '    let mut reg: local_pkg_perm.LocalAppRegistry = local_pkg_perm.empty_app_registry();\n'
        '    local_pkg_perm.registry_init(&mut reg);\n'
        '    let mut perms: local_pkg_perm.ScopedPermTable = local_pkg_perm.empty_perm_table();\n'
        '    local_pkg_perm.perm_table_init(&mut perms);\n'
        '    let mut pickers: local_pkg_perm.PickerCapTable = local_pkg_perm.empty_picker_table();\n'
        '    local_pkg_perm.picker_table_init(&mut pickers);\n'
        '    let bundle: [u8; 16] = [0u8; 16];\n'
        '    let manifest: [u8; 4] = [1u8; 4];\n'
        '    let dex_p: [u8; 4] = [2u8; 4];\n'
        '    let elf_p: [u8; 4] = [3u8; 4];\n'
        '    let _ = local_pkg_perm.pkg_quarantine_begin(&mut qtab, &reg, 1u32, 1u64, &bundle, &manifest, &dex_p, &elf_p, false, 1000u64);\n'
        '    let aot_digest: [u8; 48] = local_pkg_perm.sha384_bytes(b"aot-rx-elf-payload");\n'
        '    let rx_flags: [u32; 3] = [5u32, 1u32, 3u32];\n'
        '    let _ = local_pkg_perm.pkg_record_aot_verification(&mut qtab, 0usize, &aot_digest, &rx_flags, &dev_pk, &dev_sig);\n'
        '    let _ = local_pkg_perm.pkg_record_aot_verification_elf(&mut qtab, 0usize, &aot_digest, &rx_flags, &dev_pk, &dev_sig);\n'
        '    let _ = local_pkg_perm.pkg_record_aot_verification_mldsa87(&mut qtab, 0usize, &aot_digest, &rx_flags, &dev_pk, &dev_sig);\n'
        '    let _ = local_pkg_perm.pkg_quarantine_commit(&mut qtab, &mut reg, &mut perms, &mut pickers, 0usize, 2500u64, true);\n'
        '    let _ = local_pkg_perm.pkg_quarantine_commit_checked(&mut qtab, &mut reg, &mut perms, &mut pickers, 0usize, &aot_digest, 2500u64, true);\n'
        '    let _ = local_pkg_perm.pkg_quarantine_abort(&mut qtab, 0usize);\n'
        '    let _ = local_pkg_perm.grant_scoped_perm_unquarantined(&mut perms, &reg, &qtab, 1u32, local_pkg_perm.PERM_CAMERA, local_pkg_perm.GRANT_ONE_TIME, local_pkg_perm.APP_STATE_FOREGROUND);\n'
        '    let _ = local_pkg_perm.mint_picker_cap_unquarantined(&mut pickers, &reg, &qtab, 1u32, 99u64);\n'
        '    if local_pkg_perm.INSTALLER_CONFIRM_DWELL_MS != 1500u64 {\n'
        '        return 6i32;\n'
        '    }\n'
        '    return 0i32;\n'
        '}\n'
    )
    script = f"""
set -eu
TMP=$(mktemp -d /tmp/brace-seal-native-XXXXXX)
trap 'rm -rf "$TMP"' EXIT
mkdir -p "$TMP/stave" "$TMP/ws/tools/local_pkg_seal_probe/src"
tar -xJf "{arch}" -C "$TMP/stave"
STAVE=$(find "$TMP/stave" -type f -name stave | head -n 1)
cp -a "{REPO_ROOT}/kernel" "$TMP/ws/kernel"
cp -a "{REPO_ROOT}/security" "$TMP/ws/security"
cat <<'EOF' > "$TMP/ws/tools/local_pkg_seal_probe/stave.toml"
{harness_toml}EOF
cat <<'EOF' > "$TMP/ws/tools/local_pkg_seal_probe/src/main.stv"
{harness_stv}EOF
cd "$TMP/ws"
"$STAVE" check security/local_pkg_perm {DASHDASH}target aarch64-linux {DASHDASH}suggest
"$STAVE" fmt security/local_pkg_perm {DASHDASH}check
"$STAVE" dup security/local_pkg_perm {DASHDASH}target aarch64-linux
"$STAVE" effects security/local_pkg_perm
"$STAVE" check tools/local_pkg_seal_probe {DASHDASH}target aarch64-linux {DASHDASH}suggest
"""
    res = subprocess.run(["limactl", "shell", "default", DASHDASH, "sh", "-c", script], capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"native Lima stave harness failed (exit={res.returncode}):\n{res.stdout}\n{res.stderr}")


def main():
    parser = argparse.ArgumentParser(add_help=True)
    parser.add_argument(DASHDASH + "skip-native-lima", action="store_true")
    args = parser.parse_args()

    check_hygiene()
    loc = vscm.make_interpreter(vscm.read_text(LOCAL_STV))
    vec = make_vectors()
    run_golden_and_negative_vectors(loc, vec)
    killed, total = run_mutants(vec)
    native_status = "SKIPPED"
    if not args.skip_native_lima:
        run_native_stave_harness_lima()
        native_status = "OK"
    print(f"verify_local_pkg_seal_mutants: PASS (golden=OK, adversarial=OK, mutants={killed}/{total} killed, native_lima={native_status})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
