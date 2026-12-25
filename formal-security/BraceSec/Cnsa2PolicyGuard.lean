set_option autoImplicit false

namespace BraceSec

inductive CryptoKemAlg where
  | mlKem1024
  | mlKem768
  | mlKem512
  | x25519
  | ecdhP256
  | ecdhP384
  | ffdhe2048
  | rsaKeyTransport
  deriving DecidableEq, Repr

inductive CryptoSigAlg where
  | mlDsa87
  | lmsSha384M48
  | mlDsa65
  | mlDsa44
  | slhDsa
  | ed25519
  | ecdsaP256
  | ecdsaP384
  | rsaPss
  | rsaPkcs1
  deriving DecidableEq, Repr

inductive CryptoAeadAlg where
  | aes256Gcm
  | aes192Gcm
  | aes128Gcm
  | chacha20Poly1305
  | aesCbc
  deriving DecidableEq, Repr

inductive CryptoHashAlg where
  | sha384
  | sha512
  | fips202InternalOnly
  | sha256
  | sha224
  | sha1
  | md5
  | sha3General
  deriving DecidableEq, Repr

inductive Cnsa2Rejection where
  | allowed
  | shorVulnerable
  | groverSub256
  | deprecatedBroken
  | belowCnsa2ParamSet
  | disallowedStatefulOrHashSig
  | internalXofOnly
  | nonAeadMode
  deriving DecidableEq, Repr

def cnsa2AllowKem : CryptoKemAlg → Bool
  | .mlKem1024 => true
  | _ => false

def cnsa2AllowGeneralSig : CryptoSigAlg → Bool
  | .mlDsa87 => true
  | _ => false

def cnsa2AllowFirmwareSig : CryptoSigAlg → Bool
  | .lmsSha384M48 => true
  | .mlDsa87 => true
  | _ => false

def cnsa2AllowAead : CryptoAeadAlg → Bool
  | .aes256Gcm => true
  | _ => false

def cnsa2AllowGeneralHash : CryptoHashAlg → Bool
  | .sha384 => true
  | .sha512 => true
  | _ => false

def cnsa2AllowInternalFips202 : CryptoHashAlg → Bool
  | .fips202InternalOnly => true
  | _ => false

def cnsa2AllowCryptoSuite
    (kem : CryptoKemAlg)
    (sig : CryptoSigAlg)
    (aead : CryptoAeadAlg)
    (hash : CryptoHashAlg)
    (isFirmware : Bool) : Bool :=
  cnsa2AllowKem kem &&
  (if isFirmware then cnsa2AllowFirmwareSig sig else cnsa2AllowGeneralSig sig) &&
  cnsa2AllowAead aead &&
  cnsa2AllowGeneralHash hash

def cnsa2ClassifyKem : CryptoKemAlg → Cnsa2Rejection
  | .mlKem1024 => .allowed
  | .mlKem768 => .belowCnsa2ParamSet
  | .mlKem512 => .belowCnsa2ParamSet
  | .x25519 => .shorVulnerable
  | .ecdhP256 => .shorVulnerable
  | .ecdhP384 => .shorVulnerable
  | .ffdhe2048 => .shorVulnerable
  | .rsaKeyTransport => .shorVulnerable

def cnsa2ClassifyGeneralSig : CryptoSigAlg → Cnsa2Rejection
  | .mlDsa87 => .allowed
  | .lmsSha384M48 => .disallowedStatefulOrHashSig
  | .mlDsa65 => .belowCnsa2ParamSet
  | .mlDsa44 => .belowCnsa2ParamSet
  | .slhDsa => .disallowedStatefulOrHashSig
  | .ed25519 => .shorVulnerable
  | .ecdsaP256 => .shorVulnerable
  | .ecdsaP384 => .shorVulnerable
  | .rsaPss => .shorVulnerable
  | .rsaPkcs1 => .shorVulnerable

def cnsa2ClassifyFirmwareSig : CryptoSigAlg → Cnsa2Rejection
  | .mlDsa87 => .allowed
  | .lmsSha384M48 => .allowed
  | .mlDsa65 => .belowCnsa2ParamSet
  | .mlDsa44 => .belowCnsa2ParamSet
  | .slhDsa => .disallowedStatefulOrHashSig
  | .ed25519 => .shorVulnerable
  | .ecdsaP256 => .shorVulnerable
  | .ecdsaP384 => .shorVulnerable
  | .rsaPss => .shorVulnerable
  | .rsaPkcs1 => .shorVulnerable

def cnsa2ClassifyAead : CryptoAeadAlg → Cnsa2Rejection
  | .aes256Gcm => .allowed
  | .aes192Gcm => .groverSub256
  | .aes128Gcm => .groverSub256
  | .chacha20Poly1305 => .belowCnsa2ParamSet
  | .aesCbc => .nonAeadMode

def cnsa2ClassifyGeneralHash : CryptoHashAlg → Cnsa2Rejection
  | .sha384 => .allowed
  | .sha512 => .allowed
  | .fips202InternalOnly => .internalXofOnly
  | .sha256 => .groverSub256
  | .sha224 => .groverSub256
  | .sha1 => .deprecatedBroken
  | .md5 => .deprecatedBroken
  | .sha3General => .belowCnsa2ParamSet

def cnsa2AeadKeyBits : CryptoAeadAlg → Nat
  | .aes256Gcm => 256
  | .aes192Gcm => 192
  | .aes128Gcm => 128
  | .chacha20Poly1305 => 256
  | .aesCbc => 0

def cnsa2HashDigestBits : CryptoHashAlg → Nat
  | .sha384 => 384
  | .sha512 => 512
  | .fips202InternalOnly => 0
  | .sha256 => 256
  | .sha224 => 224
  | .sha1 => 160
  | .md5 => 128
  | .sha3General => 256

def cnsa2KemNistCategory : CryptoKemAlg → Nat
  | .mlKem1024 => 5
  | .mlKem768 => 3
  | .mlKem512 => 1
  | .x25519 => 0
  | .ecdhP256 => 0
  | .ecdhP384 => 0
  | .ffdhe2048 => 0
  | .rsaKeyTransport => 0

def cnsa2SigNistCategory : CryptoSigAlg → Nat
  | .mlDsa87 => 5
  | .lmsSha384M48 => 5
  | .mlDsa65 => 3
  | .mlDsa44 => 2
  | .slhDsa => 5
  | .ed25519 => 0
  | .ecdsaP256 => 0
  | .ecdsaP384 => 0
  | .rsaPss => 0
  | .rsaPkcs1 => 0

theorem cnsa2AllowKem_eq_true_iff (a : CryptoKemAlg) :
    cnsa2AllowKem a = true ↔ a = .mlKem1024 := by
  cases a <;> simp [cnsa2AllowKem]

theorem cnsa2AllowGeneralSig_eq_true_iff (a : CryptoSigAlg) :
    cnsa2AllowGeneralSig a = true ↔ a = .mlDsa87 := by
  cases a <;> simp [cnsa2AllowGeneralSig]

theorem cnsa2AllowFirmwareSig_eq_true_iff (a : CryptoSigAlg) :
    cnsa2AllowFirmwareSig a = true ↔ a = .lmsSha384M48 ∨ a = .mlDsa87 := by
  cases a <;> simp [cnsa2AllowFirmwareSig]

theorem cnsa2AllowAead_eq_true_iff (a : CryptoAeadAlg) :
    cnsa2AllowAead a = true ↔ a = .aes256Gcm := by
  cases a <;> simp [cnsa2AllowAead]

theorem cnsa2AllowGeneralHash_eq_true_iff (a : CryptoHashAlg) :
    cnsa2AllowGeneralHash a = true ↔ a = .sha384 ∨ a = .sha512 := by
  cases a <;> simp [cnsa2AllowGeneralHash]

theorem cnsa2AllowInternalFips202_eq_true_iff (a : CryptoHashAlg) :
    cnsa2AllowInternalFips202 a = true ↔ a = .fips202InternalOnly := by
  cases a <;> simp [cnsa2AllowInternalFips202]

theorem cnsa2ClassifyKem_allowed_iff (a : CryptoKemAlg) :
    cnsa2ClassifyKem a = .allowed ↔ cnsa2AllowKem a = true := by
  cases a <;> simp [cnsa2ClassifyKem, cnsa2AllowKem]

theorem cnsa2ClassifyGeneralSig_allowed_iff (a : CryptoSigAlg) :
    cnsa2ClassifyGeneralSig a = .allowed ↔ cnsa2AllowGeneralSig a = true := by
  cases a <;> simp [cnsa2ClassifyGeneralSig, cnsa2AllowGeneralSig]

theorem cnsa2ClassifyFirmwareSig_allowed_iff (a : CryptoSigAlg) :
    cnsa2ClassifyFirmwareSig a = .allowed ↔ cnsa2AllowFirmwareSig a = true := by
  cases a <;> simp [cnsa2ClassifyFirmwareSig, cnsa2AllowFirmwareSig]

theorem cnsa2ClassifyAead_allowed_iff (a : CryptoAeadAlg) :
    cnsa2ClassifyAead a = .allowed ↔ cnsa2AllowAead a = true := by
  cases a <;> simp [cnsa2ClassifyAead, cnsa2AllowAead]

theorem cnsa2ClassifyGeneralHash_allowed_iff (a : CryptoHashAlg) :
    cnsa2ClassifyGeneralHash a = .allowed ↔ cnsa2AllowGeneralHash a = true := by
  cases a <;> simp [cnsa2ClassifyGeneralHash, cnsa2AllowGeneralHash]

theorem cnsa2GeneralSig_implies_firmwareSig (a : CryptoSigAlg)
    (h : cnsa2AllowGeneralSig a = true) :
    cnsa2AllowFirmwareSig a = true := by
  rw [cnsa2AllowGeneralSig_eq_true_iff] at h
  rw [h]
  rfl

theorem cnsa2Lms_firmware_only_not_general :
    cnsa2AllowFirmwareSig .lmsSha384M48 = true ∧
    cnsa2AllowGeneralSig .lmsSha384M48 = false := by
  exact ⟨rfl, rfl⟩

theorem cnsa2InternalFips202_disjoint_generalHash (a : CryptoHashAlg) :
    !(cnsa2AllowInternalFips202 a && cnsa2AllowGeneralHash a) = true := by
  cases a <;> decide

theorem cnsa2Kem_rejects_x25519 :
    cnsa2AllowKem .x25519 = false ∧ cnsa2ClassifyKem .x25519 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_ecdhP256 :
    cnsa2AllowKem .ecdhP256 = false ∧ cnsa2ClassifyKem .ecdhP256 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_ecdhP384 :
    cnsa2AllowKem .ecdhP384 = false ∧ cnsa2ClassifyKem .ecdhP384 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_ffdhe2048 :
    cnsa2AllowKem .ffdhe2048 = false ∧ cnsa2ClassifyKem .ffdhe2048 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_rsaKeyTransport :
    cnsa2AllowKem .rsaKeyTransport = false ∧ cnsa2ClassifyKem .rsaKeyTransport = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_mlKem512 :
    cnsa2AllowKem .mlKem512 = false ∧ cnsa2ClassifyKem .mlKem512 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Kem_rejects_mlKem768 :
    cnsa2AllowKem .mlKem768 = false ∧ cnsa2ClassifyKem .mlKem768 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_lmsSha384M48 :
    cnsa2AllowGeneralSig .lmsSha384M48 = false ∧
    cnsa2ClassifyGeneralSig .lmsSha384M48 = .disallowedStatefulOrHashSig := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_ed25519 :
    cnsa2AllowGeneralSig .ed25519 = false ∧ cnsa2ClassifyGeneralSig .ed25519 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_ecdsaP256 :
    cnsa2AllowGeneralSig .ecdsaP256 = false ∧ cnsa2ClassifyGeneralSig .ecdsaP256 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_ecdsaP384 :
    cnsa2AllowGeneralSig .ecdsaP384 = false ∧ cnsa2ClassifyGeneralSig .ecdsaP384 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_rsaPss :
    cnsa2AllowGeneralSig .rsaPss = false ∧ cnsa2ClassifyGeneralSig .rsaPss = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_rsaPkcs1 :
    cnsa2AllowGeneralSig .rsaPkcs1 = false ∧ cnsa2ClassifyGeneralSig .rsaPkcs1 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_mlDsa44 :
    cnsa2AllowGeneralSig .mlDsa44 = false ∧ cnsa2ClassifyGeneralSig .mlDsa44 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_mlDsa65 :
    cnsa2AllowGeneralSig .mlDsa65 = false ∧ cnsa2ClassifyGeneralSig .mlDsa65 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralSig_rejects_slhDsa :
    cnsa2AllowGeneralSig .slhDsa = false ∧
    cnsa2ClassifyGeneralSig .slhDsa = .disallowedStatefulOrHashSig := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_ed25519 :
    cnsa2AllowFirmwareSig .ed25519 = false ∧
    cnsa2ClassifyFirmwareSig .ed25519 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_ecdsaP256 :
    cnsa2AllowFirmwareSig .ecdsaP256 = false ∧
    cnsa2ClassifyFirmwareSig .ecdsaP256 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_ecdsaP384 :
    cnsa2AllowFirmwareSig .ecdsaP384 = false ∧
    cnsa2ClassifyFirmwareSig .ecdsaP384 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_rsaPss :
    cnsa2AllowFirmwareSig .rsaPss = false ∧
    cnsa2ClassifyFirmwareSig .rsaPss = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_rsaPkcs1 :
    cnsa2AllowFirmwareSig .rsaPkcs1 = false ∧
    cnsa2ClassifyFirmwareSig .rsaPkcs1 = .shorVulnerable := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_mlDsa44 :
    cnsa2AllowFirmwareSig .mlDsa44 = false ∧
    cnsa2ClassifyFirmwareSig .mlDsa44 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_mlDsa65 :
    cnsa2AllowFirmwareSig .mlDsa65 = false ∧
    cnsa2ClassifyFirmwareSig .mlDsa65 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2FirmwareSig_rejects_slhDsa :
    cnsa2AllowFirmwareSig .slhDsa = false ∧
    cnsa2ClassifyFirmwareSig .slhDsa = .disallowedStatefulOrHashSig := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Aead_rejects_aes128Gcm :
    cnsa2AllowAead .aes128Gcm = false ∧ cnsa2ClassifyAead .aes128Gcm = .groverSub256 := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Aead_rejects_aes192Gcm :
    cnsa2AllowAead .aes192Gcm = false ∧ cnsa2ClassifyAead .aes192Gcm = .groverSub256 := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Aead_rejects_chacha20Poly1305 :
    cnsa2AllowAead .chacha20Poly1305 = false ∧
    cnsa2ClassifyAead .chacha20Poly1305 = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2Aead_rejects_aesCbc :
    cnsa2AllowAead .aesCbc = false ∧ cnsa2ClassifyAead .aesCbc = .nonAeadMode := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_sha256 :
    cnsa2AllowGeneralHash .sha256 = false ∧
    cnsa2ClassifyGeneralHash .sha256 = .groverSub256 := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_sha224 :
    cnsa2AllowGeneralHash .sha224 = false ∧
    cnsa2ClassifyGeneralHash .sha224 = .groverSub256 := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_sha1 :
    cnsa2AllowGeneralHash .sha1 = false ∧
    cnsa2ClassifyGeneralHash .sha1 = .deprecatedBroken := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_md5 :
    cnsa2AllowGeneralHash .md5 = false ∧
    cnsa2ClassifyGeneralHash .md5 = .deprecatedBroken := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_sha3General :
    cnsa2AllowGeneralHash .sha3General = false ∧
    cnsa2ClassifyGeneralHash .sha3General = .belowCnsa2ParamSet := by
  exact ⟨rfl, rfl⟩

theorem cnsa2GeneralHash_rejects_fips202InternalOnly :
    cnsa2AllowGeneralHash .fips202InternalOnly = false ∧
    cnsa2ClassifyGeneralHash .fips202InternalOnly = .internalXofOnly := by
  exact ⟨rfl, rfl⟩

theorem cnsa2AllowInternalFips202_accepts_only_internal :
    cnsa2AllowInternalFips202 .fips202InternalOnly = true ∧
    cnsa2AllowInternalFips202 .sha384 = false ∧
    cnsa2AllowInternalFips202 .sha512 = false ∧
    cnsa2AllowInternalFips202 .sha3General = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem cnsa2AllowKem_implies_category5 (a : CryptoKemAlg)
    (h : cnsa2AllowKem a = true) :
    cnsa2KemNistCategory a = 5 := by
  rw [cnsa2AllowKem_eq_true_iff] at h
  rw [h]
  rfl

theorem cnsa2AllowGeneralSig_implies_category5 (a : CryptoSigAlg)
    (h : cnsa2AllowGeneralSig a = true) :
    cnsa2SigNistCategory a = 5 := by
  rw [cnsa2AllowGeneralSig_eq_true_iff] at h
  rw [h]
  rfl

theorem cnsa2AllowFirmwareSig_implies_category5 (a : CryptoSigAlg)
    (h : cnsa2AllowFirmwareSig a = true) :
    cnsa2SigNistCategory a = 5 := by
  rw [cnsa2AllowFirmwareSig_eq_true_iff] at h
  rcases h with rfl | rfl <;> rfl

theorem cnsa2AllowAead_implies_256bit (a : CryptoAeadAlg)
    (h : cnsa2AllowAead a = true) :
    cnsa2AeadKeyBits a = 256 := by
  rw [cnsa2AllowAead_eq_true_iff] at h
  rw [h]
  rfl

theorem cnsa2AllowGeneralHash_implies_ge_384bit (a : CryptoHashAlg)
    (h : cnsa2AllowGeneralHash a = true) :
    cnsa2HashDigestBits a ≥ 384 := by
  rw [cnsa2AllowGeneralHash_eq_true_iff] at h
  rcases h with rfl | rfl <;> decide

theorem cnsa2AllowCryptoSuite_general_iff
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg) :
    cnsa2AllowCryptoSuite kem sig aead hash false = true ↔
      kem = .mlKem1024 ∧
      sig = .mlDsa87 ∧
      aead = .aes256Gcm ∧
      (hash = .sha384 ∨ hash = .sha512) := by
  unfold cnsa2AllowCryptoSuite
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    cnsa2AllowKem_eq_true_iff, cnsa2AllowGeneralSig_eq_true_iff,
    cnsa2AllowAead_eq_true_iff, cnsa2AllowGeneralHash_eq_true_iff, and_assoc]

theorem cnsa2AllowCryptoSuite_firmware_iff
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg) :
    cnsa2AllowCryptoSuite kem sig aead hash true = true ↔
      kem = .mlKem1024 ∧
      (sig = .lmsSha384M48 ∨ sig = .mlDsa87) ∧
      aead = .aes256Gcm ∧
      (hash = .sha384 ∨ hash = .sha512) := by
  unfold cnsa2AllowCryptoSuite
  simp only [↓reduceIte, Bool.and_eq_true,
    cnsa2AllowKem_eq_true_iff, cnsa2AllowFirmwareSig_eq_true_iff,
    cnsa2AllowAead_eq_true_iff, cnsa2AllowGeneralHash_eq_true_iff, and_assoc]

theorem cnsa2Suite_accepts_general_sha384 :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes256Gcm .sha384 false = true := by
  decide

theorem cnsa2Suite_accepts_general_sha512 :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes256Gcm .sha512 false = true := by
  decide

theorem cnsa2Suite_accepts_firmware_mlDsa87 :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes256Gcm .sha384 true = true := by
  decide

theorem cnsa2Suite_accepts_firmware_lms :
    cnsa2AllowCryptoSuite .mlKem1024 .lmsSha384M48 .aes256Gcm .sha384 true = true := by
  decide

theorem cnsa2Suite_rejects_bad_kem
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg)
    (hash : CryptoHashAlg) (fw : Bool)
    (h : kem ≠ .mlKem1024) :
    cnsa2AllowCryptoSuite kem sig aead hash fw = false := by
  unfold cnsa2AllowCryptoSuite
  have hk : cnsa2AllowKem kem = false := by
    cases kem <;> simp_all [cnsa2AllowKem]
  simp [hk]

theorem cnsa2Suite_rejects_bad_general_sig
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg)
    (h : sig ≠ .mlDsa87) :
    cnsa2AllowCryptoSuite kem sig aead hash false = false := by
  unfold cnsa2AllowCryptoSuite
  have hs : cnsa2AllowGeneralSig sig = false := by
    cases sig <;> simp_all [cnsa2AllowGeneralSig]
  simp [hs]

theorem cnsa2Suite_rejects_bad_firmware_sig
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg)
    (h1 : sig ≠ .lmsSha384M48) (h2 : sig ≠ .mlDsa87) :
    cnsa2AllowCryptoSuite kem sig aead hash true = false := by
  unfold cnsa2AllowCryptoSuite
  have hs : cnsa2AllowFirmwareSig sig = false := by
    cases sig <;> simp_all [cnsa2AllowFirmwareSig]
  simp [hs]

theorem cnsa2Suite_rejects_bad_aead
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg)
    (hash : CryptoHashAlg) (fw : Bool)
    (h : aead ≠ .aes256Gcm) :
    cnsa2AllowCryptoSuite kem sig aead hash fw = false := by
  unfold cnsa2AllowCryptoSuite
  have ha : cnsa2AllowAead aead = false := by
    cases aead <;> simp_all [cnsa2AllowAead]
  simp [ha]

theorem cnsa2Suite_rejects_bad_hash
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg)
    (hash : CryptoHashAlg) (fw : Bool)
    (h1 : hash ≠ .sha384) (h2 : hash ≠ .sha512) :
    cnsa2AllowCryptoSuite kem sig aead hash fw = false := by
  unfold cnsa2AllowCryptoSuite
  have hh : cnsa2AllowGeneralHash hash = false := by
    cases hash <;> simp_all [cnsa2AllowGeneralHash]
  simp [hh]

theorem cnsa2Suite_rejects_x25519_witness :
    cnsa2AllowCryptoSuite .x25519 .mlDsa87 .aes256Gcm .sha384 false = false := by
  decide

theorem cnsa2Suite_rejects_aes128_witness :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes128Gcm .sha384 false = false := by
  decide

theorem cnsa2Suite_rejects_chacha20_witness :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .chacha20Poly1305 .sha384 false = false := by
  decide

theorem cnsa2Suite_rejects_sha256_witness :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes256Gcm .sha256 false = false := by
  decide

theorem cnsa2Suite_rejects_fips202_general_witness :
    cnsa2AllowCryptoSuite .mlKem1024 .mlDsa87 .aes256Gcm .fips202InternalOnly false = false := by
  decide

theorem cnsa2Suite_rejects_lms_in_general :
    cnsa2AllowCryptoSuite .mlKem1024 .lmsSha384M48 .aes256Gcm .sha384 false = false := by
  decide

theorem cnsa2Suite_rejects_slhDsa_in_firmware :
    cnsa2AllowCryptoSuite .mlKem1024 .slhDsa .aes256Gcm .sha384 true = false := by
  decide

theorem cnsa2Suite_rejects_ed25519_all_contexts (fw : Bool) :
    cnsa2AllowCryptoSuite .mlKem1024 .ed25519 .aes256Gcm .sha384 fw = false := by
  cases fw <;> decide

theorem cnsa2Suite_general_implies_firmware
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg)
    (h : cnsa2AllowCryptoSuite kem sig aead hash false = true) :
    cnsa2AllowCryptoSuite kem sig aead hash true = true := by
  rw [cnsa2AllowCryptoSuite_general_iff] at h
  rw [cnsa2AllowCryptoSuite_firmware_iff]
  exact ⟨h.1, Or.inr h.2.1, h.2.2.1, h.2.2.2⟩

theorem cnsa2All_shor_kems_rejected :
    cnsa2AllowKem .x25519 = false ∧
    cnsa2AllowKem .ecdhP256 = false ∧
    cnsa2AllowKem .ecdhP384 = false ∧
    cnsa2AllowKem .ffdhe2048 = false ∧
    cnsa2AllowKem .rsaKeyTransport = false := by
  decide

theorem cnsa2All_shor_sigs_rejected_general_and_firmware :
    cnsa2AllowGeneralSig .ed25519 = false ∧
    cnsa2AllowGeneralSig .ecdsaP256 = false ∧
    cnsa2AllowGeneralSig .ecdsaP384 = false ∧
    cnsa2AllowGeneralSig .rsaPss = false ∧
    cnsa2AllowGeneralSig .rsaPkcs1 = false ∧
    cnsa2AllowFirmwareSig .ed25519 = false ∧
    cnsa2AllowFirmwareSig .ecdsaP256 = false ∧
    cnsa2AllowFirmwareSig .ecdsaP384 = false ∧
    cnsa2AllowFirmwareSig .rsaPss = false ∧
    cnsa2AllowFirmwareSig .rsaPkcs1 = false := by
  decide

theorem cnsa2All_sub256_aeads_and_hashes_rejected :
    cnsa2AllowAead .aes128Gcm = false ∧
    cnsa2AllowAead .aes192Gcm = false ∧
    cnsa2AllowAead .chacha20Poly1305 = false ∧
    cnsa2AllowAead .aesCbc = false ∧
    cnsa2AllowGeneralHash .sha256 = false ∧
    cnsa2AllowGeneralHash .sha224 = false ∧
    cnsa2AllowGeneralHash .sha1 = false ∧
    cnsa2AllowGeneralHash .md5 = false ∧
    cnsa2AllowGeneralHash .sha3General = false ∧
    cnsa2AllowGeneralHash .fips202InternalOnly = false := by
  decide

theorem cnsa2Suite_uniqueness_general
    (kem : CryptoKemAlg) (sig : CryptoSigAlg) (aead : CryptoAeadAlg) (hash : CryptoHashAlg)
    (h : cnsa2AllowCryptoSuite kem sig aead hash false = true) :
    cnsa2KemNistCategory kem = 5 ∧
    cnsa2SigNistCategory sig = 5 ∧
    cnsa2AeadKeyBits aead = 256 ∧
    cnsa2HashDigestBits hash ≥ 384 := by
  rw [cnsa2AllowCryptoSuite_general_iff] at h
  rcases h with ⟨rfl, rfl, rfl, rfl | rfl⟩ <;> decide

end BraceSec
