set_option autoImplicit false

namespace BraceCapstone

def wvJitDisabledWxInterp : Nat := 0
def wvProtRead : Nat := 1
def wvProtWrite : Nat := 2
def wvProtExec : Nat := 4
def maxWebOrigins : Nat := 16
def oauthStateNonceBytes : Nat := 32
def oauthDigestBytes : Nat := 48
def oauthPkceMethodCnsa2S384 : Nat := 2
def cookieSameSiteStrict : Nat := 2
def cspDefaultDenyInline : Nat := 1

def httpsSchemeId : Nat := 1
def maxOAuthPending : Nat := 64

inductive PkceMethodDecision where
  | ok
  | errClassicalCryptoForbidden
  deriving DecidableEq, Repr

def verifyPkceMethodCnsa2 (method : Nat) : PkceMethodDecision :=
  if method == oauthPkceMethodCnsa2S384 then
    PkceMethodDecision.ok
  else
    PkceMethodDecision.errClassicalCryptoForbidden

theorem oauthPkceMethodCnsa2S384_eq : oauthPkceMethodCnsa2S384 = 2 := rfl
theorem oauthDigestBytes_eq : oauthDigestBytes = 48 := rfl

theorem verifyPkceMethodCnsa2_accept_iff (method : Nat) :
    verifyPkceMethodCnsa2 method = PkceMethodDecision.ok ↔
      method = oauthPkceMethodCnsa2S384 := by
  unfold verifyPkceMethodCnsa2
  by_cases h : method = oauthPkceMethodCnsa2S384
  · simp [h]
  · simp [h]

theorem verifyPkceMethodCnsa2_rejects_classical (method : Nat)
    (hne : method ≠ oauthPkceMethodCnsa2S384) :
    verifyPkceMethodCnsa2 method = PkceMethodDecision.errClassicalCryptoForbidden := by
  unfold verifyPkceMethodCnsa2
  simp [hne]

theorem witness_pkce_rejects_plain_and_s256 :
    verifyPkceMethodCnsa2 oauthPkceMethodCnsa2S384 = PkceMethodDecision.ok ∧
    verifyPkceMethodCnsa2 0 = PkceMethodDecision.errClassicalCryptoForbidden ∧
    verifyPkceMethodCnsa2 1 = PkceMethodDecision.errClassicalCryptoForbidden := by
  decide

theorem canonical_constants_values :
    wvJitDisabledWxInterp = 0 ∧
    wvProtRead = 1 ∧
    wvProtWrite = 2 ∧
    wvProtExec = 4 ∧
    maxWebOrigins = 16 ∧
    oauthStateNonceBytes = 32 ∧
    cookieSameSiteStrict = 2 ∧
    cspDefaultDenyInline = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prot_bits_pairwise_disjoint :
    (wvProtRead &&& wvProtWrite) = 0 ∧
    (wvProtRead &&& wvProtExec) = 0 ∧
    (wvProtWrite &&& wvProtExec) = 0 := by
  decide

inductive JitPolicy where
  | disabledWxInterp
  | systemSignedOnly
  deriving DecidableEq, Repr

def JitPolicy.toCode : JitPolicy → Nat
  | .disabledWxInterp => wvJitDisabledWxInterp
  | .systemSignedOnly => 1

structure WebOrigin where
  schemeId : Nat
  hostId : Nat
  port : Nat
  deriving DecidableEq, Repr

def isValidHttpsOrigin (o : WebOrigin) : Bool :=
  (o.schemeId == httpsSchemeId) && (o.port ≥ 1) && (o.port ≤ 65535)

structure CallerToken where
  domainId : Nat
  origin : WebOrigin
  deriving DecidableEq, Repr

structure OriginDomain where
  origin : WebOrigin
  domainId : Nat
  trustUntrusted : Bool
  isSystemSignedOrigin : Bool
  jitPolicy : JitPolicy
  cspPolicy : Nat
  sameSitePolicy : Nat
  cookies : List (Nat × Nat)
  domNodes : List (Nat × Nat)
  authTokens : List (Nat × Nat)
  deriving DecidableEq, Repr

def isZeroJitEnforced (d : OriginDomain) : Bool :=
  d.trustUntrusted || !d.isSystemSignedOrigin || (d.jitPolicy == .disabledWxInterp)

def hasRead (prot : Nat) : Bool := (prot &&& wvProtRead) != 0
def hasWrite (prot : Nat) : Bool := (prot &&& wvProtWrite) != 0
def hasExec (prot : Nat) : Bool := (prot &&& wvProtExec) != 0

def isWxSafe (prot : Nat) : Bool :=
  !(hasWrite prot && hasExec prot)

def validProtBits (prot : Nat) : Bool :=
  prot ≤ wvProtRead + wvProtWrite + wvProtExec

structure CodePage where
  pageId : Nat
  ownerDomain : Nat
  prot : Nat
  everWritable : Bool
  contentHash : Nat
  deriving DecidableEq, Repr

structure WebSandbox where
  domains : List OriginDomain
  codePages : List CodePage
  nextDomainId : Nat
  nextPageId : Nat
  deriving DecidableEq, Repr

def emptySandbox : WebSandbox :=
  { domains := [], codePages := [], nextDomainId := 1, nextPageId := 1 }

def domainPolicyValid (d : OriginDomain) : Prop :=
  d.domainId ≥ 1 ∧
  isValidHttpsOrigin d.origin = true ∧
  d.sameSitePolicy = cookieSameSiteStrict ∧
  d.cspPolicy = cspDefaultDenyInline ∧
  (d.trustUntrusted = true → d.jitPolicy = .disabledWxInterp) ∧
  (d.isSystemSignedOrigin = false → d.trustUntrusted = true ∧ d.jitPolicy = .disabledWxInterp)

def pageInv (d : OriginDomain) (p : CodePage) : Prop :=
  p.ownerDomain = d.domainId ∧
  validProtBits p.prot = true ∧
  isWxSafe p.prot = true ∧
  (isZeroJitEnforced d = true → hasExec p.prot = true → p.everWritable = false)

def siteIsolationInv (s : WebSandbox) : Prop :=
  s.nextDomainId ≥ 1 ∧
  s.nextPageId ≥ 1 ∧
  s.domains.length ≤ maxWebOrigins ∧
  (∀ d ∈ s.domains, d.domainId < s.nextDomainId ∧ domainPolicyValid d) ∧
  s.domains.Pairwise (fun a b => a.origin ≠ b.origin ∧ a.domainId ≠ b.domainId) ∧
  s.codePages.Pairwise (fun a b => a.pageId ≠ b.pageId) ∧
  (∀ p ∈ s.codePages, p.pageId < s.nextPageId)

def hasOrigin (domains : List OriginDomain) (o : WebOrigin) : Bool :=
  domains.any (fun d => d.origin == o)

def registerOrigin (s : WebSandbox) (o : WebOrigin) : Option (WebSandbox × CallerToken) :=
  if s.domains.length ≥ maxWebOrigins then
    none
  else if !isValidHttpsOrigin o then
    none
  else if hasOrigin s.domains o then
    none
  else
    let did := s.nextDomainId
    let newDom : OriginDomain :=
      { origin := o
        domainId := did
        trustUntrusted := true
        isSystemSignedOrigin := false
        jitPolicy := .disabledWxInterp
        cspPolicy := cspDefaultDenyInline
        sameSitePolicy := cookieSameSiteStrict
        cookies := []
        domNodes := []
        authTokens := [] }
    let tok : CallerToken := { domainId := did, origin := o }
    some ({ s with domains := newDom :: s.domains, nextDomainId := did + 1 }, tok)

def registerSystemSignedOrigin
    (s : WebSandbox)
    (o : WebOrigin)
    (sigHash : Nat)
    (sigValid : Bool) : Option (WebSandbox × CallerToken) :=
  if sigHash == 0 || !sigValid then
    none
  else if s.domains.length ≥ maxWebOrigins then
    none
  else if !isValidHttpsOrigin o then
    none
  else if hasOrigin s.domains o then
    none
  else
    let did := s.nextDomainId
    let newDom : OriginDomain :=
      { origin := o
        domainId := did
        trustUntrusted := false
        isSystemSignedOrigin := true
        jitPolicy := .disabledWxInterp
        cspPolicy := cspDefaultDenyInline
        sameSitePolicy := cookieSameSiteStrict
        cookies := []
        domNodes := []
        authTokens := [] }
    let tok : CallerToken := { domainId := did, origin := o }
    some ({ s with domains := newDom :: s.domains, nextDomainId := did + 1 }, tok)

def findDomainById (domains : List OriginDomain) (did : Nat) : Option OriginDomain :=
  domains.find? (fun d => d.domainId == did)

def lookupKey (xs : List (Nat × Nat)) (k : Nat) : Option Nat :=
  (xs.find? (fun p => p.1 == k)).map (fun p => p.2)

inductive ResourceKind where
  | dom
  | cookie
  | authToken
  deriving DecidableEq, Repr

def putResourceInDomain (d : OriginDomain) (kind : ResourceKind) (k v : Nat) : OriginDomain :=
  match kind with
  | .dom => { d with domNodes := (k, v) :: d.domNodes }
  | .cookie => { d with cookies := (k, v) :: d.cookies }
  | .authToken => { d with authTokens := (k, v) :: d.authTokens }

def putOriginResource
    (s : WebSandbox)
    (caller : CallerToken)
    (kind : ResourceKind)
    (k v : Nat) : Option WebSandbox :=
  match findDomainById s.domains caller.domainId with
  | none => none
  | some d =>
    if d.origin == caller.origin then
      let updated := s.domains.map (fun x =>
        if x.domainId == caller.domainId then putResourceInDomain x kind k v else x)
      some { s with domains := updated }
    else
      none

def readDomainResource (d : OriginDomain) (kind : ResourceKind) (key : Nat) : Option Nat :=
  match kind with
  | .dom => lookupKey d.domNodes key
  | .cookie => lookupKey d.cookies key
  | .authToken => lookupKey d.authTokens key

def readCrossOriginResource
    (s : WebSandbox)
    (caller : CallerToken)
    (targetDomainId : Nat)
    (kind : ResourceKind)
    (key : Nat) : Option Nat :=
  match findDomainById s.domains caller.domainId, findDomainById s.domains targetDomainId with
  | some callerDom, some target =>
      if callerDom.origin == caller.origin &&
         callerDom.origin == target.origin &&
         callerDom.domainId == target.domainId &&
         callerDom.sameSitePolicy == cookieSameSiteStrict &&
         target.sameSitePolicy == cookieSameSiteStrict then
        readDomainResource target kind key
      else
        none
  | _, _ => none

def attachCookiesForRequest (target : OriginDomain) (initiator : WebOrigin) : List (Nat × Nat) :=
  if target.sameSitePolicy == cookieSameSiteStrict && target.origin == initiator then
    target.cookies
  else
    []

def cspAllowsScript (cspPolicy : Nat) (isInline : Bool) (isEval : Bool) : Bool :=
  if cspPolicy == cspDefaultDenyInline then
    !isInline && !isEval
  else
    false

def evalScriptInOrigin (d : OriginDomain) (isInline : Bool) (isEval : Bool) : Bool :=
  cspAllowsScript d.cspPolicy isInline isEval && !isZeroJitEnforced d ||
    (cspAllowsScript d.cspPolicy isInline isEval && isZeroJitEnforced d)

def evalScriptModeIsInterpreter (d : OriginDomain) : Bool :=
  isZeroJitEnforced d

def mmapDynamicPage (d : OriginDomain) (pageId : Nat) (prot : Nat) (contentHash : Nat) :
    Option CodePage :=
  if !validProtBits prot then
    none
  else if !isWxSafe prot then
    none
  else if isZeroJitEnforced d && hasExec prot then
    none
  else
    some { pageId := pageId
           ownerDomain := d.domainId
           prot := prot
           everWritable := hasWrite prot
           contentHash := contentHash }

def mprotectPage (d : OriginDomain) (p : CodePage) (newProt : Nat) : Option CodePage :=
  if p.ownerDomain != d.domainId then
    none
  else if !validProtBits newProt then
    none
  else if !isWxSafe newProt then
    none
  else if isZeroJitEnforced d && hasExec newProt && (p.everWritable || hasWrite p.prot) then
    none
  else
    some { p with
           prot := newProt
           everWritable := p.everWritable || hasWrite newProt }

def writePage (d : OriginDomain) (p : CodePage) (newHash : Nat) : Option CodePage :=
  if p.ownerDomain != d.domainId then
    none
  else if !hasWrite p.prot || hasExec p.prot then
    none
  else
    some { p with
           everWritable := true
           contentHash := newHash }

def readCodePage (d : OriginDomain) (p : CodePage) : Option Nat :=
  if p.ownerDomain != d.domainId || !hasRead p.prot then
    none
  else
    some p.contentHash

def execPage (d : OriginDomain) (p : CodePage) : Bool :=
  (p.ownerDomain == d.domainId) &&
  hasExec p.prot &&
  isWxSafe p.prot &&
  (!isZeroJitEnforced d || !p.everWritable)

def setJitPolicy (d : OriginDomain) (newPolicy : JitPolicy) : Option OriginDomain :=
  if (d.trustUntrusted || !d.isSystemSignedOrigin) && newPolicy != .disabledWxInterp then
    none
  else
    some { d with jitPolicy := newPolicy }

def mmapSandboxPage (s : WebSandbox) (caller : CallerToken) (prot contentHash : Nat) :
    Option (WebSandbox × CodePage) :=
  match findDomainById s.domains caller.domainId with
  | none => none
  | some d =>
    if d.origin != caller.origin then
      none
    else
      match mmapDynamicPage d s.nextPageId prot contentHash with
      | none => none
      | some p =>
        some ({ s with codePages := p :: s.codePages, nextPageId := s.nextPageId + 1 }, p)

private theorem find?_mem_of_some {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs ∧ p x = true := by
  exact ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

private theorem pairwise_domain_eq_implies_origin_eq {xs : List OriginDomain}
    (hpw : xs.Pairwise (fun a b => a.origin ≠ b.origin ∧ a.domainId ≠ b.domainId))
    {a b : OriginDomain} (ha : a ∈ xs) (hb : b ∈ xs) (heq : a.domainId = b.domainId) :
    a.origin = b.origin := by
  induction hpw with
  | nil => cases ha
  | cons hhead _ ih =>
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · rfl
      · exact False.elim ((hhead b hb').2 heq)
      · exact False.elim ((hhead a ha').2 heq.symm)
      · exact ih ha' hb'

theorem emptySandbox_inv : siteIsolationInv emptySandbox := by
  refine ⟨by decide, by decide, by decide, ?_, List.Pairwise.nil, List.Pairwise.nil, ?_⟩
  · intro d hd; cases hd
  · intro p hp; cases hp

theorem registerOrigin_rejects_full (s : WebSandbox) (o : WebOrigin)
    (hfull : s.domains.length ≥ maxWebOrigins) :
    registerOrigin s o = none := by
  unfold registerOrigin
  simp [hfull]

theorem registerOrigin_rejects_insecure_origin (s : WebSandbox) (o : WebOrigin)
    (hbad : isValidHttpsOrigin o = false) :
    registerOrigin s o = none := by
  unfold registerOrigin
  by_cases hfull : s.domains.length ≥ maxWebOrigins
  · simp [hfull]
  · simp [hfull, hbad]

theorem registerOrigin_preserves_inv (s s' : WebSandbox) (o : WebOrigin) (tok : CallerToken)
    (hinv : siteIsolationInv s)
    (hreg : registerOrigin s o = some (s', tok)) :
    siteIsolationInv s' := by
  unfold registerOrigin at hreg
  by_cases hfull : s.domains.length ≥ maxWebOrigins
  · simp [hfull] at hreg
  · by_cases hhttps : isValidHttpsOrigin o = false
    · simp [hfull, hhttps] at hreg
    · have hhttpsT : isValidHttpsOrigin o = true := by
        cases h : isValidHttpsOrigin o <;> simp [h] at hhttps ⊢
      by_cases hdup : hasOrigin s.domains o = true
      · simp [hfull, hhttpsT, hdup] at hreg
      · simp only [hfull, hhttpsT, hdup, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Option.some.injEq, Prod.mk.injEq] at hreg
        rcases hreg with ⟨rfl, rfl⟩
        rcases hinv with ⟨hnd, hnp, hlen, hmem, hpw, hppw, hplts⟩
        refine ⟨Nat.le_succ_of_le hnd, hnp, ?_, ?_, ?_, hppw, hplts⟩
        · simp only [List.length_cons]; omega
        · intro d hd
          simp only [List.mem_cons] at hd
          rcases hd with rfl | hd'
          · exact ⟨Nat.lt_succ_self s.nextDomainId, hnd, hhttpsT, rfl, rfl,
                   fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
          · have ⟨hdomLt, hpol⟩ := hmem d hd'
            exact ⟨Nat.lt_trans hdomLt (Nat.lt_succ_self s.nextDomainId), hpol⟩
        · refine List.Pairwise.cons ?_ hpw
          intro b hb
          have ⟨hdomLt, _⟩ := hmem b hb
          have horigNe : o ≠ b.origin := by
            intro heq
            apply hdup
            unfold hasOrigin
            rw [List.any_eq_true]
            exact ⟨b, hb, by simp [heq]⟩
          exact ⟨horigNe, Nat.ne_of_gt hdomLt⟩

theorem registerOrigin_always_forces_untrusted_zero_jit
    (s s' : WebSandbox) (o : WebOrigin) (tok : CallerToken)
    (hreg : registerOrigin s o = some (s', tok)) :
    ∃ d ∈ s'.domains,
      d.origin = o ∧
      d.domainId = tok.domainId ∧
      d.trustUntrusted = true ∧
      d.isSystemSignedOrigin = false ∧
      d.jitPolicy = .disabledWxInterp := by
  unfold registerOrigin at hreg
  by_cases hfull : s.domains.length ≥ maxWebOrigins
  · simp [hfull] at hreg
  · by_cases hhttps : isValidHttpsOrigin o = false
    · simp [hfull, hhttps] at hreg
    · have hhttpsT : isValidHttpsOrigin o = true := by
        cases h : isValidHttpsOrigin o <;> simp [h] at hhttps ⊢
      by_cases hdup : hasOrigin s.domains o = true
      · simp [hfull, hhttpsT, hdup] at hreg
      · simp only [hfull, hhttpsT, hdup, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
          Option.some.injEq, Prod.mk.injEq] at hreg
        rcases hreg with ⟨rfl, rfl⟩
        exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩

theorem registerSystemSignedOrigin_rejects_unsigned
    (s : WebSandbox) (o : WebOrigin) (sigHash : Nat) :
    registerSystemSignedOrigin s o sigHash false = none := by
  unfold registerSystemSignedOrigin
  simp

theorem crossDomain_read_rejected_under_inv (s : WebSandbox)
    (hinv : siteIsolationInv s)
    (caller : CallerToken) (targetDomainId : Nat)
    (kind : ResourceKind) (key : Nat)
    (hne : caller.domainId ≠ targetDomainId) :
    readCrossOriginResource s caller targetDomainId kind key = none := by
  unfold readCrossOriginResource
  cases hc : findDomainById s.domains caller.domainId with
  | none => rfl
  | some callerDom =>
      cases ht : findDomainById s.domains targetDomainId with
      | none => rfl
      | some target =>
          have ⟨hcMem, hcId⟩ := find?_mem_of_some hc
          have ⟨htMem, htId⟩ := find?_mem_of_some ht
          have hcid : callerDom.domainId = caller.domainId := eq_of_beq hcId
          have htid : target.domainId = targetDomainId := eq_of_beq htId
          have hdomNe : callerDom.domainId ≠ target.domainId := by omega
          have horigNe : callerDom.origin ≠ target.origin := by
            intro horigEq
            have : callerDom.domainId = target.domainId := by
              have hpw := hinv.2.2.2.2.1
              have hdomPair : ∀ {xs : List OriginDomain},
                  xs.Pairwise (fun a b => a.origin ≠ b.origin ∧ a.domainId ≠ b.domainId) →
                  ∀ {a b : OriginDomain}, a ∈ xs → b ∈ xs → a.origin = b.origin → a.domainId = b.domainId := by
                intro xs hpw'
                induction hpw' with
                | nil => intro a _ ha; cases ha
                | cons hhead _ ih =>
                  intro a b ha hb ho
                  simp only [List.mem_cons] at ha hb
                  rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
                  · rfl
                  · exact False.elim ((hhead b hb').1 ho)
                  · exact False.elim ((hhead a ha').1 ho.symm)
                  · exact ih ha' hb' ho
              exact hdomPair hpw hcMem htMem horigEq
            exact hdomNe this
          have hbeq : (callerDom.origin == target.origin) = false := by
            cases h : (callerDom.origin == target.origin) with
            | false => rfl
            | true => exact False.elim (horigNe (eq_of_beq h))
          simp [hbeq]

theorem sameOrigin_sameSiteStrict_cookie_attached (d : OriginDomain)
    (hstrict : d.sameSitePolicy = cookieSameSiteStrict) :
    attachCookiesForRequest d d.origin = d.cookies := by
  unfold attachCookiesForRequest
  simp [hstrict]

theorem crossOrigin_sameSiteStrict_cookie_stripped (d : OriginDomain) (initiator : WebOrigin)
    (hdiff : d.origin ≠ initiator) :
    attachCookiesForRequest d initiator = [] := by
  unfold attachCookiesForRequest
  have hbeq : (d.origin == initiator) = false := by
    cases h : (d.origin == initiator) with
    | false => rfl
    | true => exact False.elim (hdiff (eq_of_beq h))
  simp [hbeq]

theorem cspAllowsScript_nondefault_fails_closed (policy : Nat) (isInline isEval : Bool)
    (hne : policy ≠ cspDefaultDenyInline) :
    cspAllowsScript policy isInline isEval = false := by
  unfold cspAllowsScript
  have hb : (policy == cspDefaultDenyInline) = false := by
    cases h : (policy == cspDefaultDenyInline) with
    | false => rfl
    | true => exact False.elim (hne (eq_of_beq h))
  simp [hb]

theorem cspDefaultDenyInline_blocks_inline_and_eval :
    cspAllowsScript cspDefaultDenyInline true false = false ∧
    cspAllowsScript cspDefaultDenyInline false true = false ∧
    cspAllowsScript cspDefaultDenyInline true true = false := by
  decide

theorem mmapDynamicPage_rejects_rwx (d : OriginDomain) (pageId contentHash : Nat) :
    mmapDynamicPage d pageId (wvProtRead + wvProtWrite + wvProtExec) contentHash = none := by
  unfold mmapDynamicPage
  have hval : validProtBits (wvProtRead + wvProtWrite + wvProtExec) = true := by decide
  have hwx : isWxSafe (wvProtRead + wvProtWrite + wvProtExec) = false := by decide
  simp [hval, hwx]

theorem mmapDynamicPage_rejects_exec_when_untrusted_even_if_jit_flag_set
    (d : OriginDomain) (pageId prot contentHash : Nat)
    (hu : d.trustUntrusted = true)
    (hex : hasExec prot = true) :
    mmapDynamicPage d pageId prot contentHash = none := by
  unfold mmapDynamicPage isZeroJitEnforced
  by_cases hval : validProtBits prot = true
  · by_cases hwx : isWxSafe prot = true
    · simp [hval, hwx, hu, hex]
    · simp [hval, hwx]
  · simp [hval]

theorem mprotectPage_rejects_w_to_x_when_untrusted_even_if_jit_flag_set
    (d : OriginDomain) (p : CodePage) (newProt : Nat)
    (hu : d.trustUntrusted = true)
    (hw : p.everWritable = true ∨ hasWrite p.prot = true)
    (hex : hasExec newProt = true) :
    mprotectPage d p newProt = none := by
  unfold mprotectPage isZeroJitEnforced
  by_cases hown : (p.ownerDomain != d.domainId) = true
  · simp [hown]
  · by_cases hval : validProtBits newProt = true
    · by_cases hwx : isWxSafe newProt = true
      · cases hw with
        | inl hev => simp [hown, hval, hwx, hu, hev, hex]
        | inr hwp => simp [hown, hval, hwx, hu, hwp, hex]
      · simp [hown, hval, hwx]
    · simp [hown, hval]

theorem execPage_blocks_previously_writable_when_untrusted
    (d : OriginDomain) (p : CodePage)
    (hu : d.trustUntrusted = true)
    (hever : p.everWritable = true) :
    execPage d p = false := by
  unfold execPage isZeroJitEnforced
  simp [hu, hever]

theorem setJitPolicy_rejected_for_untrusted_or_unsigned (d : OriginDomain)
    (hbad : d.trustUntrusted = true ∨ d.isSystemSignedOrigin = false) :
    setJitPolicy d .systemSignedOnly = none := by
  unfold setJitPolicy
  have hne : (JitPolicy.systemSignedOnly != JitPolicy.disabledWxInterp) = true := by decide
  cases hbad with
  | inl hu => simp [hu, hne]
  | inr hs => simp [hs, hne]

theorem readCodePage_requires_read_bit (d : OriginDomain) (p : CodePage)
    (hnr : hasRead p.prot = false) :
    readCodePage d p = none := by
  unfold readCodePage
  simp [hnr]

theorem mmapSandboxPage_preserves_inv
    (s s' : WebSandbox) (caller : CallerToken) (prot contentHash : Nat) (p : CodePage)
    (hinv : siteIsolationInv s)
    (hmap : mmapSandboxPage s caller prot contentHash = some (s', p)) :
    siteIsolationInv s' := by
  unfold mmapSandboxPage at hmap
  cases hfd : findDomainById s.domains caller.domainId with
  | none => simp [hfd] at hmap
  | some d =>
    simp only [hfd] at hmap
    by_cases ho : (d.origin != caller.origin) = true
    · simp [ho] at hmap
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hmap
      cases hm : mmapDynamicPage d s.nextPageId prot contentHash with
      | none => simp [hm] at hmap
      | some pg =>
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl⟩
        have hpid : pg.pageId = s.nextPageId := by
          unfold mmapDynamicPage at hm
          by_cases h1 : (!validProtBits prot) = true
          · simp [h1] at hm
          · by_cases h2 : (!isWxSafe prot) = true
            · simp [h1, h2] at hm
            · by_cases h3 : (isZeroJitEnforced d && hasExec prot) = true
              · simp [h1, h2, h3] at hm
              · simp [h1, h2, h3] at hm
                subst hm
                rfl
        rcases hinv with ⟨hnd, hnp, hlen, hmem, hpw, hppw, hplts⟩
        refine ⟨hnd, Nat.le_succ_of_le hnp, hlen, hmem, hpw, ?_, ?_⟩
        · refine List.Pairwise.cons ?_ hppw
          intro q hq
          have hqlt := hplts q hq
          omega
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact show q.pageId < s.nextPageId + 1 by rw [hpid]; exact Nat.lt_succ_self s.nextPageId
          · exact Nat.lt_trans (hplts q hq') (Nat.lt_succ_self s.nextPageId)

def allBytesValid (xs : List Nat) : Bool :=
  xs.all (fun b => b < 256)

def hasNonZeroByte (xs : List Nat) : Bool :=
  xs.any (fun b => b != 0)

def ctDiffBytesAux (a b : List Nat) (acc : Nat) : Nat :=
  match a, b with
  | [], [] => acc
  | x :: xs, y :: ys => ctDiffBytesAux xs ys (acc ||| (x ^^^ y))
  | _, _ => 1

def ctDiffBytes (a b : List Nat) : Nat :=
  if a.length == b.length then ctDiffBytesAux a b 0 else 1

def ctEqBytes (a b : List Nat) : Bool :=
  ctDiffBytes a b == 0

private theorem nat_lor_eq_zero_iff (x y : Nat) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => Nat.testBit n i) h
      simp [Nat.testBit_or] at hi
      simp [hi.1]
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => Nat.testBit n i) h
      simp [Nat.testBit_or] at hi
      simp [hi.2]
  · intro ⟨hx, hy⟩
    subst hx; subst hy; rfl

private theorem nat_xor_eq_zero_iff (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h
    simp [Nat.testBit_xor] at hi
    exact hi
  · intro h
    subst h
    exact Nat.xor_self x

theorem ctDiffBytesAux_eq_zero_iff (a b : List Nat) (acc : Nat) :
    ctDiffBytesAux a b acc = 0 ↔ acc = 0 ∧ a = b := by
  induction a generalizing b acc with
  | nil =>
      cases b with
      | nil => simp [ctDiffBytesAux]
      | cons y ys => simp [ctDiffBytesAux]
  | cons x xs ih =>
      cases b with
      | nil => simp [ctDiffBytesAux]
      | cons y ys =>
          simp only [ctDiffBytesAux, ih, nat_lor_eq_zero_iff, nat_xor_eq_zero_iff, List.cons.injEq]
          constructor
          · intro ⟨⟨hacc, hxy⟩, hxs⟩; exact ⟨hacc, hxy, hxs⟩
          · intro ⟨hacc, hxy, hxs⟩; exact ⟨⟨hacc, hxy⟩, hxs⟩

theorem ctEqBytes_eq_true_iff (a b : List Nat) :
    ctEqBytes a b = true ↔ a = b := by
  unfold ctEqBytes ctDiffBytes
  by_cases hlen : (a.length == b.length) = true
  · simp only [hlen, ↓reduceIte, beq_iff_eq, ctDiffBytesAux_eq_zero_iff, true_and]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro heq; subst heq; simp at hlen

def originDiffNat (a b : WebOrigin) : Nat :=
  (a.schemeId ^^^ b.schemeId) ||| (a.hostId ^^^ b.hostId) ||| (a.port ^^^ b.port)

theorem originDiffNat_eq_zero_iff (a b : WebOrigin) :
    originDiffNat a b = 0 ↔ a = b := by
  unfold originDiffNat
  simp only [nat_lor_eq_zero_iff, nat_xor_eq_zero_iff]
  cases a; cases b
  constructor
  · intro ⟨⟨hs, hh⟩, hp⟩; subst hs; subst hh; subst hp; rfl
  · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

structure OAuthPending where
  stateNonce : List Nat
  codeChallenge : List Nat
  targetOrigin : WebOrigin
  expiresAtMs : Nat
  used : Bool
  fenceCount : Nat
  deriving DecidableEq, Repr

structure OAuthStore where
  entries : List OAuthPending
  deriving DecidableEq, Repr

def validOAuthPending (p : OAuthPending) : Prop :=
  p.stateNonce.length = oauthStateNonceBytes ∧
  allBytesValid p.stateNonce = true ∧
  p.codeChallenge.length = oauthDigestBytes ∧
  allBytesValid p.codeChallenge = true ∧
  hasNonZeroByte p.codeChallenge = true ∧
  isValidHttpsOrigin p.targetOrigin = true

def oauthStoreInv (store : OAuthStore) : Prop :=
  store.entries.length ≤ maxOAuthPending ∧
  (∀ p ∈ store.entries, validOAuthPending p) ∧
  store.entries.Pairwise (fun a b => a.stateNonce ≠ b.stateNonce)

def hasNonce (entries : List OAuthPending) (nonce : List Nat) : Bool :=
  entries.any (fun p => ctEqBytes p.stateNonce nonce)

def hasUniqueNonces (entries : List OAuthPending) : Bool :=
  match entries with
  | [] => true
  | p :: ps => !hasNonce ps p.stateNonce && hasUniqueNonces ps

def issueOAuthPending
    (store : OAuthStore)
    (nonce challenge : List Nat)
    (origin : WebOrigin)
    (nowMs expiresAtMs : Nat) : Option OAuthStore :=
  if store.entries.length ≥ maxOAuthPending then
    none
  else if !isValidHttpsOrigin origin then
    none
  else if nonce.length != oauthStateNonceBytes || !allBytesValid nonce then
    none
  else if challenge.length != oauthDigestBytes || !allBytesValid challenge || !hasNonZeroByte challenge then
    none
  else if expiresAtMs ≤ nowMs then
    none
  else if hasNonce store.entries nonce then
    none
  else
    let entry : OAuthPending :=
      { stateNonce := nonce
        codeChallenge := challenge
        targetOrigin := origin
        expiresAtMs := expiresAtMs
        used := false
        fenceCount := 0 }
    some { entries := entry :: store.entries }

inductive OAuthVerifyResult where
  | accepted (store : OAuthStore)
  | rejectedBurned (store : OAuthStore)
  | rejectedNoMatch
  | rejectedInvalidStore
  | rejectedBadState
  deriving DecidableEq, Repr

def verifyEntryConstantTime
    (hashFn : List Nat → List Nat)
    (p : OAuthPending)
    (callbackOrigin : WebOrigin)
    (callbackState : List Nat)
    (callbackVerifier : List Nat)
    (nowMs : Nat) : Nat × Nat :=
  let nonceDiff := ctDiffBytes p.stateNonce callbackState
  let originDiff := originDiffNat p.targetOrigin callbackOrigin
  let pkceDiff := ctDiffBytes (hashFn callbackVerifier) p.codeChallenge
  let usedDiff := if p.used then 1 else 0
  let expDiff := if nowMs < p.expiresAtMs then 0 else 1
  (nonceDiff, nonceDiff ||| originDiff ||| pkceDiff ||| usedDiff ||| expDiff)

def processOAuthEntries
    (hashFn : List Nat → List Nat)
    (entries : List OAuthPending)
    (callbackOrigin : WebOrigin)
    (callbackState : List Nat)
    (callbackVerifier : List Nat)
    (nowMs : Nat) : OAuthVerifyResult :=
  match entries with
  | [] => .rejectedNoMatch
  | p :: ps =>
    let (nonceDiff, fullDiff) :=
      verifyEntryConstantTime hashFn p callbackOrigin callbackState callbackVerifier nowMs
    if fullDiff == 0 then
      let updated := { p with used := true, fenceCount := p.fenceCount + 1 }
      .accepted { entries := updated :: ps }
    else if nonceDiff == 0 && !p.used then
      let burned := { p with used := true }
      .rejectedBurned { entries := burned :: ps }
    else
      match processOAuthEntries hashFn ps callbackOrigin callbackState callbackVerifier nowMs with
      | .accepted st => .accepted { entries := p :: st.entries }
      | .rejectedBurned st => .rejectedBurned { entries := p :: st.entries }
      | other => other

def verifyOAuthCallback
    (hashFn : List Nat → List Nat)
    (store : OAuthStore)
    (callbackOrigin : WebOrigin)
    (callbackState : List Nat)
    (callbackVerifier : List Nat)
    (nowMs : Nat) : OAuthVerifyResult :=
  if callbackState.length != oauthStateNonceBytes || !allBytesValid callbackState then
    .rejectedBadState
  else if !hasUniqueNonces store.entries then
    .rejectedInvalidStore
  else
    processOAuthEntries hashFn store.entries callbackOrigin callbackState callbackVerifier nowMs

theorem issueOAuthPending_rejects_full
    (store : OAuthStore) (nonce challenge : List Nat) (origin : WebOrigin) (nowMs exp : Nat)
    (hfull : store.entries.length ≥ maxOAuthPending) :
    issueOAuthPending store nonce challenge origin nowMs exp = none := by
  unfold issueOAuthPending
  simp [hfull]

theorem issueOAuthPending_rejects_nonbyte_nonce
    (store : OAuthStore) (nonce challenge : List Nat) (origin : WebOrigin) (nowMs exp : Nat)
    (hbad : allBytesValid nonce = false) :
    issueOAuthPending store nonce challenge origin nowMs exp = none := by
  unfold issueOAuthPending
  by_cases h1 : store.entries.length ≥ maxOAuthPending
  · simp [h1]
  · by_cases h2 : isValidHttpsOrigin origin = false
    · simp [h1, h2]
    · simp [h1, h2, hbad]

theorem issueOAuthPending_rejects_short_challenge
    (store : OAuthStore) (nonce challenge : List Nat) (origin : WebOrigin) (nowMs exp : Nat)
    (hlen : challenge.length ≠ oauthDigestBytes) :
    issueOAuthPending store nonce challenge origin nowMs exp = none := by
  unfold issueOAuthPending
  have hb : (challenge.length != oauthDigestBytes) = true := bne_iff_ne.mpr hlen
  by_cases h1 : store.entries.length ≥ maxOAuthPending
  · simp [h1]
  · by_cases h2 : isValidHttpsOrigin origin = false
    · simp [h1, h2]
    · by_cases h3 : (nonce.length != oauthStateNonceBytes || !allBytesValid nonce) = true
      · simp [h1, h2, h3]
      · simp [h1, h2, h3, hb]

theorem issueOAuthPending_rejects_http_origin
    (store : OAuthStore) (nonce challenge : List Nat) (origin : WebOrigin) (nowMs exp : Nat)
    (hhttp : isValidHttpsOrigin origin = false) :
    issueOAuthPending store nonce challenge origin nowMs exp = none := by
  unfold issueOAuthPending
  by_cases h1 : store.entries.length ≥ maxOAuthPending
  · simp [h1]
  · simp [h1, hhttp]

theorem verifyOAuthCallback_rejects_duplicate_nonce_store
    (hashFn : List Nat → List Nat) (store : OAuthStore)
    (o : WebOrigin) (st ver : List Nat) (nowMs : Nat)
    (hlen : st.length = oauthStateNonceBytes)
    (hbytes : allBytesValid st = true)
    (hdup : hasUniqueNonces store.entries = false) :
    verifyOAuthCallback hashFn store o st ver nowMs = .rejectedInvalidStore := by
  unfold verifyOAuthCallback
  simp [hlen, hbytes, hdup]

private theorem processOAuthEntries_all_used_rejects
    (hashFn : List Nat → List Nat) (entries : List OAuthPending)
    (o : WebOrigin) (st ver : List Nat) (nowMs : Nat)
    (hused : ∀ p ∈ entries, p.stateNonce = st → p.used = true) :
    processOAuthEntries hashFn entries o st ver nowMs = .rejectedNoMatch := by
  induction entries with
  | nil => rfl
  | cons p ps ih =>
    unfold processOAuthEntries verifyEntryConstantTime
    by_cases hnd : ctDiffBytes p.stateNonce st = 0
    · have heq : p.stateNonce = st :=
        (ctEqBytes_eq_true_iff p.stateNonce st).mp (by simp [ctEqBytes, hnd])
      have hpu : p.used = true := hused p List.mem_cons_self heq
      simp [hnd, hpu, ih (fun q hq => hused q (List.mem_cons_of_mem p hq))]
    · have hne : (ctDiffBytes p.stateNonce st == 0) = false := by
        cases h : (ctDiffBytes p.stateNonce st == 0) with
        | false => rfl
        | true => exact False.elim (hnd (eq_of_beq h))
      have hfullNe : ((ctDiffBytes p.stateNonce st ||| originDiffNat p.targetOrigin o |||
          ctDiffBytes (hashFn ver) p.codeChallenge ||| (if p.used then 1 else 0) |||
          (if nowMs < p.expiresAtMs then 0 else 1)) == 0) = false := by
        cases hf : ((ctDiffBytes p.stateNonce st ||| originDiffNat p.targetOrigin o |||
            ctDiffBytes (hashFn ver) p.codeChallenge ||| (if p.used then 1 else 0) |||
            (if nowMs < p.expiresAtMs then 0 else 1)) == 0) with
        | false => rfl
        | true =>
          have h0 := eq_of_beq hf
          simp only [nat_lor_eq_zero_iff] at h0
          exact False.elim (hnd h0.1.1.1.1)
      simp [hfullNe, hne, ih (fun q hq => hused q (List.mem_cons_of_mem p hq))]

theorem verifyOAuthCallback_rejects_used_nonce
    (hashFn : List Nat → List Nat) (store : OAuthStore)
    (o : WebOrigin) (st ver : List Nat) (nowMs : Nat)
    (hused : ∀ p ∈ store.entries, p.stateNonce = st → p.used = true) :
    verifyOAuthCallback hashFn store o st ver nowMs = .rejectedBadState
      ∨ verifyOAuthCallback hashFn store o st ver nowMs = .rejectedInvalidStore
      ∨ verifyOAuthCallback hashFn store o st ver nowMs = .rejectedNoMatch := by
  unfold verifyOAuthCallback
  by_cases hb : (st.length != oauthStateNonceBytes || !allBytesValid st) = true
  · exact Or.inl (by simp [hb])
  · by_cases hu : (!hasUniqueNonces store.entries) = true
    · exact Or.inr (Or.inl (by simp [hb, hu]))
    · exact Or.inr (Or.inr (by simp [hb, hu, processOAuthEntries_all_used_rejects hashFn store.entries o st ver nowMs hused]))

def originBank : WebOrigin := { schemeId := 1, hostId := 100, port := 443 }
def originEvil : WebOrigin := { schemeId := 1, hostId := 666, port := 443 }
def originHttp : WebOrigin := { schemeId := 0, hostId := 777, port := 80 }

def nonce32A : List Nat := List.replicate oauthStateNonceBytes 7
def nonce32B : List Nat := List.replicate oauthStateNonceBytes 9
def challenge48A : List Nat := List.replicate oauthDigestBytes 5
def sampleHash (xs : List Nat) : List Nat := xs

theorem witness_evil_cannot_register_without_zero_jit :
    (match registerOrigin emptySandbox originEvil with
     | none => false
     | some (s1, tok) =>
       match s1.domains.head? with
       | none => false
       | some d =>
         d.trustUntrusted &&
         (d.jitPolicy == .disabledWxInterp) &&
         (setJitPolicy d .systemSignedOnly == none) &&
         (tok.domainId == 1)) = true := by
  decide

theorem witness_untrusted_with_forced_jit_flag_still_blocks_exec_and_w_to_x :
    let d : OriginDomain :=
      { origin := originEvil, domainId := 1, trustUntrusted := true,
        isSystemSignedOrigin := false, jitPolicy := .systemSignedOnly,
        cspPolicy := cspDefaultDenyInline, sameSitePolicy := cookieSameSiteStrict,
        cookies := [], domNodes := [], authTokens := [] }
    mmapDynamicPage d 1 (wvProtRead + wvProtExec) 10 = none ∧
    (do
      let p ← mmapDynamicPage d 2 (wvProtRead + wvProtWrite) 10
      mprotectPage d p (wvProtRead + wvProtExec)) = none := by
  decide

theorem witness_csp_nondefault_fails_closed :
    cspAllowsScript 0 false false = false ∧
    cspAllowsScript 99 true true = false := by
  decide

theorem witness_oauth_rejects_http_nonbyte_and_1byte_challenge :
    issueOAuthPending { entries := [] } nonce32A challenge48A originHttp 0 1000 = none ∧
    issueOAuthPending { entries := [] } (List.replicate 32 99999) challenge48A originBank 0 1000 = none ∧
    issueOAuthPending { entries := [] } nonce32A [0] originBank 0 1000 = none := by
  decide

theorem witness_oauth_pkce_failure_burns_nonce_and_blocks_retry :
    (match issueOAuthPending { entries := [] } nonce32A challenge48A originBank 0 1000 with
     | none => false
     | some st0 =>
       match verifyOAuthCallback sampleHash st0 originBank nonce32A (List.replicate 48 8) 10 with
       | .rejectedBurned st1 =>
         match verifyOAuthCallback sampleHash st1 originBank nonce32A challenge48A 20 with
         | .rejectedNoMatch => true
         | _ => false
       | _ => false) = true := by
  decide

theorem witness_oauth_first_use_succeeds_and_replay_fails :
    (match issueOAuthPending { entries := [] } nonce32A challenge48A originBank 0 1000 with
     | none => false
     | some st0 =>
       match verifyOAuthCallback sampleHash st0 originBank nonce32A challenge48A 10 with
       | .accepted st1 =>
         match verifyOAuthCallback sampleHash st1 originBank nonce32A challenge48A 20 with
         | .rejectedNoMatch => true
         | _ => false
       | _ => false) = true := by
  decide

theorem witness_reachable_sandbox_populates_and_isolates :
    (match registerOrigin emptySandbox originBank with
     | none => false
     | some (s1, tokBank) =>
       match registerOrigin s1 originEvil with
       | none => false
       | some (s2, tokEvil) =>
         match putOriginResource s2 tokBank .cookie 1 9991 with
         | none => false
         | some s3 =>
           readCrossOriginResource s3 tokBank tokBank.domainId .cookie 1 == some 9991 &&
           readCrossOriginResource s3 tokEvil tokBank.domainId .cookie 1 == none) = true := by
  decide

def oauthFlowTtlMs64 : BitVec 64 := BitVec.ofNat 64 300000
def maxSpentNonceTombstones : Nat := 256
def spentNonceBloomWords : Nat := 64

structure StrictOriginPolicyEntry where
  isHttps : Bool
  port : BitVec 16
  execMode : Nat
  cookieSameSite : Nat
  cspPolicy : Nat
  deriving DecidableEq

def isStrictOriginPolicy (e : StrictOriginPolicyEntry) : Bool :=
  e.isHttps &&
    e.port != BitVec.ofNat 16 0 &&
    e.execMode == wvJitDisabledWxInterp &&
    e.cookieSameSite == cookieSameSiteStrict &&
    e.cspPolicy == cspDefaultDenyInline

theorem isStrictOriginPolicy_rejects_http_or_port_zero
    (e : StrictOriginPolicyEntry)
    (hBad : e.isHttps = false ∨ e.port = BitVec.ofNat 16 0) :
    isStrictOriginPolicy e = false := by
  rcases hBad with hHttp | hPort
  · simp [isStrictOriginPolicy, hHttp]
  · simp [isStrictOriginPolicy, hPort]

structure Bloom64 where
  words : List (BitVec 64)
  deriving DecidableEq

def emptyBloom64 : Bloom64 :=
  { words := List.replicate spentNonceBloomWords (BitVec.ofNat 64 0) }

def bloomProbeWordIdx (digestTag : BitVec 64) (k : Nat) : Nat :=
  ((digestTag.toNat >>> (k * 8)) + k * 13) % spentNonceBloomWords

def bloomProbeBitMask (digestTag : BitVec 64) (k : Nat) : BitVec 64 :=
  let shift := ((digestTag.toNat >>> (k * 8 + 3)) + k) % 64
  (BitVec.ofNat 64 1) <<< shift

def setBloomBit (b : Bloom64) (wordIdx : Nat) (mask : BitVec 64) : Bloom64 :=
  { words := b.words.mapIdx (fun i w => if i == wordIdx then w ||| mask else w) }

def bloomInsertTag (b : Bloom64) (digestTag : BitVec 64) : Bloom64 :=
  let b0 := setBloomBit b (bloomProbeWordIdx digestTag 0) (bloomProbeBitMask digestTag 0)
  let b1 := setBloomBit b0 (bloomProbeWordIdx digestTag 1) (bloomProbeBitMask digestTag 1)
  let b2 := setBloomBit b1 (bloomProbeWordIdx digestTag 2) (bloomProbeBitMask digestTag 2)
  let b3 := setBloomBit b2 (bloomProbeWordIdx digestTag 3) (bloomProbeBitMask digestTag 3)
  let b4 := setBloomBit b3 (bloomProbeWordIdx digestTag 4) (bloomProbeBitMask digestTag 4)
  setBloomBit b4 (bloomProbeWordIdx digestTag 5) (bloomProbeBitMask digestTag 5)

def bloomHasBit (b : Bloom64) (wordIdx : Nat) (mask : BitVec 64) : Bool :=
  match b.words[wordIdx]? with
  | none => false
  | some w => (w &&& mask) != BitVec.ofNat 64 0

def bloomContainsTag (b : Bloom64) (evicted : Bool) (digestTag : BitVec 64) : Bool :=
  evicted &&
    bloomHasBit b (bloomProbeWordIdx digestTag 0) (bloomProbeBitMask digestTag 0) &&
    bloomHasBit b (bloomProbeWordIdx digestTag 1) (bloomProbeBitMask digestTag 1) &&
    bloomHasBit b (bloomProbeWordIdx digestTag 2) (bloomProbeBitMask digestTag 2) &&
    bloomHasBit b (bloomProbeWordIdx digestTag 3) (bloomProbeBitMask digestTag 3) &&
    bloomHasBit b (bloomProbeWordIdx digestTag 4) (bloomProbeBitMask digestTag 4) &&
    bloomHasBit b (bloomProbeWordIdx digestTag 5) (bloomProbeBitMask digestTag 5)

structure SpentNonceRing where
  ring : List (BitVec 64)
  head : Nat
  bloom : Bloom64
  evicted : Bool
  deriving DecidableEq

def emptySpentNonceRing : SpentNonceRing :=
  { ring := []
    head := 0
    bloom := emptyBloom64
    evicted := false }

def isSpentNonceExact (r : SpentNonceRing) (digestTag : BitVec 64) : Bool :=
  r.ring.any (fun t => t == digestTag)

def isSpentNonceDigest (r : SpentNonceRing) (digestTag : BitVec 64) : Bool :=
  isSpentNonceExact r digestTag || bloomContainsTag r.bloom r.evicted digestTag

def recordSpentNonceTag (r : SpentNonceRing) (digestTag : BitVec 64) : SpentNonceRing :=
  if isSpentNonceExact r digestTag then
    r
  else if r.ring.length < maxSpentNonceTombstones then
    { r with
      ring := r.ring ++ [digestTag]
      head := (r.head + 1) % maxSpentNonceTombstones }
  else
    let slot := r.head % maxSpentNonceTombstones
    let evictedTag := r.ring[slot]?.getD (BitVec.ofNat 64 0)
    let nextBloom := bloomInsertTag r.bloom evictedTag
    let nextRing := r.ring.mapIdx (fun i t => if i == slot then digestTag else t)
    { ring := nextRing
      head := (slot + 1) % maxSpentNonceTombstones
      bloom := nextBloom
      evicted := true }

structure OAuthFlow64 where
  flowId : BitVec 64
  originId : BitVec 32
  domainId : BitVec 32
  originGen : BitVec 32
  pkceMethod : BitVec 32
  createdAtMs : BitVec 64
  expiresAtMs : BitVec 64
  stateDigest : BitVec 64
  pkceChallenge : BitVec 64
  consumed : Bool
  active : Bool
  deriving DecidableEq

structure OAuthSandbox64 where
  lastOAuthNowMs : BitVec 64
  spent : SpentNonceRing
  flows : List OAuthFlow64
  deriving DecidableEq

inductive OAuthCallback64Result where
  | ok (sb : OAuthSandbox64)
  | errExpired (sb : OAuthSandbox64)
  | errFailed (sb : OAuthSandbox64)
  deriving DecidableEq

def satAdd64 (a b : BitVec 64) : BitVec 64 :=
  if a.toNat + b.toNat ≥ 18446744073709551616 then BitVec.ofNat 64 18446744073709551615 else a + b

def registerOAuthFlow64
    (sb : OAuthSandbox64) (flowId : BitVec 64)
    (originId domainId originGen : BitVec 32)
    (policy : StrictOriginPolicyEntry)
    (stateDigest pkceChallenge : BitVec 64) (nowMs : BitVec 64) : Option OAuthSandbox64 :=
  if !isStrictOriginPolicy policy then
    none
  else if nowMs < sb.lastOAuthNowMs then
    none
  else if isSpentNonceDigest sb.spent stateDigest || sb.flows.any (fun f => f.active && f.stateDigest == stateDigest) then
    none
  else
    let entry : OAuthFlow64 :=
      { flowId := flowId
        originId := originId
        domainId := domainId
        originGen := originGen
        pkceMethod := BitVec.ofNat 32 oauthPkceMethodCnsa2S384
        createdAtMs := nowMs
        expiresAtMs := satAdd64 nowMs oauthFlowTtlMs64
        stateDigest := stateDigest
        pkceChallenge := pkceChallenge
        consumed := false
        active := true }
    some { sb with lastOAuthNowMs := nowMs, flows := entry :: sb.flows }

def burnOAuthFlow64 (sb : OAuthSandbox64) (flowId : BitVec 64) (digest : BitVec 64) : OAuthSandbox64 :=
  { sb with
    spent := recordSpentNonceTag sb.spent digest
    flows := sb.flows.map (fun f =>
      if f.flowId == flowId then { f with consumed := true, pkceChallenge := BitVec.ofNat 64 0 } else f) }

def verifyOAuthCallback64
    (sb : OAuthSandbox64) (flowId : BitVec 64)
    (originId domainId originGen : BitVec 32)
    (policy : StrictOriginPolicyEntry)
    (stateDigest pkceVerifierHash : BitVec 64)
    (nowMs : BitVec 64) : OAuthCallback64Result :=
  if !isStrictOriginPolicy policy then
    .errFailed sb
  else
    match sb.flows.find? (fun f => f.active && f.flowId == flowId) with
    | none => .errFailed sb
    | some f =>
      if f.consumed || f.originId != originId || f.domainId != domainId || f.originGen != originGen ||
          f.pkceMethod != BitVec.ofNat 32 oauthPkceMethodCnsa2S384 || f.stateDigest != stateDigest then
        .errFailed sb
      else
        let expired := nowMs < sb.lastOAuthNowMs || nowMs < f.createdAtMs || nowMs > f.expiresAtMs
        let pkceBad := f.pkceChallenge != pkceVerifierHash
        if expired || pkceBad then
          let burned := burnOAuthFlow64 sb flowId f.stateDigest
          if expired then .errExpired burned else .errFailed burned
        else
          let burned := burnOAuthFlow64 { sb with lastOAuthNowMs := nowMs } flowId f.stateDigest
          .ok burned

theorem bloomHasBit_setBloomBit_self
    (b : Bloom64) (idx : Nat) (mask : BitVec 64)
    (hLen : idx < b.words.length) (hMask : mask ≠ BitVec.ofNat 64 0) :
    bloomHasBit (setBloomBit b idx mask) idx mask = true := by
  unfold bloomHasBit setBloomBit
  simp only [List.getElem?_mapIdx, List.getElem?_eq_getElem hLen, beq_self_eq_true, ↓reduceIte,
    Option.map_some, bne_iff_ne]
  have hDist : (b.words[idx] ||| mask) &&& mask = mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases (mask.getLsbD i) <;> simp
  rw [hDist]
  exact hMask

theorem witness_oauth_ttl_burn_and_strict_origin_blocks_replay :
    let pol : StrictOriginPolicyEntry :=
      { isHttps := true, port := BitVec.ofNat 16 443, execMode := 0, cookieSameSite := 2, cspPolicy := 1 }
    let badPortPol : StrictOriginPolicyEntry :=
      { isHttps := true, port := BitVec.ofNat 16 0, execMode := 0, cookieSameSite := 2, cspPolicy := 1 }
    let sb0 : OAuthSandbox64 := { lastOAuthNowMs := BitVec.ofNat 64 1000, spent := emptySpentNonceRing, flows := [] }
    let bloom1 := bloomInsertTag emptyBloom64 (BitVec.ofNat 64 0x1122334455667788)
    isStrictOriginPolicy badPortPol = false ∧
      bloomContainsTag bloom1 true (BitVec.ofNat 64 0x1122334455667788) = true ∧
      (match registerOAuthFlow64 sb0 (BitVec.ofNat 64 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) pol (BitVec.ofNat 64 0xAA) (BitVec.ofNat 64 0xBB) (BitVec.ofNat 64 1000) with
       | none => false
       | some sb1 =>
         match verifyOAuthCallback64 sb1 (BitVec.ofNat 64 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) pol (BitVec.ofNat 64 0xAA) (BitVec.ofNat 64 0xBB) (BitVec.ofNat 64 400000) with
         | .errExpired sbBurned =>
           isSpentNonceDigest sbBurned.spent (BitVec.ofNat 64 0xAA) &&
             (registerOAuthFlow64 sbBurned (BitVec.ofNat 64 2) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) (BitVec.ofNat 32 1) pol (BitVec.ofNat 64 0xAA) (BitVec.ofNat 64 0xBB) (BitVec.ofNat 64 400001)).isNone
         | _ => false) = true := by
  decide

end BraceCapstone
