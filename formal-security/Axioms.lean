import Lean
import BraceSec

set_option autoImplicit false

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

private def targetModules : List Name :=
  [
    `BraceSec.KeystoreAeadFbe,
    `BraceSec.Tls13StateMachine,
    `BraceSec.LocalInstallPerm,
    `BraceSec.LocalPkgInstallProofs,
    `BraceSec.Cnsa2PolicyGuard,
    `BraceSec.Cnsa2Aes256Gcm,
    `BraceSec.Cnsa2Sha384Sha512,
    `BraceSec.Cnsa2PqcKemDsaLms
  ]

private def minTheoremFloor : Nat := 910

private def isUserTheoremName (n : Name) : Bool :=
  match n with
  | .str (.str .anonymous "BraceSec") s => !s.startsWith "_" && !s.endsWith "_eq_def"
  | _ => false

private def checkBraceSecAxioms : MetaM Unit := do
  let env ← getEnv
  let mut theoremCount : Nat := 0
  let mut opaqueCount : Nat := 0
  let mut axiomCount : Nat := 0
  let mut badAxioms : List (Name × Name) := []
  let mut seenAxioms : List Name := []
  let mut checkedModules : Nat := 0
  for i in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if targetModules.contains modName then
      checkedModules := checkedModules + 1
      let modData := env.header.moduleData[i]!
      for info in modData.constants do
        let name := info.name
        match info with
        | .opaqueInfo _ =>
          opaqueCount := opaqueCount + 1
        | .axiomInfo _ =>
          axiomCount := axiomCount + 1
        | .thmInfo _ =>
          if isUserTheoremName name then
            theoremCount := theoremCount + 1
          let axs ← Lean.collectAxioms name
          for ax in axs do
            if !seenAxioms.contains ax then
              seenAxioms := ax :: seenAxioms
            if !allowedAxioms.contains ax then
              badAxioms := (name, ax) :: badAxioms
        | _ =>
          let axs ← Lean.collectAxioms name
          for ax in axs do
            if !seenAxioms.contains ax then
              seenAxioms := ax :: seenAxioms
            if !allowedAxioms.contains ax then
              badAxioms := (name, ax) :: badAxioms
  if checkedModules != targetModules.length then
    throwError s!"Axioms check failed: checkedModules={checkedModules} != {targetModules.length}"
  if opaqueCount != 0 then
    throwError s!"Axioms check failed: found {opaqueCount} opaqueInfo declarations"
  if axiomCount != 0 then
    throwError s!"Axioms check failed: found {axiomCount} axiomInfo declarations"
  if !badAxioms.isEmpty then
    throwError s!"Axioms check failed: disallowed axioms: {badAxioms}"
  if theoremCount < minTheoremFloor then
    throwError s!"Axioms check failed: theoremCount={theoremCount} < minTheoremFloor={minTheoremFloor}"
  IO.println s!"Axioms OK: modules={checkedModules} theorems={theoremCount} opaques={opaqueCount} axioms={axiomCount} used={seenAxioms}"

run_meta checkBraceSecAxioms
