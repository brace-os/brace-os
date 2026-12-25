import Lean
import BraceCapstone

set_option autoImplicit false

open Lean Elab Command

namespace BraceCapstoneAxioms

def minTheoremFloor : Nat := 108

def allowedAxioms : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

def isBraceCapstoneDecl (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => false
  | some modIdx =>
    let modName := env.header.moduleNames[modIdx.toNat]!
    modName.getRoot == `BraceCapstone

def isUserTheoremName (name : Name) : Bool :=
  !name.isInternal &&
  match name with
  | .str _ s =>
    !s.startsWith "eq_" &&
    !s.startsWith "proof_" &&
    !s.startsWith "match_"
  | _ => false

elab "verify_bracecapstone_axioms" : command => do
  let env ← getEnv
  let mut thmCount : Nat := 0
  let mut opaqueCount : Nat := 0
  let mut axiomCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut badUnsafe : Array Name := Array.empty
  let mut badAxioms : Array (Name × Name) := Array.empty
  for (name, info) in env.constants.map₂.toList do
    if isBraceCapstoneDecl env name then
      match info with
      | .opaqueInfo _ => opaqueCount := opaqueCount + 1
      | .axiomInfo _ => axiomCount := axiomCount + 1
      | .thmInfo _ =>
        if isUserTheoremName name then
          thmCount := thmCount + 1
      | _ => pure ()
      if info.isUnsafe && !name.isInternal then
        unsafeCount := unsafeCount + 1
        badUnsafe := badUnsafe.push name
  let mods := env.header.moduleNames
  for i in [:mods.size] do
    if mods[i]!.getRoot == `BraceCapstone then
      let mdata := env.header.moduleData[i]!
      for info in mdata.constants do
        let name := info.name
        match info with
        | .opaqueInfo _ => opaqueCount := opaqueCount + 1
        | .axiomInfo _ => axiomCount := axiomCount + 1
        | .thmInfo _ =>
          if isUserTheoremName name then
            thmCount := thmCount + 1
          let axs ← liftCoreM (Lean.collectAxioms name)
          for ax in axs do
            if !allowedAxioms.contains ax then
              badAxioms := badAxioms.push (name, ax)
        | .defnInfo _ =>
          let axs ← liftCoreM (Lean.collectAxioms name)
          for ax in axs do
            if !allowedAxioms.contains ax then
              badAxioms := badAxioms.push (name, ax)
        | _ => pure ()
        if info.isUnsafe && !name.isInternal && !name.toString.endsWith "_unsafe_rec" then
          unsafeCount := unsafeCount + 1
          badUnsafe := badUnsafe.push name
  if thmCount < minTheoremFloor then
    throwError "theorem count {thmCount} is below minTheoremFloor {minTheoremFloor}"
  if opaqueCount != 0 then
    throwError "found {opaqueCount} forbidden opaqueInfo declaration(s)"
  if axiomCount != 0 then
    throwError "found {axiomCount} forbidden axiomInfo declaration(s)"
  if unsafeCount != 0 then
    throwError "found {unsafeCount} forbidden unsafe declaration(s): {badUnsafe.toList}"
  if !badAxioms.isEmpty then
    throwError "found disallowed axioms: {badAxioms.toList}"
  logInfo m!"BraceCapstone axiom audit PASS: theorems={thmCount} floor={minTheoremFloor} opaque=0 axiom=0 unsafe=0 disallowedAxioms=0"

verify_bracecapstone_axioms

end BraceCapstoneAxioms
