import Lean
import Lean.Util.CollectAxioms
import BraceSys

set_option autoImplicit false

open Lean

namespace BraceSysAxioms

def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

def minTheoremFloor : Nat := 100

def isBraceSysModule (modName : Name) : Bool :=
  modName == `BraceSys || (`BraceSys).isPrefixOf modName

run_cmd do
  let env ← getEnv
  let mut theoremCount : Nat := 0
  let mut opaqueCount : Nat := 0
  let mut axiomDeclCount : Nat := 0
  let mut badAxioms : List (Name × Name) := []
  let mut usedAxioms : NameSet := {}
  let header := env.header
  for idx in [:header.moduleNames.size] do
    let modName := header.moduleNames[idx]!
    if isBraceSysModule modName then
      let modData := header.moduleData[idx]!
      for name in modData.constNames do
        match env.find? name with
        | none => pure ()
        | some ci =>
          if ci.isUnsafe && !name.isInternal then
            throwError m!"Disallowed unsafe constant in {modName}: {name}"
          match ci with
          | .opaqueInfo _ =>
            opaqueCount := opaqueCount + 1
            throwError m!"Disallowed opaqueInfo constant in {modName}: {name}"
          | .axiomInfo _ =>
            axiomDeclCount := axiomDeclCount + 1
            throwError m!"Disallowed axiom declaration in {modName}: {name}"
          | .thmInfo _ =>
            if !name.isInternal && !name.isInternalDetail then
              theoremCount := theoremCount + 1
            let axs ← Lean.collectAxioms name
            for ax in axs do
              usedAxioms := usedAxioms.insert ax
              if !allowedAxioms.contains ax then
                badAxioms := (name, ax) :: badAxioms
          | _ =>
            let axs ← Lean.collectAxioms name
            for ax in axs do
              usedAxioms := usedAxioms.insert ax
              if !allowedAxioms.contains ax then
                badAxioms := (name, ax) :: badAxioms
  if !badAxioms.isEmpty then
    throwError m!"Disallowed axioms found: {badAxioms}"
  if theoremCount < minTheoremFloor then
    throwError m!"Theorem count {theoremCount} is below floor {minTheoremFloor}"
  let axList := usedAxioms.toList.mergeSort (fun a b => a.toString < b.toString)
  logInfo m!"Axiom firewall OK: theorems={theoremCount} opaque={opaqueCount} axiomDecls={axiomDeclCount} axioms={axList}"

end BraceSysAxioms
