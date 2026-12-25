import Lean.Elab.Command
import BraceKernel

set_option autoImplicit false

open Lean

namespace Axioms

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def libraries : List Name := [`BraceKernel]

structure Seen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

def library (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m ← env.header.moduleNames[i.toNat]?
  let r := m.getRoot
  if r ∈ libraries then some r else none

def isStdRoot (r : Name) : Bool :=
  r == `Init || r == `Std || r == `Lean

def isNonStd (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i =>
    match env.header.moduleNames[i.toNat]? with
    | none => true
    | some m => !isStdRoot m.getRoot

def follow (env : Environment) : Nat → List Name → Seen → Seen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then follow env n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => follow env n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if isNonStd env c then { s with hidden := c :: s.hidden } else s
          | _ => s
        follow env n (more ++ cs) s

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isWritten (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !env.isProjectionFn c && (declRangeExt.find? (level := .server) env c).isSome

run_cmd
  let env ← getEnv
  let mut all : List Name := []
  let mut opaqueConsts : List Name := []
  let mut count : NameMap Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot ∈ libraries then
      for info in d.constants do
        match info with
        | .opaqueInfo _ => opaqueConsts := info.name :: opaqueConsts
        | _ => pure ()
        if isTheorem info then
          all := info.name :: all
          if isWritten env info.name then count := count.insert m.getRoot ((count.find? m.getRoot).getD 0 + 1)
  unless opaqueConsts.isEmpty do throwError "opaque definitions in BraceKernel: {opaqueConsts}"
  let s := follow env 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ 620 do throwError "only {total} theorems were read"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}"

end Axioms
