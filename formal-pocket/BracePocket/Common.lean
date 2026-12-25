set_option autoImplicit false

namespace BracePocket

inductive LockState where
  | bfu
  | screenLocked
  | unlocked
  | emergencyWiped
  deriving DecidableEq, Repr

def LockState.isUnlocked : LockState → Bool
  | .unlocked => true
  | _ => false

theorem lockState_unlocked_iff (s : LockState) :
    s.isUnlocked = true ↔ s = .unlocked := by
  cases s <;> simp [LockState.isUnlocked]

end BracePocket
