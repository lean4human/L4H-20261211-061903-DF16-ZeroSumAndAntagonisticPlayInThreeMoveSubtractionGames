import MiddleRange

namespace ShortMove.MiddleRange

def index (b d r : Nat) : Nat := (b-r-1)/d+1

def residual (b d r : Nat) : Nat := d - 1 - (b-r-1)%d

theorem actual_schedule {b d : Nat} (positive : 0 < d) :
    ∀ r, r < b → Cross b d r (index b d r) (residual b d r) := by
  intro r below
  have div := Nat.mod_add_div (b-r-1) d
  have rem := Nat.mod_lt (b-r-1) positive
  have mul : (b-r-1)/d*d = d*((b-r-1)/d) := Nat.mul_comm _ _
  unfold Cross index residual
  refine ⟨Nat.succ_pos _, below, ?_, by omega⟩
  rw [Nat.add_mul, Nat.one_mul, mul]
  omega

end ShortMove.MiddleRange
