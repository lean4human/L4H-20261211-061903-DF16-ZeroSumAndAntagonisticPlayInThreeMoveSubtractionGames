import Mathlib

namespace FarArithmetic

def U (a r : Nat) : Nat := a * ((r / a + 1) / 2)
def V (a r : Nat) : Nat := a * (r / a / 2)

theorem forced_identity (a r : Nat) : U a r + V a r + r % a = r := by
  have split : (r / a + 1) / 2 + r / a / 2 = r / a := by omega
  unfold U V
  rw [← Nat.mul_add, split]
  exact Nat.div_add_mod r a

theorem multiple_gap {a left right : Nat} (strict : a * left < a * right) :
    a * left + a ≤ a * right := by
  have coefficients : left < right := by
    by_cases ordered : left < right
    · exact ordered
    · have bound := Nat.mul_le_mul_left a (show right ≤ left by omega)
      omega
  have bound := Nat.mul_le_mul_left a coefficients
  simpa [Nat.mul_add] using bound

theorem candidate_difference {a b r j d w : Nat} (crossing : r + j * d = b + w) :
    (b : Int) + (V a w : Int) - (j * d : Nat) - (U a r : Int) =
      (V a r : Int) - (U a w : Int) + (r % a : Nat) - (w % a : Nat) := by
  have identity_r := forced_identity a r
  have identity_w := forced_identity a w
  omega

theorem candidates_comparable {a b r j d w : Nat} (positive : 0 < a)
    (crossing : r + j * d = b + w) :
    ((U a r : Int) ≤ (b : Int) + (V a w : Int) - (j * d : Nat) ∧
      U a w ≤ V a r) ∨
    ((b : Int) + (V a w : Int) - (j * d : Nat) ≤ (U a r : Int) ∧
      V a r ≤ U a w) := by
  have difference := candidate_difference (a := a) crossing
  have rem_r := Nat.mod_lt r positive
  have rem_w := Nat.mod_lt w positive
  by_cases smaller : U a w < V a r
  · have gap : U a w + a ≤ V a r := multiple_gap smaller
    left
    omega
  · by_cases larger : V a r < U a w
    · have gap : V a r + a ≤ U a w := multiple_gap larger
      right
      omega
    · have equal : U a w = V a r := by omega
      by_cases first : (U a r : Int) ≤ (b : Int) + (V a w : Int) - (j * d : Nat)
      · exact Or.inl ⟨first, Nat.le_of_eq equal⟩
      · right
        omega

theorem U_monotone {a r s : Nat} (ordered : r ≤ s) : U a r ≤ U a s := by
  exact Nat.mul_le_mul_left a (Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.div_le_div_right ordered) 1))

theorem V_monotone {a r s : Nat} (ordered : r ≤ s) : V a r ≤ V a s := by
  exact Nat.mul_le_mul_left a (Nat.div_le_div_right (Nat.div_le_div_right ordered))

theorem scaled_half_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d)
    (offset : Nat) :
    a * (((r + d) / a + offset) / 2) ≤ a * ((r / a + offset) / 2) + d := by
  have quotient_positive : 1 ≤ d / a :=
    (Nat.le_div_iff_mul_le positive).2 (by simpa using stride)
  have expansion := Nat.add_div (a := r) (b := d) (c := a) positive
  have quotient_bound : (r + d) / a ≤ r / a + 2 * (d / a) := by
    split at expansion <;> omega
  have half_bound : ((r + d) / a + offset) / 2 ≤
      (r / a + offset) / 2 + d / a := by omega
  have scaled := Nat.mul_le_mul_left a half_bound
  rw [Nat.mul_add] at scaled
  exact Nat.le_trans scaled (Nat.add_le_add_left (Nat.mul_div_le d a) _)

theorem U_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d) :
    U a (r + d) ≤ U a r + d := by
  exact scaled_half_stride positive stride 1

theorem V_stride {a r d : Nat} (positive : 0 < a) (stride : a ≤ d) :
    V a (r + d) ≤ V a r + d := by
  simpa [V] using scaled_half_stride (r := r) positive stride 0


end FarArithmetic
