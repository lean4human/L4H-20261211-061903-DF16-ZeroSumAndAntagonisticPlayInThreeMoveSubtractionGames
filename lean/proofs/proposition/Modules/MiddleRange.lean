import Conjecture16Generalized

namespace ShortMove.MiddleRange

def Cross (b d r index residual : Nat) : Prop :=
  0 < index ∧ r < b ∧ r + index*d = b + residual ∧ residual < d

theorem cross_unique {b d r index₁ residual₁ index₂ residual₂ : Nat}
    (_positive : 0 < d)
    (first : Cross b d r index₁ residual₁)
    (second : Cross b d r index₂ residual₂) :
    index₁ = index₂ ∧ residual₁ = residual₂ := by
  obtain ⟨_, _, eq₁, bound₁⟩ := first
  obtain ⟨_, _, eq₂, bound₂⟩ := second
  have indexEq : index₁ = index₂ := by
    by_cases less : index₁ < index₂
    · have scaled := Nat.mul_le_mul_right d less
      rw [Nat.succ_mul] at scaled
      omega
    · by_cases greater : index₂ < index₁
      · have scaled := Nat.mul_le_mul_right d greater
        rw [Nat.succ_mul] at scaled
        omega
      · omega
  subst index₂
  exact ⟨rfl, by omega⟩

theorem cross_shift {b d r index residual : Nat}
    (crossing : Cross b d r index residual) (below : r+d < b) :
    Cross b d (r+d) (index-1) residual := by
  obtain ⟨positive, _, equation, bound⟩ := crossing
  have more : 1 < index := by
    by_cases one : index = 1
    · simp only [one, Nat.one_mul] at equation
      omega
    · omega
  have product : index*d = (index-1)*d+d := by
    calc
      index*d = ((index-1)+1)*d := congrArg (fun value => value*d) (by omega)
      _ = (index-1)*d+d := by rw [Nat.add_mul, Nat.one_mul]
  exact ⟨by omega, below, by omega, bound⟩

theorem cross_boundary {b d r : Nat} (below : r < b) (crossing : b ≤ r+d) :
    Cross b d r 1 (r+d-b) := by
  exact ⟨by omega, below, by omega, by omega⟩

theorem schedule_shift {b d : Nat} {index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {r : Nat} (below : r+d < b) :
    index r = index (r+d)+1 ∧ residual r = residual (r+d) := by
  have original := schedule r (by omega)
  have shifted := cross_shift original below
  have unique := cross_unique positive shifted (schedule (r+d) below)
  have indexPositive := original.1
  omega

def crossedFirst (b d : Nat) (V index residual : Nat → Nat) (r : Nat) : Int :=
  (b : Int) + V (residual r) - (index r*d : Nat)

def first (b d : Nat) (U V index residual : Nat → Nat) (block r : Nat) : Int :=
  if index r ≤ block then max (U r : Int) (crossedFirst b d V index residual r)
  else U r

def second (U V index residual : Nat → Nat) (block r : Nat) : Nat :=
  if index r ≤ block then min (V r) (U (residual r)) else V r

theorem first_nonnegative (b d : Nat) (U V index residual : Nat → Nat)
    (block r : Nat) : 0 ≤ first b d U V index residual block r := by
  unfold first
  split
  · have lower := Int.le_max_left (U r : Int) (crossedFirst b d V index residual r)
    omega
  · omega

theorem crossedFirst_shift {b d : Nat} {V index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {r : Nat} (below : r+d < b) :
    crossedFirst b d V index residual (r+d) =
      crossedFirst b d V index residual r + d := by
  obtain ⟨indices, residuals⟩ := schedule_shift positive schedule below
  unfold crossedFirst
  rw [indices, residuals, Nat.add_mul, Nat.one_mul]
  omega

theorem high_b_shift {b d : Nat} {U V index residual : Nat → Nat}
    (positive : 0 < d)
    (schedule : ∀ r, r < b → Cross b d r (index r) (residual r))
    {block r : Nat} (below : r+d < b)
    (first_mono : U r ≤ U (r+d))
    (second_stride : V (r+d) ≤ V r+d) :
    first b d U V index residual block r ≤ first b d U V index residual block (r+d) ∧
    second U V index residual block (r+d) ≤ second U V index residual block r+d := by
  obtain ⟨indices, residuals⟩ := schedule_shift positive schedule below
  have shifted := crossedFirst_shift (V := V) positive schedule below
  unfold first second
  rw [residuals]
  by_cases current : index r ≤ block
  · have next : index (r+d) ≤ block := by omega
    simp only [current, next, ↓reduceIte]
    rw [Int.max_def, Int.max_def, Nat.min_def, Nat.min_def]
    repeat (any_goals split)
    all_goals omega
  · simp only [current, ↓reduceIte]
    by_cases next : index (r+d) ≤ block
    · simp only [next, ↓reduceIte]
      rw [Int.max_def, Nat.min_def]
      repeat (any_goals split)
      all_goals omega
    · simp only [next, ↓reduceIte]
      omega

theorem selected_attains {b d : Nat} {U V index residual : Nat → Nat}
    {block r : Nat}
    (comparable : ((U r : Int) ≤ crossedFirst b d V index residual r ∧
        U (residual r) ≤ V r) ∨
      (crossedFirst b d V index residual r ≤ (U r : Int) ∧
        V r ≤ U (residual r))) :
    (first b d U V index residual block r = U r ∧
      second U V index residual block r = V r) ∨
    (index r ≤ block ∧
      first b d U V index residual block r = crossedFirst b d V index residual r ∧
      second U V index residual block r = U (residual r)) := by
  unfold first second
  by_cases available : index r ≤ block
  · simp only [available, ↓reduceIte, true_and]
    rw [Int.max_def, Nat.min_def]
    repeat (any_goals split)
    all_goals omega
  · simp [available]


end ShortMove.MiddleRange
