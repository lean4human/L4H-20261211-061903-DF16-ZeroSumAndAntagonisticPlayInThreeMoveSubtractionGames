import Conjecture16Generalized
import FarTwoMove
import FarArithmetic

namespace ShortMove.TwoMoveBridge

theorem U_add_a {a r : Nat} (positive : 0 < a) :
    FarArithmetic.U a (r+a) = a + FarArithmetic.V a r := by
  unfold FarArithmetic.U FarArithmetic.V
  rw [Nat.add_div_right r positive]
  have half : (r / a + 1 + 1) / 2 = r / a / 2 + 1 := by omega
  rw [half, Nat.mul_add, Nat.mul_one, Nat.add_comm]

theorem V_add_a {a r : Nat} (positive : 0 < a) :
    FarArithmetic.V a (r+a) = FarArithmetic.U a r := by
  unfold FarArithmetic.V FarArithmetic.U
  rw [Nat.add_div_right r positive]

theorem below_bridge {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) :
    ∀ r, r < b → A r = FarArithmetic.U a r ∧ B r = FarArithmetic.V a r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro below
    by_cases terminal : r < a
    · have zero := game.terminal r (by
        rintro ⟨s, member, legal⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl <;> omega)
      simpa [FarArithmetic.U, FarArithmetic.V, Nat.div_eq_of_lt terminal] using zero
    · have step := FarTwoMove.below_recursion game (by omega : a ≤ r) below
      have child := ih (r-a) (by omega) (by omega)
      have shift : r-a+a = r := by omega
      have first := U_add_a (r := r-a) positive
      have second := V_add_a (r := r-a) positive
      rw [shift] at first second
      omega

private theorem short_bounds {a b : Nat} (positive : 0 < a)
    (ordered : a ≤ b) (short : b ≤ 2*a) :
    ∀ s, s ∈ [a,b] → 0 < s ∧ s ≤ b ∧ b ≤ 2*s := by
  intro s member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl <;> omega

theorem next_bridge {a b v : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) (below : v < b) :
    A (b+v) = b + FarArithmetic.V a v ∧ B (b+v) = FarArithmetic.U a v := by
  have child := below_bridge game positive ordered v below
  by_cases far : 2*a ≤ b
  · have step := FarTwoMove.large_recursion game positive far (by omega : b ≤ b+v)
    simpa only [Nat.add_sub_cancel_left, child.1, child.2] using step
  · have invariants := short_move_invariants game (M := b) (by simp)
      (short_bounds positive ordered (by omega)) (b+v)
    have high := (invariants.1 0 (Nat.dvd_zero b) (by omega) (by omega)).2 (by omega)
    have anchor := invariants.2.2.2 (by omega : b ≤ b+v)
    rw [Nat.add_sub_cancel_left] at anchor
    have quotient : v / a < 2 := (Nat.div_lt_iff_lt_mul positive).2 (by omega)
    have vanish : FarArithmetic.V a v = 0 := by
      simp [FarArithmetic.V, Nat.div_eq_of_lt quotient]
    constructor <;> omega

theorem second_minimal {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) :
    ∀ s, Legal (fun s => s ∈ [a,b]) n s → B n ≤ A (n-s) := by
  intro s legal
  by_cases large : b ≤ n
  · by_cases far : 2*a ≤ b
    · have extrema := FarTwoMove.b_attains_both_extrema game positive far large
      rw [extrema.2.2.1]
      exact (extrema.2.2.2 s legal).2
    · have bounds := short_bounds positive ordered (show b ≤ 2*a by omega)
      have anchor := (short_move_invariants game (M := b) (by simp) bounds n).2.2.2 large
      have shift := (short_move_invariants game (M := b) (by simp) bounds (n-s)).2.1
        s legal.1 (by have := (bounds s legal.1).2.1; omega)
      rw [show n-s-(b-s) = n-b by have := (bounds s legal.1).2.1; omega] at shift
      omega
  · have member := legal.1
    have allowed := legal.2
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl
    · exact Nat.le_of_eq (FarTwoMove.below_recursion game allowed (by omega)).2
    · omega

theorem score_agreement {a b : Nat} {A B : Nat → Nat} {z : Nat → Int}
    (game : AvA (fun s => s ∈ [a,b]) A B)
    (score : Score (fun s => s ∈ [a,b]) z) (positive : 0 < a)
    (ordered : a ≤ b) : ∀ n, z n = Margin A B n := by
  apply margin_eq_score (fun s member => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> omega) game score
  intro n s legal
  have first := (game.preferred n s legal).1
  have second := second_minimal game positive ordered s legal
  unfold Margin
  omega

theorem score_bounds {a b : Nat} {z : Nat → Int}
    (score : Score (fun s => s ∈ [a,b]) z) (positive : 0 < a)
    (ordered : a ≤ b) : ∀ n, 0 ≤ z n ∧ z n ≤ b ∧ (n < b → z n ≤ a) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) n s
    · obtain ⟨s, legal, value⟩ := score.selected n available
      have member := legal.1
      have allowed := legal.2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      have pos : 0 < s := by rcases member with rfl | rfl <;> omega
      have bound : s ≤ b := by rcases member with rfl | rfl <;> omega
      have child := ih (n-s) (by omega)
      have nonnegative : 0 ≤ z n := by
        by_cases large : b ≤ n
        · have prev := ih (n-b) (by omega)
          have best := score.upper n b ⟨by simp, large⟩
          omega
        · have smallmove : s = a := by rcases member with equal | equal <;> omega
          have prev := child.2.2 (by omega)
          omega
      refine ⟨nonnegative, by omega, ?_⟩
      intro small
      have smallmove : s = a := by rcases member with equal | equal <;> omega
      omega
    · have zero := score.terminal n available
      constructor
      · omega
      constructor
      · omega
      · intro _; omega

theorem margin_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (positive : 0 < a)
    (ordered : a ≤ b) (n : Nat) : 0 ≤ Margin A B n ∧ Margin A B n ≤ b := by
  have moves_positive : ∀ s ∈ [a,b], 0 < s := by
    intro s member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with rfl | rfl <;> omega
  have score := actual_score [a,b] moves_positive
  have agreement := score_agreement game score positive ordered n
  have bounds := score_bounds score positive ordered n
  omega


end ShortMove.TwoMoveBridge
