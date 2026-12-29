import Conjecture16Generalized

namespace ShortMove.NearMiddle

def g (a b c k r : Nat) : Nat :=
  if b ≤ r then b else if a ≤ r then a else if k > 0 ∧ 2*b-c ≤ r then 2*b-c else 0

def v (a b r : Nat) : Nat := if a+b ≤ r then a else 0

theorem dominant_selected {S A B} (game : AvA S A B) (h P Q : Nat)
    (bounds : ∀ s, Legal S h s → s + B (h-s) ≤ P ∧ Q ≤ A (h-s))
    (attains : ∃ s, Legal S h s ∧ s + B (h-s) = P ∧ A (h-s) = Q) :
    A h = P ∧ B h = Q ∧ ∀ s, Legal S h s → B h ≤ A (h-s) := by
  obtain ⟨best, legal, first, second⟩ := attains
  obtain ⟨chosen, chosenLegal, chosenFirst, chosenSecond⟩ :=
    game.selected h ⟨best, legal⟩
  have bestBound := game.preferred h best legal
  have chosenBound := bounds chosen chosenLegal
  have firstEq : A h = P := by omega
  have secondEq : B h = Q := by
    have := bestBound.2 (by omega)
    omega
  exact ⟨firstEq, secondEq, fun s hs => by have := (bounds s hs).2; omega⟩

theorem g_bounds {a b c k r : Nat} (hab : a < b) (_hba : b ≤ 2*a)
    (_hca : a+b ≤ c) : g a b c k r ≤ r ∧ g a b c k r ≤ b := by
  unfold g
  repeat (any_goals split)
  all_goals omega

theorem g_mono {a b c k r t : Nat} (hab : a < b) (_hba : b ≤ 2*a)
    (_hca : a+b ≤ c) (hrt : r ≤ t) : g a b c k r ≤ g a b c k t := by
  unfold g
  repeat (any_goals split)
  all_goals omega

theorem phases {a b c : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b,c]) A B)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : a+b ≤ c) (hcb : c < 2*b) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c) + (if high then c else 0) + r →
      A h = k*c + (if high then c + v a b r else g a b c k r) ∧
      B h = k*c + (if high then g a b c k r else v a b r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro k r high hr heq
    have low (j t : Nat) (ht : t < c) (hlt : 2*(j*c)+t < h) :=
      ih (2*(j*c)+t) hlt j t false ht (by simp)
    have upper (j t : Nat) (ht : t < c) (hlt : 2*(j*c)+c+t < h) :=
      ih (2*(j*c)+c+t) hlt j t true ht (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte] at low
    simp only [↓reduceIte] at upper
    have pos (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> omega
    cases high
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢
      have same (s : Nat) (hs : s ∈ [a,b]) (hsr : s ≤ r) :
          A (h-s) = k*c + g a b c k (r-s) ∧ B (h-s) = k*c + v a b (r-s) := by
        have hspos : 0 < s := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl <;> omega
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        rw [eq]
        exact ⟨(low k (r-s) (by omega) (by omega)).1,
          (low k (r-s) (by omega) (by omega)).2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢
        by_cases hterminal : r < a
        · have none : ¬ ∃ s, Legal (fun s => s ∈ [a,b,c]) h s := by
            rintro ⟨s, hs, hle⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have term := game.terminal h none
          simp [g, v, show ¬ b ≤ r by omega, show ¬ a ≤ r by omega,
            show ¬ a+b ≤ r by omega, term.1, term.2]
        · apply dominant_selected game
          · intro s hs
            obtain ⟨mem, le⟩ := hs
            have small : s ∈ [a,b] := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
              omega
            have child := same s small (by omega)
            simp only [Nat.zero_mul, Nat.zero_add] at child
            rw [child.1, child.2]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            rcases mem with mem | mem | mem <;> subst s
            all_goals try omega
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
          · by_cases hbr : b ≤ r
            · refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
              all_goals have child := same b (by simp) hbr
              all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
              · rw [child.2]; simp [g, v, hbr, show ¬ a+b ≤ r-b by omega]
              · rw [child.1]; unfold g v; repeat (any_goals split)
                all_goals omega
            · refine ⟨a, ⟨by simp, by omega⟩, ?_, ?_⟩
              all_goals have child := same a (by simp) (by omega)
              all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
              all_goals simp only [child.1, child.2]; unfold g v
              all_goals repeat (any_goals split)
              all_goals omega
      | succ j =>
        have block : (j+1)*c = j*c+c := Nat.succ_mul j c
        have heapEq : h = 2*(j*c+c)+r := by simpa only [block] using heq
        have cross (s : Nat) (hs : s ∈ [a,b,c]) (hrs : r < s) :
            A (h-s) = j*c+c+v a b (c+r-s) ∧
            B (h-s) = j*c+g a b c j (c+r-s) := by
          have hsc : s ≤ c := by simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs; rcases hs with rfl | rfl | rfl <;> omega
          have eq : h-s = 2*(j*c)+c+(c+r-s) := by omega
          rw [eq]
          have child := upper j (c+r-s) (by omega) (by have := pos s hs; omega)
          exact ⟨by omega, child.2.1⟩
        apply dominant_selected game
        · intro s hs
          obtain ⟨mem, le⟩ := hs
          by_cases hsr : s ≤ r
          · have sm : s ∈ [a,b] := by
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
              omega
            have child := same s sm hsr
            rw [child.1, child.2]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at sm
            rcases sm with rfl | rfl
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
          · have child := cross s mem (by omega)
            rw [child.1, child.2, block]
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            rcases mem with rfl | rfl | rfl
            all_goals unfold g v
            all_goals repeat (any_goals split)
            all_goals omega
        · by_cases exceptional : j = 0 ∧ 2*b-c ≤ r ∧ r < a
          · obtain ⟨hj, her, hra⟩ := exceptional
            subst j
            have child := cross b (by simp) (by omega)
            refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals simp only [Nat.zero_mul, Nat.zero_add] at child
            all_goals simp only [child.1, child.2]
            all_goals simp only [g, v]
            all_goals repeat (any_goals split)
            all_goals omega
          · have child := cross c (by simp) hr
            have offset : c+r-c = r := by omega
            rw [offset] at child
            refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals simp only [child.1, child.2, block]
            all_goals simp only [g]
            all_goals repeat (any_goals split)
            all_goals omega
    · simp only [↓reduceIte] at heq ⊢
      have big := low k r hr (by omega)
      have ceq : h-c = 2*(k*c)+r := by omega
      apply dominant_selected game
      · intro s hs
        obtain ⟨mem, le⟩ := hs
        by_cases sc : s = c
        · subst s; rw [ceq, big.1, big.2.1]; omega
        · have sb : s ≤ b := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
            omega
          have sp := pos s mem
          by_cases hsr : s ≤ r
          · have eq : h-s = 2*(k*c)+c+(r-s) := by omega
            have child := upper k (r-s) (by omega) (by omega)
            rw [eq, child.1, child.2.1]
            have gb := g_bounds (k := k) (r := r-s) hab hba hca
            have gr := g_bounds (k := k) (r := r) hab hba hca
            unfold v; repeat (any_goals split)
            all_goals omega
          · have eq : h-s = 2*(k*c)+(c+r-s) := by omega
            have child := low k (c+r-s) (by omega) (by omega)
            rw [eq, child.1, child.2.1]
            have gm := g_mono (k := k) (r := r) (t := c+r-s) hab hba hca (by omega)
            unfold v; repeat (any_goals split)
            all_goals omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

theorem agreement {a b c : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : a+b ≤ c) (hcb : c < 2*b) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have remainder := Nat.mod_lt heap (show 0 < 2*c by omega)
  have decomposition := Nat.mod_add_div heap (2*c)
  have normalize : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [normalize] at decomposition
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases low : heap % (2*c) < c
    · exact (phases game ha hab hbc hba hca hcb heap (heap/(2*c))
        (heap%(2*c)) false low (by simp; omega)).2.2 s hs
    · exact (phases game ha hab hbc hba hca hcb heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega

end ShortMove.NearMiddle
