import NearMiddle
import TwoMoveBridge

namespace ShortMove.PhaseTransport

structure ProfileSteps (a b c : Nat) (A0 B0 : Nat → Nat)
    (P Q : Nat → Nat → Nat) : Prop where
  initial : ∀ r, r < c → P 0 r = A0 r ∧ Q 0 r = B0 r
  profile_bound : ∀ k r, r < c → P k r ≤ r
  odd_crossover : ∀ k r s, r < c → s ∈ [a,b] → r < s →
    P k r ≤ P k (r+c-s) ∧ s+Q k (r+c-s) ≤ c+Q k r
  even_same : ∀ k r s, r < c → s ∈ [a,b] → s ≤ r →
    s+Q (k+1) (r-s) ≤ P (k+1) r ∧ Q (k+1) r ≤ P (k+1) (r-s)
  even_wrap : ∀ k r s, r < c → s ∈ [a,b] → r < s →
    (s+P k (r+c-s) : Int)-c ≤ (P (k+1) r : Int) ∧
      Q (k+1) r ≤ Q k (r+c-s)
  even_c : ∀ k r, r < c →
    P k r ≤ P (k+1) r ∧ Q (k+1) r ≤ Q k r
  even_attains : ∀ k r, r < c →
    (P (k+1) r = P k r ∧ Q (k+1) r = Q k r) ∨
    (r < b ∧ (P (k+1) r : Int) = (b+P k (r+c-b) : Int)-c ∧
      Q (k+1) r = Q k (r+c-b))

theorem phases {a b c : Nat} {A0 B0 A B : Nat → Nat} {P Q : Nat → Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (steps : ProfileSteps a b c A0 B0 P Q)
    (game : AvA (fun s => s ∈ [a,b,c]) A B) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c)+(if high then c else 0)+r →
      A h = k*c+(if high then c+Q k r else P k r) ∧
      B h = k*c+(if high then P k r else Q k r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have embed (s : Nat) (hs : s ∈ [a,b]) : s ∈ [a,b,c] := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inl hs
    · exact Or.inr (Or.inl hs)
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
    cases high
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq ⊢
      have same (s : Nat) (hs : s ∈ [a,b]) (hsr : s ≤ r) :
          A (h-s) = k*c+P k (r-s) ∧ B (h-s) = k*c+Q k (r-s) := by
        have sp := positive s (embed s hs)
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        have child := low k (r-s) (by omega) (by omega)
        rw [eq]
        exact ⟨child.1, child.2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢ same
        have initial := steps.initial r hr
        rw [initial.1, initial.2]
        by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) r s
        · apply NearMiddle.dominant_selected game
          · intro s hs
            have small : s ∈ [a,b] := by
              have := hs.1
              have := hs.2
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at *
              omega
            have legal : Legal (fun s => s ∈ [a,b]) r s := ⟨small, by have := hs.2; omega⟩
            have child := same s small legal.2
            have initChild := steps.initial (r-s) (by omega)
            rw [child.1, child.2, initChild.1, initChild.2]
            exact ⟨(old.preferred r s legal).1,
              TwoMoveBridge.second_minimal old ha (by omega) s legal⟩
          · obtain ⟨s, hs, first, second⟩ := old.selected r available
            have child := same s hs.1 hs.2
            have initChild := steps.initial (r-s) (by omega)
            refine ⟨s, ⟨embed s hs.1, by have := hs.2; omega⟩, ?_, ?_⟩
            · rw [child.2, initChild.2]; omega
            · rw [child.1, initChild.1]; omega
        · have none : ¬ ∃ s, Legal (fun s => s ∈ [a,b,c]) h s := by
            rintro ⟨s, hs, le⟩
            apply available
            refine ⟨s, ?_, by omega⟩
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
            omega
          have term := game.terminal h none
          have oldterm := old.terminal r available
          exact ⟨by omega, by omega, fun s hs => False.elim (none ⟨s, hs⟩)⟩
      | succ j =>
        have block : (j+1)*c = j*c+c := Nat.succ_mul j c
        have cross (s : Nat) (hs : s ∈ [a,b,c]) (hrs : r < s) :
            A (h-s) = j*c+c+Q j (r+c-s) ∧
            B (h-s) = j*c+P j (r+c-s) := by
          have sc : s ≤ c := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have sp := positive s hs
          have eq : h-s = 2*(j*c)+c+(r+c-s) := by omega
          have child := upper j (r+c-s) (by omega) (by omega)
          rw [eq]
          exact ⟨by have := child.1; omega, child.2.1⟩
        apply NearMiddle.dominant_selected game
        · intro s hs
          by_cases sc : s = c
          · subst s
            have child := cross c (by simp) hr
            simp only [Nat.add_sub_cancel] at child
            have bounds := steps.even_c j r hr
            rw [child.1, child.2, block]; omega
          · have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              omega
            by_cases sr : s ≤ r
            · have child := same s small sr
              have bounds := steps.even_same j r s hr small sr
              rw [child.1, child.2]; omega
            · have child := cross s hs.1 (by omega)
              have bounds := steps.even_wrap j r s hr small (by omega)
              rw [child.1, child.2, block]; omega
        · rcases steps.even_attains j r hr with unchanged | wrap
          · have child := cross c (by simp) hr
            simp only [Nat.add_sub_cancel] at child
            refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals omega
          · have child := cross b (by simp) wrap.1
            refine ⟨b, ⟨by simp, by omega⟩, ?_, ?_⟩
            all_goals omega
    · simp only [↓reduceIte] at heq ⊢
      have big := low k r hr (by omega)
      have ceq : h-c = 2*(k*c)+r := by omega
      apply NearMiddle.dominant_selected game
      · intro s hs
        by_cases sc : s = c
        · subst s; rw [ceq, big.1, big.2.1]; omega
        · have small : s ∈ [a,b] := by
            have := hs.1
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
            omega
          have sb : s ≤ b := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at small
            rcases small with rfl | rfl <;> omega
          have sp := positive s hs.1
          by_cases sr : s ≤ r
          · have eq : h-s = 2*(k*c)+c+(r-s) := by omega
            have child := upper k (r-s) (by omega) (by omega)
            have bound := steps.profile_bound k r hr
            have childBound := steps.profile_bound k (r-s) (by omega)
            rw [eq, child.1, child.2.1]; omega
          · have eq : h-s = 2*(k*c)+(r+c-s) := by omega
            have child := low k (r+c-s) (by omega) (by omega)
            have bounds := steps.odd_crossover k r s hr small (by omega)
            rw [eq, child.1, child.2.1]; omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

theorem agreement {a b c : Nat} {A0 B0 : Nat → Nat} {P Q : Nat → Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (steps : ProfileSteps a b c A0 B0 P Q) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have remainder := Nat.mod_lt heap (show 0 < 2*c by omega)
  have decomposition := Nat.mod_add_div heap (2*c)
  have normalize : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by
    rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [normalize] at decomposition
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases low : heap%(2*c) < c
    · exact (phases ha hab hbc old steps game heap (heap/(2*c))
        (heap%(2*c)) false low (by simp; omega)).2.2 s hs
    · exact (phases ha hab hbc old steps game heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega


end ShortMove.PhaseTransport
