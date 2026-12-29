import NearMiddle

namespace ShortMove.LargeMove

def ShiftBounds (a b c : Nat) (A0 B0 : Nat → Nat) : Prop :=
  ∀ r s, r < c → s ∈ [a,b] → r < s →
    A0 (r+(c-s)) ≤ (c-s)+A0 r ∧ B0 r ≤ B0 (r+(c-s)) ∧
    A0 r ≤ A0 (r+(c-s)) ∧ s+B0 (r+(c-s)) ≤ c+B0 r

theorem shift_of_old_facts {a b c : Nat} {A0 B0 U V : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : 2*b ≤ c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (margin : ∀ n, B0 n ≤ A0 n)
    (firstFloor : ∀ n, b ≤ n → b ≤ A0 n)
    (secondFloor : ∀ n, 2*b ≤ n → b ≤ B0 n)
    (forced : ∀ n, n < b → A0 n = U n ∧ B0 n = V n)
    (band : ∀ v, v < b → A0 (b+v) = b+V v ∧ B0 (b+v) = U v)
    (mono : ∀ r t, r ≤ t → U r ≤ U t)
    (ordered : ∀ r, V r ≤ U r)
    (shift : ∀ r e, V (r+e) ≤ U r+e) : ShiftBounds a b c A0 B0 := by
  have total (n : Nat) : A0 n+B0 n ≤ n := total_payoff (by
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega) old n
  intro r s _hr hs hrs
  have sb : s ≤ b := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega
  have rb : r < b := by omega
  have eb : b ≤ c-s := by omega
  have ub : b ≤ r+(c-s) := by omega
  have tr := total r
  have tu := total (r+(c-s))
  have mu := margin (r+(c-s))
  have fu := firstFloor (r+(c-s)) ub
  have high : A0 r ≤ A0 (r+(c-s)) ∧ s+B0 (r+(c-s)) ≤ c+B0 r := by omega
  refine ⟨?_, ?_, high⟩
  · by_cases big : 2*b ≤ r+(c-s)
    · have := secondFloor (r+(c-s)) big; omega
    · have eq : r+(c-s) = b+(r+(c-s-b)) := by omega
      have vals := band (r+(c-s-b)) (by omega)
      rw [← eq] at vals
      have fr := forced r rb
      have sh := shift r (c-s-b)
      omega
  · by_cases big : 2*b ≤ r+(c-s)
    · have := secondFloor (r+(c-s)) big; omega
    · have eq : r+(c-s) = b+(r+(c-s-b)) := by omega
      have vals := band (r+(c-s-b)) (by omega)
      rw [← eq] at vals
      have fr := forced r rb
      have mo := mono r (r+(c-s-b)) (by omega)
      have ord := ordered r
      omega

theorem phases {a b c : Nat} {A0 B0 A B : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (pareto : ∀ n s, Legal (fun s => s ∈ [a,b]) n s → B0 n ≤ A0 (n-s))
    (shifts : ShiftBounds a b c A0 B0)
    (game : AvA (fun s => s ∈ [a,b,c]) A B) :
    ∀ h k r (high : Bool), r < c →
      h = 2*(k*c)+(if high then c else 0)+r →
      A h = k*c+(if high then c+B0 r else A0 r) ∧
      B h = k*c+(if high then A0 r else B0 r) ∧
      ∀ s, Legal (fun s => s ∈ [a,b,c]) h s → B h ≤ A (h-s) := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have total (n : Nat) : A0 n+B0 n ≤ n := total_payoff (by
    intro s hs
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega) old n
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
          A (h-s) = k*c+A0 (r-s) ∧ B (h-s) = k*c+B0 (r-s) := by
        have sp : 0 < s := positive s (by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs ⊢
          rcases hs with hs | hs
          · exact Or.inl hs
          · exact Or.inr (Or.inl hs))
        have eq : h-s = 2*(k*c)+(r-s) := by omega
        rw [eq]
        exact ⟨(low k (r-s) (by omega) (by omega)).1,
          (low k (r-s) (by omega) (by omega)).2.1⟩
      cases k with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add] at heq ⊢ same
        by_cases available : ∃ s, Legal (fun s => s ∈ [a,b]) r s
        · apply NearMiddle.dominant_selected game
          · intro s hs
            have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              have := hs.2
              omega
            have legal : Legal (fun s => s ∈ [a,b]) r s := ⟨small, by have := hs.2; omega⟩
            have child := same s small legal.2
            rw [child.1, child.2]
            exact ⟨(old.preferred r s legal).1, pareto r s legal⟩
          · obtain ⟨s, hs, first, second⟩ := old.selected r available
            have child := same s hs.1 hs.2
            exact ⟨s, ⟨by
                have mem := hs.1
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem ⊢
                rcases mem with mem | mem
                · exact Or.inl mem
                · exact Or.inr (Or.inl mem), by have := hs.2; omega⟩,
              by rw [child.2]; omega, by rw [child.1]; omega⟩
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
            A (h-s) = j*c+c+B0 (r+(c-s)) ∧
            B (h-s) = j*c+A0 (r+(c-s)) := by
          have sc : s ≤ c := by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
            rcases hs with rfl | rfl | rfl <;> omega
          have sp := positive s hs
          have eq : h-s = 2*(j*c)+c+(r+(c-s)) := by omega
          have child := upper j (r+(c-s)) (by omega) (by omega)
          rw [eq]
          exact ⟨by have := child.1; omega, child.2.1⟩
        apply NearMiddle.dominant_selected game
        · intro s hs
          by_cases sc : s = c
          · subst s
            have child := cross c (by simp) hr
            simp only [Nat.sub_self, Nat.add_zero] at child
            rw [child.1, child.2, block]; omega
          · have small : s ∈ [a,b] := by
              have := hs.1
              simp only [List.mem_cons, List.mem_nil_iff, or_false] at this ⊢
              omega
            by_cases sr : s ≤ r
            · have child := same s small sr
              have first := (old.preferred r s ⟨small, sr⟩).1
              have second := pareto r s ⟨small, sr⟩
              rw [child.1, child.2]; omega
            · have child := cross s hs.1 (by omega)
              have bounds := shifts r s hr small (by omega)
              have sb : s ≤ c := by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at small
                rcases small with rfl | rfl <;> omega
              rw [child.1, child.2, block]; omega
        · have child := cross c (by simp) hr
          simp only [Nat.sub_self, Nat.add_zero] at child
          refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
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
            have tr := total r
            have tc := total (r-s)
            rw [eq, child.1, child.2.1]; omega
          · have eq : h-s = 2*(k*c)+(r+(c-s)) := by omega
            have child := low k (r+(c-s)) (by omega) (by omega)
            have bounds := shifts r s hr small (by omega)
            rw [eq, child.1, child.2.1]; omega
      · refine ⟨c, ⟨by simp, by omega⟩, ?_, ?_⟩
        · simp only [ceq, big.2.1]
          omega
        · simp only [ceq, big.1]

theorem agreement {a b c : Nat} {A0 B0 : Nat → Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (old : AvA (fun s => s ∈ [a,b]) A0 B0)
    (pareto : ∀ n s, Legal (fun s => s ∈ [a,b]) n s → B0 n ≤ A0 (n-s))
    (shifts : ShiftBounds a b c A0 B0) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have game := actual_avA [a,b,c] positive
  apply margin_eq_score positive game (actual_score [a,b,c] positive) _ h
  intro heap s hs
  have rem := Nat.mod_lt heap (show 0 < 2*c by omega)
  have dec := Nat.mod_add_div heap (2*c)
  have norm : 2*c*(heap/(2*c)) = 2*((heap/(2*c))*c) := by
    rw [Nat.mul_assoc, Nat.mul_comm c]
  rw [norm] at dec
  have second : secondAt [a,b,c] heap ≤ firstAt [a,b,c] (heap-s) := by
    by_cases lo : heap%(2*c) < c
    · exact (phases ha hab hbc old pareto shifts game heap (heap/(2*c))
        (heap%(2*c)) false lo (by simp; omega)).2.2 s hs
    · exact (phases ha hab hbc old pareto shifts game heap (heap/(2*c))
        (heap%(2*c)-c) true (by omega) (by simp; omega)).2.2 s hs
  have first := (game.preferred heap s hs).1
  unfold Margin
  omega

end ShortMove.LargeMove
