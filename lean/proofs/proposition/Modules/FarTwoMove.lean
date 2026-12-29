import Conjecture16Generalized

namespace ShortMove.FarTwoMove

private theorem terminal {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (hab : a ≤ b) (hn : n < a) :
    A n = 0 ∧ B n = 0 := by
  apply game.terminal
  rintro ⟨s, hs, hle⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl <;> omega

theorem below_recursion {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (han : a ≤ n) (hnb : n < b) :
    A n = a + B (n-a) ∧ B n = A (n-a) := by
  obtain ⟨s, ⟨hs, hle⟩, first, second⟩ := game.selected n ⟨a, by simp [Legal, han]⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨first, second⟩
  · omega

theorem below_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a) (hab : a ≤ b) :
    ∀ n, n < b → B n ≤ A n ∧ A n ≤ B n+a ∧ A n+B n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hnb
    by_cases hn : n < a
    · have zero := terminal game hab hn
      omega
    · have step := below_recursion game (by omega : a ≤ n) hnb
      have prev := ih (n-a) (by omega) (by omega)
      omega

private theorem big_of_stride {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (hab : a ≤ b) (n : Nat)
    (stride : A n ≤ A (n+(b-a)) ∧ A (n+(b-a)) ≤ A n+(b-a) ∧
      B n ≤ B (n+(b-a)) ∧ B (n+(b-a)) ≤ B n+(b-a)) :
    A (n+b) = b+B n ∧ B (n+b) = A n := by
  have best := game.preferred (n+b) b (by simp [Legal])
  simp only [Nat.add_sub_cancel] at best
  obtain ⟨s, ⟨hs, hle⟩, first, second⟩ :=
    game.selected (n+b) ⟨b, by simp [Legal]⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with hsa | hsb
  · subst s
    have eq : n+b-a = n+(b-a) := by omega
    rw [eq] at first second
    have firstEq : A (n+b) = b+B n := by omega
    have tie := best.2 (by omega)
    exact ⟨firstEq, by omega⟩
  · subst s
    simpa only [Nat.add_sub_cancel] using And.intro first second

theorem stride_bounds {a b : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a) (hfar : 2*a ≤ b) :
    ∀ n, A n ≤ A (n+(b-a)) ∧ A (n+(b-a)) ≤ A n+(b-a) ∧
      B n ≤ B (n+(b-a)) ∧ B (n+(b-a)) ≤ B n+(b-a) := by
  have hab : a ≤ b := by omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < a
    · have zero := terminal game hab hn
      have upper := below_bounds game ha hab (n+(b-a)) (by omega)
      have lower := below_bounds game ha hab (n+(b-a)-a) (by omega)
      have secondBound : B (n+(b-a)-a) ≤ b-a-a := by
        by_cases small : n+(b-a)-a < a
        · have term := terminal game hab small
          omega
        · have step := below_recursion game (by omega : a ≤ n+(b-a)-a)
            (by omega : n+(b-a)-a < b)
          have previous := below_bounds game ha hab (n+(b-a)-a-a) (by omega)
          omega
      have step := below_recursion game (by omega : a ≤ n+(b-a))
        (by omega : n+(b-a) < b)
      omega
    · have hi := ih (n-a) (by omega)
      have shifted := big_of_stride game hab (n-a) hi
      have eq : n-a+b = n+(b-a) := by omega
      rw [eq] at shifted
      by_cases hnb : n < b
      · have step := below_recursion game (by omega : a ≤ n) hnb
        omega
      · have hj := ih (n-b) (by omega)
        have current := big_of_stride game hab (n-b) hj
        rw [Nat.sub_add_cancel (by omega : b ≤ n)] at current
        rw [show n-b+(b-a) = n-a by omega] at hj
        omega

theorem large_recursion {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a)
    (hfar : 2*a ≤ b) (hbn : b ≤ n) :
    A n = b+B (n-b) ∧ B n = A (n-b) := by
  have result := big_of_stride game (by omega : a ≤ b) (n-b)
    (stride_bounds game ha hfar (n-b))
  simpa only [Nat.sub_add_cancel hbn] using result

theorem b_attains_both_extrema {a b n : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b]) A B) (ha : 0 < a)
    (hfar : 2*a ≤ b) (hbn : b ≤ n) :
    Legal (fun s => s ∈ [a,b]) n b ∧
    A n = b+B (n-b) ∧ B n = A (n-b) ∧
    ∀ s, Legal (fun s => s ∈ [a,b]) n s →
      s+B (n-s) ≤ b+B (n-b) ∧ A (n-b) ≤ A (n-s) := by
  have step := large_recursion game ha hfar hbn
  refine ⟨by simp [Legal, hbn], step.1, step.2, ?_⟩
  intro s hs
  have stride := stride_bounds game ha hfar (n-b)
  rw [show n-b+(b-a) = n-a by omega] at stride
  have member := hs.1
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl <;> omega

end ShortMove.FarTwoMove

