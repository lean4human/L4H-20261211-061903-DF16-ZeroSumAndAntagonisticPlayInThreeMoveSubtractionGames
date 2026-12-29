import LargeMovePhase
import TwoMoveBridge

namespace ShortMove.LargeMove

private theorem move_bounds {a b s : Nat} (ha : 0 < a) (hab : a < b)
    (hm : s ∈ [a,b]) : 0 < s ∧ s ≤ b := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl <;> omega

private theorem forced_order {a r : Nat} (ha : 0 < a) :
    FarArithmetic.V a r ≤ FarArithmetic.U a r := by
  rw [← TwoMoveBridge.V_add_a (r := r) ha]
  exact FarArithmetic.V_monotone (by omega)

private theorem forced_shift {a : Nat} (ha : 0 < a) (r e : Nat) :
    FarArithmetic.V a (r+e) ≤ FarArithmetic.U a r+e := by
  by_cases he : a ≤ e
  · have step := FarArithmetic.V_stride (r := r) ha he
    have order := forced_order (r := r) ha
    omega
  · have step := FarArithmetic.V_monotone (a := a) (r := r+e) (s := r+a) (by omega)
    rw [TwoMoveBridge.V_add_a ha] at step
    omega

theorem all_heaps {a b c : Nat} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (large : 2*b ≤ c) (h : Nat) :
    scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b]) : 0 < s := (move_bounds ha hab hs).1
  let A0 := firstAt [a,b]
  let B0 := secondAt [a,b]
  have old : AvA (fun s => s ∈ [a,b]) A0 B0 := actual_avA _ positive
  have minimal (n s : Nat) (hs : Legal (fun s => s ∈ [a,b]) n s) :
      B0 n ≤ A0 (n-s) := TwoMoveBridge.second_minimal old ha (by omega) s hs
  have old_margin (n : Nat) : B0 n ≤ A0 n := by
    have nonnegative := (TwoMoveBridge.margin_bounds old ha (by omega) n).1
    unfold Margin at nonnegative
    omega
  have firstFloor (n : Nat) (hn : b ≤ n) : b ≤ A0 n := by
    have bound := (old.preferred n b ⟨by simp, hn⟩).1
    omega
  have secondFloor (n : Nat) (hn : 2*b ≤ n) : b ≤ B0 n := by
    obtain ⟨s, hs, _, second⟩ := old.selected n ⟨b, by simp, by omega⟩
    have sb := (move_bounds ha hab hs.1).2
    rw [second]
    exact firstFloor (n-s) (by omega)
  have shifts : ShiftBounds a b c A0 B0 :=
    shift_of_old_facts ha hab large old old_margin firstFloor secondFloor
      (TwoMoveBridge.below_bridge old ha (by omega))
      (fun v hv => TwoMoveBridge.next_bridge old ha (by omega) hv)
      (fun _ _ hle => FarArithmetic.U_monotone hle)
      (fun _ => forced_order ha)
      (forced_shift ha)
  exact agreement ha hab hbc old minimal shifts h

end ShortMove.LargeMove
