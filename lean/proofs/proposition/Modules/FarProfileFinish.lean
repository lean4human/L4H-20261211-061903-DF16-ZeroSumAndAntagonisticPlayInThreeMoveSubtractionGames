import FarProfile

namespace ShortMove.FarProfile

theorem even_a (data : Data) (k r : Nat) (wrap : r < data.a) :
    (data.a + (P data k (r+data.b+data.d-data.a) : Int))-(data.b+data.d) ≤
      P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.b+data.d-data.a) := by
  have positive := data.positive
  have far := data.far
  have stride := data.stride
  have short := data.short
  let v := r+data.d-data.a
  have vlt : v < data.d := by dsimp [v]; omega
  have old := TwoMoveBridge.next_bridge data.game positive (by omega) (v := v) (by omega)
  have low := TwoMoveBridge.below_bridge data.game positive (by omega) r (by omega)
  have vr : FarArithmetic.V data.a r = 0 := by
    simp [FarArithmetic.V, Nat.div_eq_of_lt wrap]
  have qzero : Q data (k+1) r = 0 := by
    have bound := (pareto data (k+1) r).2
    omega
  have boundV : FarArithmetic.V data.a v ≤ data.d-data.a := by
    by_cases small : data.d < 2*data.a
    · have quotient : v/data.a < 2 := (Nat.div_lt_iff_lt_mul positive).2 (by omega)
      simp [FarArithmetic.V, Nat.div_eq_of_lt quotient]
    · have identity := FarArithmetic.forced_identity data.a v
      have order : FarArithmetic.V data.a v ≤ FarArithmetic.U data.a v := by
        rw [← TwoMoveBridge.V_add_a positive]
        exact FarArithmetic.V_monotone (by omega)
      omega
  have eq : r+data.b+data.d-data.a = data.b+v := by dsimp [v]; omega
  rw [eq]
  have child := high data k (data.b+v) (by omega)
  omega

theorem attains (data : Data) (k r : Nat) :
    (P data (k+1) r = P data k r ∧ Q data (k+1) r = Q data k r) ∨
    (r < data.b ∧
      (P data (k+1) r : Int) = (data.b + (P data k (r+data.d) : Int))-(data.b+data.d) ∧
      Q data (k+1) r = Q data k (r+data.d)) := by
  by_cases below : r < data.b
  · by_cases new : data.index r = k+1
    · have previous : P data k r = FarArithmetic.U data.a r ∧ Q data k r = FarArithmetic.V data.a r := by
        rcases selected data k r below with old | crossing
        · exact old
        · have := crossing.1
          omega
      rcases selected data (k+1) r below with old | crossing
      · left
        omega
      · right
        refine ⟨below, ?_⟩
        have positive : 0 < data.d := by
          have := data.positive
          have := data.stride
          omega
        by_cases childBelow : r+data.d < data.b
        · obtain ⟨indices, residuals⟩ := MiddleRange.schedule_shift positive data.schedule childBelow
          have available : data.index (r+data.d) ≤ k := by omega
          have shifted := MiddleRange.crossedFirst_shift (V := FarArithmetic.V data.a)
            positive data.schedule childBelow
          have childFirst := P_low data (k := k) childBelow
          unfold MiddleRange.first at childFirst
          rw [ite_eq_left available] at childFirst
          have childLower := Int.le_max_right (FarArithmetic.U data.a (r+data.d) : Int)
            (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a)
              data.index data.residual (r+data.d))
          have childSecond : Q data k (r+data.d) ≤ FarArithmetic.U data.a (data.residual r) := by
            simp only [Q, childBelow, ↓reduceIte, MiddleRange.second, available, residuals]
            exact Nat.min_le_right _ _
          have limit := even_b_low data k r childBelow
          omega
        · have above : data.b ≤ r+data.d := by omega
          have boundary := MiddleRange.cross_boundary (d := data.d) below above
          obtain ⟨indices, residuals⟩ := MiddleRange.cross_unique positive (data.schedule r below) boundary
          have old := TwoMoveBridge.next_bridge data.game data.positive (by have := data.far; omega)
            (v := r+data.d-data.b) (by have := data.short; omega)
          rw [show data.b+(r+data.d-data.b) = r+data.d by omega] at old
          have child := high data k (r+data.d) above
          unfold MiddleRange.crossedFirst at crossing
          rw [indices, residuals, Nat.one_mul] at crossing
          omega
    · exact Or.inl (unchanged_unless_crossing data k r new)
  · left
    have parent := high data (k+1) r (by omega)
    have child := high data k r (by omega)
    omega

end ShortMove.FarProfile
