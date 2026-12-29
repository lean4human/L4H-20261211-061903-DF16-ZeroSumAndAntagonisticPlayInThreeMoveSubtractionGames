import FarArithmetic
import TwoMoveBridge
import MiddleRange

namespace ShortMove.FarProfile

structure Data where
  a : Nat
  b : Nat
  d : Nat
  A : Nat → Nat
  B : Nat → Nat
  index : Nat → Nat
  residual : Nat → Nat
  positive : 0 < a
  far : 2*a < b
  stride : a ≤ d
  short : d < b
  game : AvA (fun s => s ∈ [a,b]) A B
  schedule : ∀ r, r < b → MiddleRange.Cross b d r (index r) (residual r)

def P (data : Data) (k r : Nat) : Nat :=
  if r < data.b then
    (MiddleRange.first data.b data.d (FarArithmetic.U data.a)
      (FarArithmetic.V data.a) data.index data.residual k r).toNat
  else data.A r

def Q (data : Data) (k r : Nat) : Nat :=
  if r < data.b then
    MiddleRange.second (FarArithmetic.U data.a) (FarArithmetic.V data.a)
      data.index data.residual k r
  else data.B r

variable (data : Data)

theorem P_low {k r : Nat} (below : r < data.b) :
    (P data k r : Int) = MiddleRange.first data.b data.d
      (FarArithmetic.U data.a) (FarArithmetic.V data.a) data.index data.residual k r := by
  simp only [P, below, ↓reduceIte]
  exact Int.toNat_of_nonneg (MiddleRange.first_nonnegative _ _ _ _ _ _ _ _)

theorem zero (r : Nat) : P data 0 r = data.A r ∧ Q data 0 r = data.B r := by
  by_cases below : r < data.b
  · have crossing := data.schedule r below
    have old := TwoMoveBridge.below_bridge data.game data.positive (by have := data.far; omega) r below
    have unavailable : ¬ data.index r ≤ 0 := by have := crossing.1; omega
    simp [P, Q, below, MiddleRange.first, MiddleRange.second, unavailable, old]
  · simp [P, Q, below]

theorem pareto (k r : Nat) : data.A r ≤ P data k r ∧ Q data k r ≤ data.B r := by
  by_cases below : r < data.b
  · have old := TwoMoveBridge.below_bridge data.game data.positive (by have := data.far; omega) r below
    have first := P_low data (k := k) below
    simp only [Q, below, ↓reduceIte]
    unfold MiddleRange.first at first
    unfold MiddleRange.second
    split <;> rename_i available
    · simp only [available, ↓reduceIte] at first
      have lower := Int.le_max_left (FarArithmetic.U data.a r : Int)
        (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r)
      have upper := Nat.min_le_left (FarArithmetic.V data.a r) (FarArithmetic.U data.a (data.residual r))
      omega
    · simp only [available, ↓reduceIte] at first
      omega
  · simp [P, Q, below]

theorem bounds (k r : Nat) : P data k r ≤ r ∧ 0 ≤ Q data k r := by
  by_cases below : r < data.b
  · have crossing := data.schedule r below
    have identity := FarArithmetic.forced_identity data.a r
    have residualIdentity := FarArithmetic.forced_identity data.a (data.residual r)
    have equation := crossing.2.2.1
    have first := P_low data (k := k) below
    unfold MiddleRange.first MiddleRange.crossedFirst at first
    split at first
    · rw [Int.max_def] at first
      split at first <;> omega
    · omega
  · have total := total_payoff (fun s member => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl <;> have := data.positive <;> have := data.far <;> omega) data.game r
    simp only [P, below, ↓reduceIte]
    omega

theorem monotone {k next r : Nat} (ordered : k ≤ next) :
    P data k r ≤ P data next r ∧ Q data next r ≤ Q data k r := by
  by_cases below : r < data.b
  · have first := P_low data (k := k) below
    have nextFirst := P_low data (k := next) below
    simp only [Q, below, ↓reduceIte]
    unfold MiddleRange.first at first nextFirst
    unfold MiddleRange.second
    by_cases available : data.index r ≤ k
    · have later : data.index r ≤ next := by omega
      simp only [available, later, ↓reduceIte] at *
      omega
    · simp only [available, ↓reduceIte] at *
      by_cases later : data.index r ≤ next
      · simp only [later, ↓reduceIte] at *
        have lower := Int.le_max_left (FarArithmetic.U data.a r : Int)
          (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r)
        have upper := Nat.min_le_left (FarArithmetic.V data.a r) (FarArithmetic.U data.a (data.residual r))
        omega
      · simp only [later, ↓reduceIte] at *
        omega
  · simp [P, Q, below]

theorem even_small (k r s : Nat) (member : s ∈ [data.a,data.b]) (legal : s ≤ r) :
    s + Q data (k+1) (r-s) ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ P data (k+1) (r-s) := by
  have parent := pareto data (k+1) r
  have child := pareto data (k+1) (r-s)
  have preferred := (data.game.preferred r s ⟨member, legal⟩).1
  have minimal := TwoMoveBridge.second_minimal data.game data.positive
    (by have := data.far; omega) s ⟨member, legal⟩
  omega

theorem c_candidate (k r : Nat) :
    P data k r ≤ P data (k+1) r ∧ Q data (k+1) r ≤ Q data k r :=
  monotone data (by omega)

theorem selected (k r : Nat) (below : r < data.b) :
    (P data k r = FarArithmetic.U data.a r ∧ Q data k r = FarArithmetic.V data.a r) ∨
    (data.index r ≤ k ∧
      (P data k r : Int) = MiddleRange.crossedFirst data.b data.d
        (FarArithmetic.V data.a) data.index data.residual r ∧
      Q data k r = FarArithmetic.U data.a (data.residual r)) := by
  have crossing := data.schedule r below
  have comparable := FarArithmetic.candidates_comparable data.positive crossing.2.2.1
  have choice := MiddleRange.selected_attains (block := k)
    (show ((FarArithmetic.U data.a r : Int) ≤ MiddleRange.crossedFirst data.b data.d
        (FarArithmetic.V data.a) data.index data.residual r ∧
        FarArithmetic.U data.a (data.residual r) ≤ FarArithmetic.V data.a r) ∨
      (MiddleRange.crossedFirst data.b data.d (FarArithmetic.V data.a) data.index data.residual r ≤
        (FarArithmetic.U data.a r : Int) ∧
        FarArithmetic.V data.a r ≤ FarArithmetic.U data.a (data.residual r)) from comparable)
  have first := P_low data (k := k) below
  simp only [Q, below, ↓reduceIte]
  rcases choice with old | crossed
  · left; constructor <;> omega
  · right; exact ⟨crossed.1, by omega, crossed.2.2⟩

theorem odd_b_low (k r : Nat) (below : r+data.d < data.b) :
    P data k r ≤ P data k (r+data.d) ∧
    Q data k (r+data.d) ≤ Q data k r + data.d := by
  have first := P_low data (k := k) (r := r) (by omega)
  have nextFirst := P_low data (k := k) below
  have shift := MiddleRange.high_b_shift (by have := data.positive; have := data.stride; omega)
    data.schedule (block := k) below (FarArithmetic.U_monotone (a := data.a) (by omega))
    (FarArithmetic.V_stride data.positive data.stride)
  simp only [Q, show r < data.b by omega, below, ↓reduceIte]
  omega

theorem unchanged_unless_crossing (k r : Nat) (notNew : data.index r ≠ k+1) :
    P data (k+1) r = P data k r ∧ Q data (k+1) r = Q data k r := by
  have same : (data.index r ≤ k+1) = (data.index r ≤ k) := propext (by omega)
  simp only [P, Q, MiddleRange.first, MiddleRange.second, same]
  exact ⟨trivial, trivial⟩

theorem high (k r : Nat) (above : data.b ≤ r) :
    P data k r = data.A r ∧ Q data k r = data.B r := by
  simp [P, Q, show ¬ r < data.b by omega]

theorem odd_crossover (k r s : Nat) (member : s ∈ [data.a,data.b])
    (wrap : r < s) (_range : r < data.b+data.d) :
    P data k r ≤ P data k (r+data.b+data.d-s) ∧
    s + Q data k (r+data.b+data.d-s) ≤ data.b+data.d+Q data k r := by
  have pos := data.positive
  have far := data.far
  have stride := data.stride
  have short := data.short
  have bound := bounds data k r
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
  have highCase : ∀ u, data.b ≤ u → u < data.b+data.d →
      P data k r ≤ P data k u ∧ Q data k u ≤ u-data.b := by
    intro u above upper
    have old := TwoMoveBridge.next_bridge data.game pos (by omega) (v := u-data.b) (by omega)
    have identity := FarArithmetic.forced_identity data.a (u-data.b)
    have eq : data.b+(u-data.b) = u := by omega
    rw [eq] at old
    have prof := high data k u above
    have rb : r < data.b := by rcases member with member | member <;> omega
    omega
  rcases member with rfl | rfl
  · have comparison := highCase (r+data.b+data.d-data.a) (by omega) (by omega)
    omega
  · by_cases above : data.b ≤ r+data.d
    · have comparison := highCase (r+data.d) above (by omega)
      have eq : r+data.b+data.d-data.b = r+data.d := by omega
      rw [eq]
      omega
    · have comparison := odd_b_low data k r (by omega)
      have eq : r+data.b+data.d-data.b = r+data.d := by omega
      rw [eq]
      omega

theorem even_b_low (k r : Nat) (below : r+data.d < data.b) :
    (P data k (r+data.d) : Int)-data.d ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  have positive : 0 < data.d := by have := data.positive; have := data.stride; omega
  obtain ⟨indices, residuals⟩ := MiddleRange.schedule_shift positive data.schedule below
  have shifted := MiddleRange.crossedFirst_shift (V := FarArithmetic.V data.a) positive data.schedule below
  have parent := P_low data (k := k+1) (r := r) (by omega)
  have child := P_low data (k := k) below
  have firstStride := FarArithmetic.U_stride (r := r) data.positive data.stride
  have secondMono := FarArithmetic.V_monotone (a := data.a) (show r ≤ r+data.d by omega)
  have available : (data.index r ≤ k+1) = (data.index (r+data.d) ≤ k) := propext (by omega)
  simp only [Q, show r < data.b by omega, below, ↓reduceIte]
  unfold MiddleRange.first at parent child
  unfold MiddleRange.second
  simp only [available] at parent ⊢
  rw [residuals]
  by_cases active : data.index (r+data.d) ≤ k
  · simp only [active, ↓reduceIte] at parent child ⊢
    rw [Int.max_def] at parent child
    rw [Nat.min_def, Nat.min_def]
    repeat (any_goals split)
    all_goals split at parent <;> split at child <;> omega
  · simp only [active, ↓reduceIte] at parent child ⊢
    omega

theorem even_b_high (k r : Nat) (below : r < data.b) (above : data.b ≤ r+data.d) :
    (P data k (r+data.d) : Int)-data.d ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  have positive : 0 < data.d := by have := data.positive; have := data.stride; omega
  have boundary := MiddleRange.cross_boundary (d := data.d) below above
  obtain ⟨indices, residuals⟩ := MiddleRange.cross_unique positive (data.schedule r below) boundary
  have old := TwoMoveBridge.next_bridge data.game data.positive (by have := data.far; omega)
    (v := r+data.d-data.b) (by have := data.short; omega)
  rw [show data.b+(r+data.d-data.b) = r+data.d by omega] at old
  have child := high data k (r+data.d) above
  have parent := P_low data (k := k+1) below
  rw [child.1, child.2]
  simp only [Q, below, ↓reduceIte]
  unfold MiddleRange.first MiddleRange.crossedFirst at parent
  unfold MiddleRange.second
  simp only [indices, residuals, show 1 ≤ k+1 by omega, ↓reduceIte, Nat.one_mul] at parent ⊢
  have lower := Int.le_max_right (FarArithmetic.U data.a r : Int)
    ((data.b : Int)+FarArithmetic.V data.a (r+data.d-data.b)-data.d)
  have upper := Nat.min_le_right (FarArithmetic.V data.a r)
    (FarArithmetic.U data.a (r+data.d-data.b))
  omega

theorem even_b (k r : Nat) (below : r < data.b) :
    (data.b + (P data k (r+data.d) : Int))-(data.b+data.d) ≤ P data (k+1) r ∧
    Q data (k+1) r ≤ Q data k (r+data.d) := by
  by_cases above : data.b ≤ r+data.d
  · have result := even_b_high data k r below above; omega
  · have result := even_b_low data k r (by omega); omega


end ShortMove.FarProfile
