import Target

namespace ShortMove

def Legal (S : Nat → Prop) (h s : Nat) : Prop :=
  S s ∧ s ≤ h

structure AvA (S : Nat → Prop) (A B : Nat → Nat) : Prop where
  terminal : ∀ h, (¬ ∃ s, Legal S h s) → A h = 0 ∧ B h = 0
  selected : ∀ h, (∃ s, Legal S h s) →
    ∃ s, Legal S h s ∧ A h = s + B (h-s) ∧ B h = A (h-s)
  preferred : ∀ h s, Legal S h s →
    s + B (h-s) ≤ A h ∧ (s + B (h-s) = A h → B h ≤ A (h-s))

structure Score (S : Nat → Prop) (z : Nat → Int) : Prop where
  terminal : ∀ h, (¬ ∃ s, Legal S h s) → z h = 0
  selected : ∀ h, (∃ s, Legal S h s) →
    ∃ s, Legal S h s ∧ z h = (s : Int) - z (h-s)
  upper : ∀ h s, Legal S h s → (s : Int) - z (h-s) ≤ z h

def Margin (A B : Nat → Nat) (h : Nat) : Int := (A h : Int) - B h

theorem total_payoff {S A B} (positive : ∀ s, S s → 0 < s)
    (game : AvA S A B) (h : Nat) : A h + B h ≤ h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases available : ∃ s, Legal S h s
    · obtain ⟨s, ⟨hs, le⟩, hA, hB⟩ := game.selected h available
      have pos := positive s hs
      have smaller : h - s < h := by omega
      have bound := ih (h-s) smaller
      omega
    · obtain ⟨hA, hB⟩ := game.terminal h available
      omega

theorem margin_eq_score {S A B z} (positive : ∀ s, S s → 0 < s)
    (game : AvA S A B) (score : Score S z)
    (margin_best : ∀ h s, Legal S h s →
      (s : Int) - Margin A B (h-s) ≤ Margin A B h)
    (h : Nat) : z h = Margin A B h := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases available : ∃ s, Legal S h s
    · obtain ⟨u, hu, hzu⟩ := score.selected h available
      obtain ⟨v, hv, hAv, hBv⟩ := game.selected h available
      have pu := positive u hu.1
      have ule := hu.2
      have pv := positive v hv.1
      have vle := hv.2
      have u_lt : h-u < h := by omega
      have v_lt : h-v < h := by omega
      have from_score := margin_best h u hu
      rw [← ih (h-u) u_lt, ← hzu] at from_score
      have from_game := score.upper h v hv
      rw [ih (h-v) v_lt] at from_game
      apply Int.le_antisymm from_score
      unfold Margin at *
      omega
    · obtain ⟨hA, hB⟩ := game.terminal h available
      simp [Margin, hA, hB, score.terminal h available]

end ShortMove


namespace ShortMove

def Band (S : Nat → Prop) (M : Nat) (A B : Nat → Nat) (h : Nat) : Prop :=
  ∀ t, M ∣ t → 2*t ≤ h → h < 2*t+2*M →
    (h < 2*t+M → B h = t ∧ t ≤ A h ∧
      ∀ s, S s → 2*t+s ≤ h → t+s ≤ A h) ∧
    (2*t+M ≤ h → A h = t+M ∧ t ≤ B h ∧
      ∀ s, S s → 2*t+M+s ≤ h → t+s ≤ B h)

theorem phase (h M : Nat) (positive : 0 < M) :
    ∃ t, M ∣ t ∧ 2*t ≤ h ∧ h < 2*t+2*M := by
  refine ⟨M * (h / (2*M)), ⟨h / (2*M), rfl⟩, ?_, ?_⟩
  all_goals
    have hdiv := Nat.mod_add_div h (2*M)
    rw [Nat.mul_assoc] at hdiv
    have hmod := Nat.mod_lt h (by omega : 0 < 2*M)
    omega

theorem strict_improvement_same_second {S M A B x y s}
    (positive : 0 < M) (step_pos : 0 < s) (step_le : s ≤ M) (member : S s)
    (offset : y = x + (M-s)) (xBand : Band S M A B x) (yBand : Band S M A B y)
    (total_y : A y + B y ≤ y) (improved : M+B x < s+B y) :
    A y = A x := by
  obtain ⟨t, ht, hxlo, hxhi⟩ := phase x M positive
  obtain ⟨xLow, xHigh⟩ := xBand t ht hxlo hxhi
  by_cases lx : x < 2*t+M
  · obtain ⟨bxt, _⟩ := xLow lx
    have hylo : 2*t ≤ y := by omega
    have hyhi : y < 2*t+2*M := by omega
    obtain ⟨yLow, yHigh⟩ := yBand t ht hylo hyhi
    by_cases ly : y < 2*t+M
    · obtain ⟨byt, _⟩ := yLow ly
      omega
    · obtain ⟨ay, _⟩ := yHigh (by omega)
      omega
  · obtain ⟨ax, _, bxLower⟩ := xHigh (by omega)
    by_cases stay : y < 2*t+2*M
    · obtain ⟨ay, _⟩ := (yBand t ht (by omega) stay).2 (by omega)
      omega
    · have ht' : M ∣ t+M := Nat.dvd_add ht (Nat.dvd_refl M)
      have by' := (yBand (t+M) ht' (by omega) (by omega)).1 (by omega)
      have bx' := bxLower s member (by omega)
      omega

theorem anchored_step {S M A B h}
    (game : AvA S A B) (at_least : M ≤ h) (largest : S M)
    (lower_second : ∀ s, S s → A (h-M) ≤ A (h-s))
    (strict_case : ∀ s, S s → M+B (h-M) < s+B (h-s) →
      A (h-s) = A (h-M)) :
    B h = A (h-M) ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) := by
  obtain ⟨chosen, hc, payoff1, payoff2⟩ :=
    game.selected h ⟨M, largest, at_least⟩
  have Mpreferred := game.preferred h M ⟨largest, at_least⟩
  have anchor : B h = A (h-M) := by
    by_cases strict : M+B (h-M) < A h
    · have same := strict_case chosen hc.1 (by omega)
      omega
    · have eq : M+B (h-M) = A h := by omega
      have less := Mpreferred.2 eq
      have greater := lower_second chosen hc.1
      omega
  refine ⟨anchor, ?_⟩
  intro s hs
  have first := (game.preferred h s hs).1
  have second := lower_second s hs.1
  unfold Margin
  omega

end ShortMove


namespace ShortMove

def MonotoneShifts (S : Nat → Prop) (M : Nat) (A B : Nat → Nat) (h : Nat) : Prop :=
  ∀ s, S s → M-s ≤ h → A (h-(M-s)) ≤ A h ∧ B (h-(M-s)) ≤ B h

theorem base_zero_invariants {S M A B} (game : AvA S A B) (largest : S M)
    (bounds : ∀ s, S s → 0 < s ∧ s ≤ M)
    (short_second : ∀ n, n < M → B n = 0) (h : Nat) :
    Band S M A B h ∧ MonotoneShifts S M A B h ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) ∧
      (M ≤ h → B h = A (h-M)) := by
  have Mpos := (bounds M largest).1
  have total := total_payoff (fun s hs => (bounds s hs).1) game
  have short_mono (x y : Nat) (order : x ≤ y) (below : y < M) : A x ≤ A y := by
    have xbelow : x < M := by omega
    by_cases someLegal : ∃ s, Legal S x s
    · obtain ⟨s, hs, payoff1, _⟩ := game.selected x someLegal
      have hsy : Legal S y s := ⟨hs.1, Nat.le_trans hs.2 order⟩
      have pref := (game.preferred y s hsy).1
      rw [short_second (x-s) (by omega), Nat.add_zero] at payoff1
      omega
    · have zero := (game.terminal x someLegal).1
      omega
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases small : h < M
    · have bh := short_second h small
      refine ⟨?_, ?_, ?_, by omega⟩
      · intro t ht hlo hhi
        have zero : t = 0 := by
          by_cases same : t = 0
          · exact same
          · have lie := Nat.le_of_dvd (Nat.pos_of_ne_zero same) ht
            omega
        subst t
        constructor
        · intro _
          refine ⟨bh, Nat.zero_le _, ?_⟩
          intro s hs le
          have pref := (game.preferred h s ⟨hs, by omega⟩).1
          rw [short_second (h-s) (by omega), Nat.add_zero] at pref
          omega
        · omega
      · intro s hs le
        exact ⟨short_mono (h-(M-s)) h (by omega) small,
          by rw [short_second _ (by omega), bh]⟩
      · intro s hs
        have pref := (game.preferred h s hs).1
        have zero := short_second (h-s) (by omega)
        simp only [Margin, zero, bh]
        rw [zero, Nat.add_zero] at pref
        omega
    · have large : M ≤ h := by omega
      have lower_second (s : Nat) (hs : S s) : A (h-M) ≤ A (h-s) := by
        obtain ⟨pos, le⟩ := bounds s hs
        have smaller := (ih (h-s) (by omega)).2.1 s hs (by omega)
        rw [show h-s-(M-s) = h-M by omega] at smaller
        exact smaller.1
      have strict_case (s : Nat) (hs : S s) (improved : M+B (h-M) < s+B (h-s)) :
          A (h-s) = A (h-M) := by
        obtain ⟨pos, le⟩ := bounds s hs
        exact strict_improvement_same_second Mpos pos le hs (by omega)
          (ih (h-M) (by omega)).1 (ih (h-s) (by omega)).1 (total (h-s)) improved
      obtain ⟨anchor, margin_best⟩ := anchored_step game large largest lower_second strict_case
      have new_band : Band S M A B h := by
        intro t ht hlo hhi
        constructor
        · intro low
          have t_ge : M ≤ t := by
            by_cases zero : t = 0
            · omega
            · exact Nat.le_of_dvd (Nat.pos_of_ne_zero zero) ht
          have ht' : M ∣ t-M := Nat.dvd_sub ht (Nat.dvd_refl M)
          have previous :=
            ((ih (h-M) (by omega)).1 (t-M) ht' (by omega) (by omega)).2 (by omega)
          have bh : B h = t := by omega
          have big := (game.preferred h M ⟨largest, large⟩).1
          refine ⟨bh, by omega, ?_⟩
          intro s hs le
          have pos := (bounds s hs).1
          have b_child :=
            ((ih (h-s) (by omega)).1 t ht (by omega) (by omega)).1 (by omega)
          have pref := (game.preferred h s ⟨hs, by omega⟩).1
          omega
        · intro high
          have from_low :=
            ((ih (h-M) (by omega)).1 t ht (by omega) (by omega)).1 (by omega)
          have lower := (game.preferred h M ⟨largest, large⟩).1
          obtain ⟨chosen, hc, pay, _⟩ := game.selected h ⟨M, largest, large⟩
          obtain ⟨pos, le⟩ := bounds chosen hc.1
          obtain ⟨child_low, child_high⟩ :=
            (ih (h-chosen) (by omega)).1 t ht (by omega) (by omega)
          have av : A h = t+M := by
            by_cases low : h-chosen < 2*t+M
            · obtain ⟨bchild, _, _⟩ := child_low low
              omega
            · obtain ⟨achild, _, _⟩ := child_high (by omega)
              have tchild := total (h-chosen)
              have hc_le := hc.2
              omega
          refine ⟨av, by omega, ?_⟩
          intro s hs le'
          have excellent := from_low.2.2 s hs (by omega)
          omega
      refine ⟨new_band, ?_, margin_best, fun _ => anchor⟩
      intro s hs le
      by_cases zero : M-s = 0
      · simp [zero]
      have xlt : h-(M-s) < h := by omega
      by_cases cross : h-(M-s) < M
      · have hupper : h < 2*M := by
          have pos := (bounds s hs).1
          omega
        have a_high := (new_band 0 (Nat.dvd_zero M) (by omega) (by omega)).2 (by omega)
        have earlier := total (h-(M-s))
        have bhx := short_second _ cross
        omega
      have x_large : M ≤ h-(M-s) := by omega
      have anchor_x := (ih (h-(M-s)) xlt).2.2.2 x_large
      obtain ⟨chosen, hc, pay, _⟩ := game.selected (h-(M-s)) ⟨M, largest, x_large⟩
      have pos := (bounds chosen hc.1).1
      have child_co := (ih (h-chosen) (by omega)).2.1 s hs (by have := hc.2; omega)
      have child_eq : h-chosen-(M-s) = h-(M-s)-chosen := by omega
      rw [child_eq] at child_co
      have pref := (game.preferred h chosen ⟨hc.1, by have := hc.2; omega⟩).1
      have child_co_M := (ih (h-M) (by omega)).2.1 s hs (by omega)
      have child_eq_M : h-M-(M-s) = h-(M-s)-M := by omega
      rw [child_eq_M] at child_co_M
      omega

theorem base_zero_agreement {S M A B z} (game : AvA S A B) (score : Score S z)
    (largest : S M) (bounds : ∀ s, S s → 0 < s ∧ s ≤ M)
    (base : ∀ n, n < M → B n = 0) :
    ∀ h, z h = Margin A B h :=
  margin_eq_score (fun s hs => (bounds s hs).1) game score
    (fun h => (base_zero_invariants game largest bounds base h).2.2.1)

theorem short_move_invariants {S M A B} (game : AvA S A B) (largest : S M)
    (bounds : ∀ s, S s → 0 < s ∧ s ≤ M ∧ M ≤ 2*s) (h : Nat) :
    Band S M A B h ∧ MonotoneShifts S M A B h ∧
      (∀ s, Legal S h s → (s : Int) - Margin A B (h-s) ≤ Margin A B h) ∧
      (M ≤ h → B h = A (h-M)) := by
  apply base_zero_invariants game largest (fun s hs => ⟨(bounds s hs).1, (bounds s hs).2.1⟩)
  intro n below
  by_cases available : ∃ s, Legal S n s
  · obtain ⟨s, hs, _, payoff⟩ := game.selected n available
    rw [payoff]
    apply (game.terminal (n-s) ?_).1
    rintro ⟨u, hu⟩
    have first := (bounds s hs.1).2.2
    have second := (bounds u hu.1).2.2
    have sle := hs.2
    have ule := hu.2
    omega
  · exact (game.terminal n available).2

theorem short_move_agreement {S M A B z} (game : AvA S A B) (score : Score S z)
    (largest : S M) (bounds : ∀ s, S s → 0 < s ∧ s ≤ M ∧ M ≤ 2*s) :
    ∀ h, z h = Margin A B h :=
  margin_eq_score (fun s hs => (bounds s hs).1) game score
    (fun h => (short_move_invariants game largest bounds h).2.2.1)

end ShortMove


namespace ShortMove

abbrev Row := Int × (Nat × Nat)

def pick (best candidate : Nat × Nat) :=
  if best.1 < candidate.1 ∨
      (best.1 = candidate.1 ∧ candidate.2 < best.2) then
    candidate
  else
    best

def merge (b c : Row) : Row :=
  (max b.1 c.1, pick b.2 c.2)

def Preferred (x y : Nat × Nat) : Prop :=
  y.1 ≤ x.1 ∧ (y.1 = x.1 → x.2 ≤ y.2)

private theorem preferred_refl (x : Nat × Nat) : Preferred x x :=
  ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

private theorem preferred_trans {x y z : Nat × Nat}
    (hxy : Preferred x y) (hyz : Preferred y z) : Preferred x z := by
  obtain ⟨hxy₁, hxy₂⟩ := hxy
  obtain ⟨hyz₁, hyz₂⟩ := hyz
  constructor
  · exact Nat.le_trans hyz₁ hxy₁
  · intro hz
    have hyx : y.1 = x.1 := by omega
    have hzy : z.1 = y.1 := by omega
    exact Nat.le_trans (hxy₂ hyx) (hyz₂ hzy)

private theorem merge_first (b c : Row) :
    (merge b c).1 = b.1 ∨ (merge b c).1 = c.1 := by
  change max b.1 c.1 = b.1 ∨ max b.1 c.1 = c.1
  rw [Int.max_def]
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem merge_second (b c : Row) :
    (merge b c).2 = b.2 ∨ (merge b c).2 = c.2 := by
  change pick b.2 c.2 = b.2 ∨ pick b.2 c.2 = c.2
  unfold pick
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem pick_preferred (b c : Nat × Nat) :
    Preferred (pick b c) b ∧ Preferred (pick b c) c := by
  unfold pick
  split
  · rename_i h
    refine ⟨?_, preferred_refl c⟩
    rcases h with h | ⟨heq, hlt⟩
    · exact ⟨by omega, fun heq => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
  · rename_i h
    refine ⟨preferred_refl b, ?_⟩
    constructor
    · omega
    · intro heq
      omega

theorem fold_spec (first : Row) (tail : List Row) :
    let w := tail.foldl merge first
    (∃ p ∈ first :: tail, w.1 = p.1) ∧
    (∃ p ∈ first :: tail, w.2 = p.2) ∧
    (∀ p ∈ first :: tail, p.1 ≤ w.1 ∧ Preferred w.2 p.2) := by
  induction tail generalizing first with
  | nil =>
    refine ⟨⟨first, List.mem_cons.mpr (Or.inl rfl), rfl⟩,
      ⟨first, List.mem_cons.mpr (Or.inl rfl), rfl⟩, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst p
      exact ⟨Int.le_refl _, preferred_refl _⟩
    · cases h
  | cons c tail ih =>
    simp only [List.foldl_cons]
    obtain ⟨⟨p, hp, ep⟩, ⟨q, hq, eq⟩, bound⟩ := ih (merge first c)
    have memFirst : first ∈ first :: c :: tail :=
      List.mem_cons.mpr (Or.inl rfl)
    have memNext : c ∈ first :: c :: tail :=
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    have memTail (r : Row) (hr : r ∈ tail) : r ∈ first :: c :: tail :=
      List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr)))
    refine ⟨?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hp with h | h
      · subst p
        rcases merge_first first c with hb | hc
        · exact ⟨first, memFirst, ep.trans hb⟩
        · exact ⟨c, memNext, ep.trans hc⟩
      · exact ⟨p, memTail p h, ep⟩
    · rcases List.mem_cons.mp hq with h | h
      · subst q
        rcases merge_second first c with hb | hc
        · exact ⟨first, memFirst, eq.trans hb⟩
        · exact ⟨c, memNext, eq.trans hc⟩
      · exact ⟨q, memTail q h, eq⟩
    · have hm := bound (merge first c) (List.mem_cons.mpr (Or.inl rfl))
      have hpick := pick_preferred first.2 c.2
      intro r hr
      rcases List.mem_cons.mp hr with h | h
      · subst r
        exact ⟨Int.le_trans (Int.le_max_left first.1 c.1) hm.1,
          preferred_trans hm.2 hpick.1⟩
      · rcases List.mem_cons.mp h with h | h
        · subst r
          exact ⟨Int.le_trans (Int.le_max_right first.1 c.1) hm.1,
            preferred_trans hm.2 hpick.2⟩
        · exact bound r (List.mem_cons.mpr (Or.inr h))

end ShortMove


namespace ShortMove

variable {α : Type u}

def table (step : Array α → Nat → α) (n : Nat) : Array α :=
  (List.range n).foldl
    (fun values i => values.push (step values i))
    (List.toArray ([] : List α))

def value (step : Array α → Nat → α) (terminal : α) (n : Nat) : α :=
  ((table step (n + 1))[n]?).getD terminal

theorem table_succ (step : Array α → Nat → α) (n : Nat) :
    table step (n + 1) = (table step n).push (step (table step n) n) := by
  simp only [table, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem table_size (step : Array α → Nat → α) (n : Nat) :
    (table step n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [table_succ, Array.size_push, ih]

theorem table_prefix (step : Array α → Nat → α) (terminal : α)
    (n k : Nat) (hk : k < n) :
    ((table step n)[k]?).getD terminal = value step terminal k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hkn : k < n
    · have hne : k ≠ n := by omega
      have hne' : n ≠ k := by omega
      have hnlt : ¬ n < k := by omega
      rw [table_succ]
      simpa [Array.getElem?_push, table_size, hkn, hne, hne', hnlt]
        using ih hkn
    · have he : k = n := by omega
      subst k
      rfl

theorem value_step (step : Array α → Nat → α) (terminal : α) (n : Nat) :
    value step terminal n = step (table step n) n := by
  unfold value
  rw [table_succ]
  rw [Array.getElem?_push, table_size, ite_eq_left (show n = n from rfl), Option.getD_some]

end ShortMove


namespace ShortMove

def terminalRow : Row := (0, (0, 0))

def legalMoves (moves : List Nat) (h : Nat) : List Nat :=
  moves.filter (fun s => decide (0 < s ∧ s ≤ h))

def candidate (cont : Row) (s : Nat) : Row :=
  ((s : Int) - cont.1, (s + cont.2.2, cont.2.1))

def finish : List Row → Row
  | [] => terminalRow
  | first :: rest => rest.foldl merge first

def tableStep (moves : List Nat) (values : Array Row) (h : Nat) : Row :=
  finish ((legalMoves moves h).map
    (fun s => candidate ((values[h-s]?).getD terminalRow) s))

def heapRow (moves : List Nat) (h : Nat) : Row := value (tableStep moves) terminalRow h

def scoreAt (moves : List Nat) (h : Nat) : Int := (heapRow moves h).1
def firstAt (moves : List Nat) (h : Nat) : Nat := (heapRow moves h).2.1
def secondAt (moves : List Nat) (h : Nat) : Nat := (heapRow moves h).2.2

private theorem mem_legal {moves h s} (positive : ∀ r ∈ moves, 0 < r) :
    s ∈ legalMoves moves h ↔ Legal (fun r => r ∈ moves) h s := by
  unfold legalMoves Legal
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, positive s h.1, h.2⟩⟩

private theorem heapRow_step (moves : List Nat) (h : Nat) :
    heapRow moves h =
      finish ((legalMoves moves h).map (fun s => candidate (heapRow moves (h-s)) s)) := by
  unfold heapRow
  rw [value_step]
  unfold tableStep
  apply congrArg finish
  apply List.map_congr_left
  intro s hs
  have range := (List.mem_filter.mp hs).2
  have positive : 0 < s := (of_decide_eq_true range).1
  have legal : s ≤ h := (of_decide_eq_true range).2
  change candidate (((table (tableStep moves) h)[h-s]?).getD terminalRow) s =
    candidate (value (tableStep moves) terminalRow (h-s)) s
  rw [table_prefix (tableStep moves) terminalRow h (h-s) (by omega)]

private theorem finish_spec {l : List Row} (nonempty : l ≠ []) :
    (∃ p ∈ l, (finish l).1 = p.1) ∧
    (∃ p ∈ l, (finish l).2 = p.2) ∧
    (∀ p ∈ l, p.1 ≤ (finish l).1 ∧ Preferred (finish l).2 p.2) := by
  cases l with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => exact fold_spec first rest

private theorem heapRow_terminal (moves : List Nat)
    (h : Nat) (none : ¬ ∃ s, Legal (fun r => r ∈ moves) h s) :
    heapRow moves h = terminalRow := by
  rw [heapRow_step]
  have empty : legalMoves moves h = [] := by
    unfold legalMoves
    apply List.filter_eq_nil_iff.mpr
    intro s member truth
    exact none ⟨s, member, (of_decide_eq_true truth).2⟩
  rw [empty]
  rfl

private theorem heapRow_choices (moves : List Nat) (positive : ∀ r ∈ moves, 0 < r)
    (h : Nat) (someLegal : ∃ s, Legal (fun r => r ∈ moves) h s) :
    (∃ s, Legal (fun r => r ∈ moves) h s ∧
      scoreAt moves h = (s : Int) - scoreAt moves (h-s)) ∧
    (∃ s, Legal (fun r => r ∈ moves) h s ∧
      firstAt moves h = s + secondAt moves (h-s) ∧
      secondAt moves h = firstAt moves (h-s)) ∧
    (∀ s, Legal (fun r => r ∈ moves) h s →
      (s : Int) - scoreAt moves (h-s) ≤ scoreAt moves h ∧
      Preferred (heapRow moves h).2 (s + secondAt moves (h-s), firstAt moves (h-s))) := by
  let l := (legalMoves moves h).map (fun s => candidate (heapRow moves (h-s)) s)
  have nonempty : l ≠ [] := by
    obtain ⟨s, hs⟩ := someLegal
    have mem : candidate (heapRow moves (h-s)) s ∈ l :=
      List.mem_map.mpr ⟨s, (mem_legal positive).2 hs, rfl⟩
    intro eq
    simp only [eq, List.not_mem_nil] at mem
  have picked : heapRow moves h = finish l := heapRow_step moves h
  obtain ⟨⟨z, hz, zEq⟩, ⟨p, hp, pEq⟩, best⟩ := finish_spec nonempty
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
    refine ⟨s, (mem_legal positive).1 hs, ?_⟩
    change (heapRow moves h).1 = (candidate (heapRow moves (h-s)) s).1
    rw [picked]
    exact zEq
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    have ans := congrArg Prod.fst pEq
    have ans2 := congrArg Prod.snd pEq
    refine ⟨s, (mem_legal positive).1 hs, ?_, ?_⟩
    · change (heapRow moves h).2.1 = (candidate (heapRow moves (h-s)) s).2.1
      rw [picked]
      exact ans
    · change (heapRow moves h).2.2 = (candidate (heapRow moves (h-s)) s).2.2
      rw [picked]
      exact ans2
  · intro s hs
    have mem : candidate (heapRow moves (h-s)) s ∈ l :=
      List.mem_map.mpr ⟨s, (mem_legal positive).2 hs, rfl⟩
    have q := best _ mem
    change (candidate (heapRow moves (h-s)) s).1 ≤ (heapRow moves h).1 ∧
      Preferred (heapRow moves h).2 (candidate (heapRow moves (h-s)) s).2
    rw [picked]
    exact q

theorem actual_avA (moves : List Nat) (positive : ∀ r ∈ moves, 0 < r) :
    AvA (fun r => r ∈ moves) (firstAt moves) (secondAt moves) := by
  constructor
  · intro h none
    have ht := heapRow_terminal moves h none
    exact ⟨congrArg (fun p : Row => p.2.1) ht, congrArg (fun p : Row => p.2.2) ht⟩
  · intro h someLegal
    exact (heapRow_choices moves positive h someLegal).2.1
  · intro h s hs
    exact (heapRow_choices moves positive h ⟨s, hs⟩).2.2 s hs |>.2

theorem actual_score (moves : List Nat) (positive : ∀ r ∈ moves, 0 < r) :
    Score (fun r => r ∈ moves) (scoreAt moves) := by
  constructor
  · intro h none
    exact congrArg Prod.fst (heapRow_terminal moves h none)
  · intro h someLegal
    exact (heapRow_choices moves positive h someLegal).1
  · intro h s hs
    exact (heapRow_choices moves positive h ⟨s, hs⟩).2.2 s hs |>.1
end ShortMove
namespace ShortMove

theorem three_move_zero_base {a b c : Nat} {A B : Nat → Nat}
    (game : AvA (fun s => s ∈ [a,b,c]) A B)
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : c ≤ a+b) :
    ∀ n, n < c → B n = 0 := by
  have terminal_below (n : Nat) (below : n < a) : A n = 0 ∧ B n = 0 := by
    apply game.terminal
    rintro ⟨s, hs, le⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have below_b (n : Nat) (below : n < b) : B n = 0 := by
    by_cases available : ∃ s, Legal (fun s => s ∈ [a,b,c]) n s
    · obtain ⟨s, ⟨hs, le⟩, _, payoff⟩ := game.selected n available
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      have same : s = a := by rcases hs with rfl | rfl | rfl <;> omega
      subst s
      rw [payoff, (terminal_below (n-a) (by omega)).1]
    · exact (game.terminal n available).2
  intro n below
  by_cases small : n < b
  · exact below_b n small
  have legal_b : Legal (fun s => s ∈ [a,b,c]) n b := ⟨by simp, by omega⟩
  obtain ⟨s, ⟨hs, le⟩, first, second⟩ := game.selected n ⟨b, legal_b⟩
  have preferred := (game.preferred n b legal_b).1
  have child_b := terminal_below (n-b) (by omega)
  rw [child_b.2, Nat.add_zero] at preferred
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · have child_a := below_b (n-s) (by omega)
    rw [child_a, Nat.add_zero] at first
    omega
  · rw [second, child_b.1]
  · omega

theorem three_move_sum_bound_agreement {a b c : Nat}
    (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hba : b ≤ 2*a) (hca : c ≤ a+b) :
    ∀ h, scoreAt [a,b,c] h = Margin (firstAt [a,b,c]) (secondAt [a,b,c]) h := by
  have bounds (s : Nat) (hs : s ∈ [a,b,c]) : 0 < s ∧ s ≤ c := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> omega
  have positive (s : Nat) (hs : s ∈ [a,b,c]) := (bounds s hs).1
  exact base_zero_agreement (actual_avA _ positive) (actual_score _ positive)
    (by simp) bounds (three_move_zero_base (actual_avA _ positive) ha hab hbc hba hca)

end ShortMove
