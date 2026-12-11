import Mathlib

def wishpool_target_prop : Prop :=
  ∀ s₃ s₂ s₁ : ℕ,
    0 < s₃ →
    s₃ < s₂ →
    s₂ < s₁ →
    (s₂ ≤ 2 * s₃ ∨ s₁ ≥ s₂ + s₃) →
    ∀ h : ℕ,
      let preferAntagonistic := fun (best candidate : ℕ × ℕ) =>
        if best.1 < candidate.1 ∨ (best.1 = candidate.1 ∧ candidate.2 < best.2) then
          candidate
        else
          best
      let terminal : ℤ × (ℕ × ℕ) := (0, (0, 0))
      let table :=
        (List.range (h + 1)).foldl
          (fun (values : Array (ℤ × (ℕ × ℕ))) n =>
            let legalMoves := [s₃, s₂, s₁].filter (fun s => decide (0 < s ∧ s ≤ n))
            let candidates := legalMoves.map (fun s =>
              let continuation := (values[n - s]?).getD terminal
              ((s : ℤ) - continuation.1, (s + continuation.2.2, continuation.2.1)))
            let outcome :=
              match candidates with
              | [] => terminal
              | first :: rest =>
                rest.foldl
                  (fun best candidate =>
                    (max best.1 candidate.1, preferAntagonistic best.2 candidate.2))
                  first
            values.push outcome)
          (List.toArray ([] : List (ℤ × (ℕ × ℕ))))
      let outcome := (table[h]?).getD terminal
      outcome.1 = (outcome.2.1 : ℤ) - (outcome.2.2 : ℤ)
