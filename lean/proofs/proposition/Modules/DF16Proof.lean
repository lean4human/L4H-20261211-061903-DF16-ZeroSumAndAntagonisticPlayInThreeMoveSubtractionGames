import PhaseTransport
import CrossSchedule
import FarProfileFinish

namespace ShortMove

theorem far_middle_agreement {a b d : Nat} (ha : 0 < a) (far : 2*a < b)
    (stride : a ≤ d) (short : d < b) (h : Nat) :
    scoreAt [a,b,b+d] h = Margin (firstAt [a,b,b+d]) (secondAt [a,b,b+d]) h := by
  have positive (s : Nat) (hs : s ∈ [a,b]) : 0 < s := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> omega
  let A0 := firstAt [a,b]
  let B0 := secondAt [a,b]
  have old : AvA (fun s => s ∈ [a,b]) A0 B0 := actual_avA _ positive
  let data : FarProfile.Data :=
    { a := a
      b := b
      d := d
      A := A0
      B := B0
      index := MiddleRange.index b d
      residual := MiddleRange.residual b d
      positive := ha
      far := far
      stride := stride
      short := short
      game := old
      schedule := MiddleRange.actual_schedule (by omega) }
  have steps : PhaseTransport.ProfileSteps a b (b+d) A0 B0
      (FarProfile.P data) (FarProfile.Q data) := by
    constructor
    · intro r _
      exact FarProfile.zero data r
    · intro k r _
      exact (FarProfile.bounds data k r).1
    · intro k r s hr hs wrap
      simpa only [Nat.add_assoc] using FarProfile.odd_crossover data k r s hs wrap hr
    · intro k r s _ hs legal
      exact FarProfile.even_small data k r s hs legal
    · intro k r s _ hs wrap
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
      rcases hs with member | member

      · subst s
        have comparison := FarProfile.even_a data k r wrap
        change ((a : Int) + FarProfile.P data k (r+b+d-a)) - ((b : Int)+d) ≤
          FarProfile.P data (k+1) r ∧
          FarProfile.Q data (k+1) r ≤ FarProfile.Q data k (r+b+d-a) at comparison
        rw [Nat.add_assoc r b d] at comparison
        omega


      · subst s
        rw [show r+(b+d)-b = r+d by omega]

        exact FarProfile.even_b data k r wrap
    · intro k r _
      exact FarProfile.c_candidate data k r
    · intro k r _
      rw [show r+(b+d)-b = r+d by omega]
      exact FarProfile.attains data k r
  exact PhaseTransport.agreement ha (by omega) (by omega) old steps h

end ShortMove

