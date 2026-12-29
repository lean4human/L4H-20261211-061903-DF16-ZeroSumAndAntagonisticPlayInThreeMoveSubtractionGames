import Target
import FirstBranch
import DF16Proof

-- The original hand proof is by AlyciaBHZ.
-- https://github.com/the-omega-institute/trureturing-research/issues/331
theorem wishpool_solution : wishpool_target_prop := by
  change ∀ a b c : Nat, 0 < a → a < b → b < c → (b ≤ 2*a ∨ c ≥ b+a) → ∀ h,
    ShortMove.scoreAt [a,b,c] h =
      ShortMove.Margin (ShortMove.firstAt [a,b,c]) (ShortMove.secondAt [a,b,c]) h
  intro a b c ha hab hbc hypothesis h
  by_cases near : b ≤ 2*a
  · exact df16_first_branch ha hab hbc near h
  · by_cases large : 2*b ≤ c
    · exact ShortMove.LargeMove.all_heaps ha hab hbc large h
    · have separated := hypothesis.resolve_left near
      have equation : b+(c-b) = c := by omega
      let claim (m : Nat) : Prop := ShortMove.scoreAt [a,b,m] h =
        ShortMove.Margin (ShortMove.firstAt [a,b,m]) (ShortMove.secondAt [a,b,m]) h
      have checked : claim (b+(c-b)) :=
        ShortMove.far_middle_agreement (d := c-b) ha (by omega) (by omega) (by omega) h
      exact Eq.mp (congrArg claim equation) checked
