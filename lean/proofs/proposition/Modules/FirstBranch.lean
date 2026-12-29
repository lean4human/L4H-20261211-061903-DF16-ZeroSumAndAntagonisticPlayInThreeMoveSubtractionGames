import UpperAgreement

theorem df16_first_branch {a b c : Nat} (ha : 0 < a) (hab : a < b)
    (hbc : b < c) (hnear : b ≤ 2*a) (h : Nat) :
    ShortMove.scoreAt [a,b,c] h =
      ShortMove.Margin (ShortMove.firstAt [a,b,c]) (ShortMove.secondAt [a,b,c]) h := by
  by_cases large : 2*b ≤ c
  · exact ShortMove.LargeMove.all_heaps ha hab hbc large h
  · by_cases close : c ≤ a+b
    · exact ShortMove.three_move_sum_bound_agreement ha hab hbc hnear close h
    · exact ShortMove.NearMiddle.agreement ha hab hbc hnear (by omega) (by omega) h

