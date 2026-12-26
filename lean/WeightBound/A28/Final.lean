import WeightBound.Bound
import WeightBound.A28.Main
/-! Public statement A(28,8,14) ≤ 22147 (A28). -/
namespace WeightBound

theorem ub_28_8_14 : UpperBound 28 8 14 22147 :=
  upper_of_no_code (n := 28) (δ := 4) (w := 14) (T := 22148) (fun _ hC hT => TripleSum.A28.no_code hC hT)

end WeightBound
