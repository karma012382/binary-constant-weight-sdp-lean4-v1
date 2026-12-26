import WeightBound.Bound
import WeightBound.A22.Main
/-! Public statement A(22,6,9) ≤ 3668 (A22). -/
namespace WeightBound

theorem ub_22_6_9 : UpperBound 22 6 9 3668 :=
  upper_of_no_code (n := 22) (δ := 3) (w := 9) (T := 3669) (fun _ hC hT => TripleSum.A22.no_code hC hT)

end WeightBound
