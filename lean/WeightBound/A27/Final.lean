import WeightBound.Bound
import WeightBound.A27.Main
/-! Public statement A(27,8,12) ≤ 10348 (A27). -/
namespace WeightBound

theorem ub_27_8_12 : UpperBound 27 8 12 10348 :=
  upper_of_no_code (n := 27) (δ := 4) (w := 12) (T := 10349) (fun _ hC hT => TripleSum.A27.no_code hC hT)

end WeightBound
