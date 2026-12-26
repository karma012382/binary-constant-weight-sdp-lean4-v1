import WeightBound.A27.Rows
/-! Orbit values, chunk 18 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o144 : FE := { u := ⟨5, 6, 10, 2⟩, cl := [⟨5, 6, 10, 2⟩, ⟨5, 10, 6, 2⟩, ⟨6, 5, 10, 2⟩, ⟨6, 10, 5, 2⟩, ⟨10, 5, 6, 2⟩, ⟨10, 6, 5, 2⟩], A := (-3282194965888644768260113085145022464000), i := 0, f := 0, σ := ⟨5, 6, 10, 2⟩ }
theorem ok_o144 : feChk cert o144 = true := by decide +kernel

noncomputable def o145 : FE := { u := ⟨5, 6, 11, 1⟩, cl := [⟨5, 6, 11, 1⟩, ⟨5, 11, 6, 1⟩, ⟨6, 5, 11, 1⟩, ⟨6, 11, 5, 1⟩, ⟨11, 5, 6, 1⟩, ⟨11, 6, 5, 1⟩], A := 23141912030813779665848178152791080960000, i := 6, f := 756, σ := ⟨6, 5, 11, 1⟩ }
theorem ok_o145 : feChk cert o145 = true := by decide +kernel

noncomputable def o146 : FE := { u := ⟨5, 7, 7, 0⟩, cl := [⟨5, 7, 7, 0⟩, ⟨7, 5, 7, 0⟩, ⟨7, 7, 5, 0⟩], A := (-840169328934382910731847293188660264960000), i := 0, f := 0, σ := ⟨5, 7, 7, 0⟩ }
theorem ok_o146 : feChk cert o146 = true := by decide +kernel

noncomputable def o147 : FE := { u := ⟨5, 7, 7, 1⟩, cl := [⟨5, 7, 7, 1⟩, ⟨7, 5, 7, 1⟩, ⟨7, 7, 5, 1⟩], A := (-221513070929983828760648052891652718592000), i := 0, f := 0, σ := ⟨5, 7, 7, 1⟩ }
theorem ok_o147 : feChk cert o147 = true := by decide +kernel

noncomputable def o148 : FE := { u := ⟨5, 7, 7, 2⟩, cl := [⟨5, 7, 7, 2⟩, ⟨7, 5, 7, 2⟩, ⟨7, 7, 5, 2⟩], A := (-4858484186767249462480489275317865676800), i := 0, f := 0, σ := ⟨5, 7, 7, 2⟩ }
theorem ok_o148 : feChk cert o148 = true := by decide +kernel

noncomputable def o149 : FE := { u := ⟨5, 7, 7, 3⟩, cl := [⟨5, 7, 7, 3⟩, ⟨7, 5, 7, 3⟩, ⟨7, 7, 5, 3⟩], A := (-1860930051297035868018444332038304563200), i := 0, f := 0, σ := ⟨5, 7, 7, 3⟩ }
theorem ok_o149 : feChk cert o149 = true := by decide +kernel

noncomputable def o150 : FE := { u := ⟨5, 7, 7, 4⟩, cl := [⟨5, 7, 7, 4⟩, ⟨7, 5, 7, 4⟩, ⟨7, 7, 5, 4⟩], A := (-10085791807842968660125963847594095411200), i := 0, f := 0, σ := ⟨5, 7, 7, 4⟩ }
theorem ok_o150 : feChk cert o150 = true := by decide +kernel

noncomputable def o151 : FE := { u := ⟨5, 7, 7, 5⟩, cl := [⟨5, 7, 7, 5⟩, ⟨7, 5, 7, 5⟩, ⟨7, 7, 5, 5⟩], A := (-118836680696966530313984261265724878366965760000), i := 0, f := 0, σ := ⟨5, 7, 7, 5⟩ }
theorem ok_o151 : feChk cert o151 = true := by decide +kernel

noncomputable def E18 : List FE := [o144, o145, o146, o147, o148, o149, o150, o151]

theorem ok_E18 : E18.all (feChk cert) = true := by
  simp only [E18, List.all_cons, List.all_nil, ok_o144, ok_o145, ok_o146, ok_o147, ok_o148, ok_o149, ok_o150, ok_o151, Bool.and_true]

end TripleSum.A27
