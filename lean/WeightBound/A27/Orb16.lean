import WeightBound.A27.Rows
/-! Orbit values, chunk 16 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o128 : FE := { u := ⟨5, 6, 6, 4⟩, cl := [⟨5, 6, 6, 4⟩, ⟨6, 5, 6, 4⟩, ⟨6, 6, 5, 4⟩], A := (-318485057456053080569854397129278095360), i := 0, f := 0, σ := ⟨5, 6, 6, 4⟩ }
theorem ok_o128 : feChk cert o128 = true := by decide +kernel

noncomputable def o129 : FE := { u := ⟨5, 6, 6, 5⟩, cl := [⟨5, 6, 6, 5⟩, ⟨6, 5, 6, 5⟩, ⟨6, 6, 5, 5⟩], A := (-1401489123189603323986972971966136320000), i := 0, f := 0, σ := ⟨5, 6, 6, 5⟩ }
theorem ok_o129 : feChk cert o129 = true := by decide +kernel

noncomputable def o130 : FE := { u := ⟨5, 6, 6, 6⟩, cl := [⟨5, 6, 6, 6⟩, ⟨6, 5, 6, 6⟩, ⟨6, 6, 5, 6⟩], A := (-2426883332127546577821274288890493009920000), i := 0, f := 0, σ := ⟨5, 6, 6, 6⟩ }
theorem ok_o130 : feChk cert o130 = true := by decide +kernel

noncomputable def o131 : FE := { u := ⟨5, 6, 7, 1⟩, cl := [⟨5, 6, 7, 1⟩, ⟨5, 7, 6, 1⟩, ⟨6, 5, 7, 1⟩, ⟨6, 7, 5, 1⟩, ⟨7, 5, 6, 1⟩, ⟨7, 6, 5, 1⟩], A := (-34675569174867759313111822063808544768000), i := 0, f := 0, σ := ⟨5, 6, 7, 1⟩ }
theorem ok_o131 : feChk cert o131 = true := by decide +kernel

noncomputable def o132 : FE := { u := ⟨5, 6, 7, 2⟩, cl := [⟨5, 6, 7, 2⟩, ⟨5, 7, 6, 2⟩, ⟨6, 5, 7, 2⟩, ⟨6, 7, 5, 2⟩, ⟨7, 5, 6, 2⟩, ⟨7, 6, 5, 2⟩], A := (-259234784431345308484534590710061465600), i := 0, f := 0, σ := ⟨5, 6, 7, 2⟩ }
theorem ok_o132 : feChk cert o132 = true := by decide +kernel

noncomputable def o133 : FE := { u := ⟨5, 6, 7, 3⟩, cl := [⟨5, 6, 7, 3⟩, ⟨5, 7, 6, 3⟩, ⟨6, 5, 7, 3⟩, ⟨6, 7, 5, 3⟩, ⟨7, 5, 6, 3⟩, ⟨7, 6, 5, 3⟩], A := (-119823575708957805290077724438691840000), i := 0, f := 0, σ := ⟨5, 6, 7, 3⟩ }
theorem ok_o133 : feChk cert o133 = true := by decide +kernel

noncomputable def o134 : FE := { u := ⟨5, 6, 7, 4⟩, cl := [⟨5, 6, 7, 4⟩, ⟨5, 7, 6, 4⟩, ⟨6, 5, 7, 4⟩, ⟨6, 7, 5, 4⟩, ⟨7, 5, 6, 4⟩, ⟨7, 6, 5, 4⟩], A := (-163738597935969185822019831674909491200), i := 0, f := 0, σ := ⟨5, 6, 7, 4⟩ }
theorem ok_o134 : feChk cert o134 = true := by decide +kernel

noncomputable def o135 : FE := { u := ⟨5, 6, 7, 5⟩, cl := [⟨5, 6, 7, 5⟩, ⟨5, 7, 6, 5⟩, ⟨6, 5, 7, 5⟩, ⟨6, 7, 5, 5⟩, ⟨7, 5, 6, 5⟩, ⟨7, 6, 5, 5⟩], A := (-5809963424339781400356975773327818752000), i := 0, f := 0, σ := ⟨5, 6, 7, 5⟩ }
theorem ok_o135 : feChk cert o135 = true := by decide +kernel

noncomputable def E16 : List FE := [o128, o129, o130, o131, o132, o133, o134, o135]

theorem ok_E16 : E16.all (feChk cert) = true := by
  simp only [E16, List.all_cons, List.all_nil, ok_o128, ok_o129, ok_o130, ok_o131, ok_o132, ok_o133, ok_o134, ok_o135, Bool.and_true]

end TripleSum.A27
