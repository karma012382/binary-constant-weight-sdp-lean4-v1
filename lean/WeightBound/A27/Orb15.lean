import WeightBound.A27.Rows
/-! Orbit values, chunk 15 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o120 : FE := { u := ⟨5, 5, 8, 3⟩, cl := [⟨5, 5, 8, 3⟩, ⟨5, 8, 5, 3⟩, ⟨8, 5, 5, 3⟩], A := (-27153610048127123893947764154949561221120), i := 0, f := 0, σ := ⟨5, 5, 8, 3⟩ }
theorem ok_o120 : feChk cert o120 = true := by decide +kernel

noncomputable def o121 : FE := { u := ⟨5, 5, 8, 4⟩, cl := [⟨5, 5, 8, 4⟩, ⟨5, 8, 5, 4⟩, ⟨8, 5, 5, 4⟩], A := (-76948835948689343062998031093928558592000), i := 0, f := 0, σ := ⟨5, 5, 8, 4⟩ }
theorem ok_o121 : feChk cert o121 = true := by decide +kernel

noncomputable def o122 : FE := { u := ⟨5, 5, 9, 2⟩, cl := [⟨5, 5, 9, 2⟩, ⟨5, 9, 5, 2⟩, ⟨9, 5, 5, 2⟩], A := (-164591667050124844952438299538887802880000), i := 0, f := 0, σ := ⟨5, 5, 9, 2⟩ }
theorem ok_o122 : feChk cert o122 = true := by decide +kernel

noncomputable def o123 : FE := { u := ⟨5, 5, 9, 3⟩, cl := [⟨5, 5, 9, 3⟩, ⟨5, 9, 5, 3⟩, ⟨9, 5, 5, 3⟩], A := (-77598808063188912546858962113165000704000), i := 0, f := 0, σ := ⟨5, 5, 9, 3⟩ }
theorem ok_o123 : feChk cert o123 = true := by decide +kernel

noncomputable def o124 : FE := { u := ⟨5, 5, 10, 2⟩, cl := [⟨5, 5, 10, 2⟩, ⟨5, 10, 5, 2⟩, ⟨10, 5, 5, 2⟩], A := (-423064696900033910948907829207860757345075200000), i := 0, f := 0, σ := ⟨5, 5, 10, 2⟩ }
theorem ok_o124 : feChk cert o124 = true := by decide +kernel

noncomputable def o125 : FE := { u := ⟨5, 6, 6, 1⟩, cl := [⟨5, 6, 6, 1⟩, ⟨6, 5, 6, 1⟩, ⟨6, 6, 5, 1⟩], A := (-507365958957061613506019137419008270810480640000), i := 0, f := 0, σ := ⟨5, 6, 6, 1⟩ }
theorem ok_o125 : feChk cert o125 = true := by decide +kernel

noncomputable def o126 : FE := { u := ⟨5, 6, 6, 2⟩, cl := [⟨5, 6, 6, 2⟩, ⟨6, 5, 6, 2⟩, ⟨6, 6, 5, 2⟩], A := (-11303392292769211166600794727518725734400), i := 0, f := 0, σ := ⟨5, 6, 6, 2⟩ }
theorem ok_o126 : feChk cert o126 = true := by decide +kernel

noncomputable def o127 : FE := { u := ⟨5, 6, 6, 3⟩, cl := [⟨5, 6, 6, 3⟩, ⟨6, 5, 6, 3⟩, ⟨6, 6, 5, 3⟩], A := (-494898449460960874325421501319678525440), i := 0, f := 0, σ := ⟨5, 6, 6, 3⟩ }
theorem ok_o127 : feChk cert o127 = true := by decide +kernel

noncomputable def E15 : List FE := [o120, o121, o122, o123, o124, o125, o126, o127]

theorem ok_E15 : E15.all (feChk cert) = true := by
  simp only [E15, List.all_cons, List.all_nil, ok_o120, ok_o121, ok_o122, ok_o123, ok_o124, ok_o125, ok_o126, ok_o127, Bool.and_true]

end TripleSum.A27
