import WeightBound.A27.Rows
/-! Orbit values, chunk 36 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o288 : FE := { u := ⟨7, 7, 9, 1⟩, cl := [⟨7, 7, 9, 1⟩, ⟨7, 9, 7, 1⟩, ⟨9, 7, 7, 1⟩], A := (-608599336394771492330455433413971148800), i := 0, f := 0, σ := ⟨7, 7, 9, 1⟩ }
theorem ok_o288 : feChk cert o288 = true := by decide +kernel

noncomputable def o289 : FE := { u := ⟨7, 7, 9, 2⟩, cl := [⟨7, 7, 9, 2⟩, ⟨7, 9, 7, 2⟩, ⟨9, 7, 7, 2⟩], A := (-3169068235567300594237611763795230720000), i := 0, f := 0, σ := ⟨7, 7, 9, 2⟩ }
theorem ok_o289 : feChk cert o289 = true := by decide +kernel

noncomputable def o290 : FE := { u := ⟨7, 7, 9, 3⟩, cl := [⟨7, 7, 9, 3⟩, ⟨7, 9, 7, 3⟩, ⟨9, 7, 7, 3⟩], A := (-430609352543581057358937829087081660416000), i := 0, f := 0, σ := ⟨7, 7, 9, 3⟩ }
theorem ok_o290 : feChk cert o290 = true := by decide +kernel

noncomputable def o291 : FE := { u := ⟨7, 7, 10, 0⟩, cl := [⟨7, 7, 10, 0⟩, ⟨7, 10, 7, 0⟩, ⟨10, 7, 7, 0⟩], A := (-37258976203091613499172065560169021440000), i := 0, f := 0, σ := ⟨7, 7, 10, 0⟩ }
theorem ok_o291 : feChk cert o291 = true := by decide +kernel

noncomputable def o292 : FE := { u := ⟨7, 7, 10, 1⟩, cl := [⟨7, 7, 10, 1⟩, ⟨7, 10, 7, 1⟩, ⟨10, 7, 7, 1⟩], A := (-20707721860421911012540144406481390796800), i := 0, f := 0, σ := ⟨7, 7, 10, 1⟩ }
theorem ok_o292 : feChk cert o292 = true := by decide +kernel

noncomputable def o293 : FE := { u := ⟨7, 7, 10, 2⟩, cl := [⟨7, 7, 10, 2⟩, ⟨7, 10, 7, 2⟩, ⟨10, 7, 7, 2⟩], A := (-55596737047881034006079023802603903385600), i := 0, f := 0, σ := ⟨7, 7, 10, 2⟩ }
theorem ok_o293 : feChk cert o293 = true := by decide +kernel

noncomputable def o294 : FE := { u := ⟨7, 7, 11, 0⟩, cl := [⟨7, 7, 11, 0⟩, ⟨7, 11, 7, 0⟩, ⟨11, 7, 7, 0⟩], A := (-41408582321735823209698666729093201920000), i := 0, f := 0, σ := ⟨7, 7, 11, 0⟩ }
theorem ok_o294 : feChk cert o294 = true := by decide +kernel

noncomputable def o295 : FE := { u := ⟨7, 7, 11, 1⟩, cl := [⟨7, 7, 11, 1⟩, ⟨7, 11, 7, 1⟩, ⟨11, 7, 7, 1⟩], A := (-118443599491957670272971719281828744396800), i := 0, f := 0, σ := ⟨7, 7, 11, 1⟩ }
theorem ok_o295 : feChk cert o295 = true := by decide +kernel

noncomputable def E36 : List FE := [o288, o289, o290, o291, o292, o293, o294, o295]

theorem ok_E36 : E36.all (feChk cert) = true := by
  simp only [E36, List.all_cons, List.all_nil, ok_o288, ok_o289, ok_o290, ok_o291, ok_o292, ok_o293, ok_o294, ok_o295, Bool.and_true]

end TripleSum.A27
