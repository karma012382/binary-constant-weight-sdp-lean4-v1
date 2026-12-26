import WeightBound.A27.Rows
/-! Orbit values, chunk 35 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o280 : FE := { u := ⟨7, 7, 7, 4⟩, cl := [⟨7, 7, 7, 4⟩], A := (-340270547581785782307176813926180454400000), i := 0, f := 0, σ := ⟨7, 7, 7, 4⟩ }
theorem ok_o280 : feChk cert o280 = true := by decide +kernel

noncomputable def o281 : FE := { u := ⟨7, 7, 7, 5⟩, cl := [⟨7, 7, 7, 5⟩], A := 2081738080727178322121527401467200143360000, i := 7, f := 8, σ := ⟨7, 7, 7, 5⟩ }
theorem ok_o281 : feChk cert o281 = true := by decide +kernel

noncomputable def o282 : FE := { u := ⟨7, 7, 8, 0⟩, cl := [⟨7, 7, 8, 0⟩, ⟨7, 8, 7, 0⟩, ⟨8, 7, 7, 0⟩], A := (-19765231501295621851178641361618337792000), i := 0, f := 0, σ := ⟨7, 7, 8, 0⟩ }
theorem ok_o282 : feChk cert o282 = true := by decide +kernel

noncomputable def o283 : FE := { u := ⟨7, 7, 8, 1⟩, cl := [⟨7, 7, 8, 1⟩, ⟨7, 8, 7, 1⟩, ⟨8, 7, 7, 1⟩], A := (-1410655227048694364811848235852276695040), i := 0, f := 0, σ := ⟨7, 7, 8, 1⟩ }
theorem ok_o283 : feChk cert o283 = true := by decide +kernel

noncomputable def o284 : FE := { u := ⟨7, 7, 8, 2⟩, cl := [⟨7, 7, 8, 2⟩, ⟨7, 8, 7, 2⟩, ⟨8, 7, 7, 2⟩], A := (-1381668437295135091755053168176241049600), i := 0, f := 0, σ := ⟨7, 7, 8, 2⟩ }
theorem ok_o284 : feChk cert o284 = true := by decide +kernel

noncomputable def o285 : FE := { u := ⟨7, 7, 8, 3⟩, cl := [⟨7, 7, 8, 3⟩, ⟨7, 8, 7, 3⟩, ⟨8, 7, 7, 3⟩], A := (-3174576353055269384503027906463662080000), i := 0, f := 0, σ := ⟨7, 7, 8, 3⟩ }
theorem ok_o285 : feChk cert o285 = true := by decide +kernel

noncomputable def o286 : FE := { u := ⟨7, 7, 8, 4⟩, cl := [⟨7, 7, 8, 4⟩, ⟨7, 8, 7, 4⟩, ⟨8, 7, 7, 4⟩], A := (-144845142026867594167887384550519061631467520000), i := 0, f := 0, σ := ⟨7, 7, 8, 4⟩ }
theorem ok_o286 : feChk cert o286 = true := by decide +kernel

noncomputable def o287 : FE := { u := ⟨7, 7, 9, 0⟩, cl := [⟨7, 7, 9, 0⟩, ⟨7, 9, 7, 0⟩, ⟨9, 7, 7, 0⟩], A := (-4930278021727266744888358033365663744000), i := 0, f := 0, σ := ⟨7, 7, 9, 0⟩ }
theorem ok_o287 : feChk cert o287 = true := by decide +kernel

noncomputable def E35 : List FE := [o280, o281, o282, o283, o284, o285, o286, o287]

theorem ok_E35 : E35.all (feChk cert) = true := by
  simp only [E35, List.all_cons, List.all_nil, ok_o280, ok_o281, ok_o282, ok_o283, ok_o284, ok_o285, ok_o286, ok_o287, Bool.and_true]

end TripleSum.A27
