import WeightBound.A27.Rows
/-! Orbit values, chunk 39 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o312 : FE := { u := ⟨7, 9, 9, 0⟩, cl := [⟨7, 9, 9, 0⟩, ⟨9, 7, 9, 0⟩, ⟨9, 9, 7, 0⟩], A := (-8113638285307066467343673156961514291200), i := 0, f := 0, σ := ⟨7, 9, 9, 0⟩ }
theorem ok_o312 : feChk cert o312 = true := by decide +kernel

noncomputable def o313 : FE := { u := ⟨7, 9, 9, 1⟩, cl := [⟨7, 9, 9, 1⟩, ⟨9, 7, 9, 1⟩, ⟨9, 9, 7, 1⟩], A := (-3804755279643689043659021870771994624000), i := 0, f := 0, σ := ⟨7, 9, 9, 1⟩ }
theorem ok_o313 : feChk cert o313 = true := by decide +kernel

noncomputable def o314 : FE := { u := ⟨7, 9, 9, 2⟩, cl := [⟨7, 9, 9, 2⟩, ⟨9, 7, 9, 2⟩, ⟨9, 9, 7, 2⟩], A := (-922063403007059789596734370537631907840000), i := 0, f := 0, σ := ⟨7, 9, 9, 2⟩ }
theorem ok_o314 : feChk cert o314 = true := by decide +kernel

noncomputable def o315 : FE := { u := ⟨7, 9, 10, 0⟩, cl := [⟨7, 9, 10, 0⟩, ⟨7, 10, 9, 0⟩, ⟨9, 7, 10, 0⟩, ⟨9, 10, 7, 0⟩, ⟨10, 7, 9, 0⟩, ⟨10, 9, 7, 0⟩], A := (-26515474923510412399122461710947975168000), i := 0, f := 0, σ := ⟨7, 9, 10, 0⟩ }
theorem ok_o315 : feChk cert o315 = true := by decide +kernel

noncomputable def o316 : FE := { u := ⟨7, 9, 10, 1⟩, cl := [⟨7, 9, 10, 1⟩, ⟨7, 10, 9, 1⟩, ⟨9, 7, 10, 1⟩, ⟨9, 10, 7, 1⟩, ⟨10, 7, 9, 1⟩, ⟨10, 9, 7, 1⟩], A := (-62251602737604794374447874682925350912000), i := 0, f := 0, σ := ⟨7, 9, 10, 1⟩ }
theorem ok_o316 : feChk cert o316 = true := by decide +kernel

noncomputable def o317 : FE := { u := ⟨7, 9, 11, 0⟩, cl := [⟨7, 9, 11, 0⟩, ⟨7, 11, 9, 0⟩, ⟨9, 7, 11, 0⟩, ⟨9, 11, 7, 0⟩, ⟨11, 7, 9, 0⟩, ⟨11, 9, 7, 0⟩], A := (-423005070567660691699531234367043010560000), i := 0, f := 0, σ := ⟨7, 9, 11, 0⟩ }
theorem ok_o317 : feChk cert o317 = true := by decide +kernel

noncomputable def o318 : FE := { u := ⟨7, 10, 10, 0⟩, cl := [⟨7, 10, 10, 0⟩, ⟨10, 7, 10, 0⟩, ⟨10, 10, 7, 0⟩], A := (-3177409709361296466933911475945776087040000), i := 0, f := 0, σ := ⟨7, 10, 10, 0⟩ }
theorem ok_o318 : feChk cert o318 = true := by decide +kernel

noncomputable def o319 : FE := { u := ⟨8, 8, 8, 0⟩, cl := [⟨8, 8, 8, 0⟩], A := (-4514270335404976230470852869879423303680), i := 0, f := 0, σ := ⟨8, 8, 8, 0⟩ }
theorem ok_o319 : feChk cert o319 = true := by decide +kernel

noncomputable def E39 : List FE := [o312, o313, o314, o315, o316, o317, o318, o319]

theorem ok_E39 : E39.all (feChk cert) = true := by
  simp only [E39, List.all_cons, List.all_nil, ok_o312, ok_o313, ok_o314, ok_o315, ok_o316, ok_o317, ok_o318, ok_o319, Bool.and_true]

end TripleSum.A27
