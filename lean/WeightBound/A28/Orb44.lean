import WeightBound.A28.Rows
/-! Orbit values, chunk 44 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o352 : FE := { u := ⟨7, 7, 7, 4⟩, cl := [⟨7, 7, 7, 4⟩], A := (-10543257090866397864732246630779488250187970669703117090054934185757645300717060096), i := 0, f := 0, σ := ⟨7, 7, 7, 4⟩ }
theorem ok_o352 : feChk2 cert2 o352 = true := by decide +kernel

noncomputable def o353 : FE := { u := ⟨7, 7, 7, 5⟩, cl := [⟨7, 7, 7, 5⟩], A := (-86630211986224658502468667272663718752103380285321439074631888752016325030707200000), i := 0, f := 0, σ := ⟨7, 7, 7, 5⟩ }
theorem ok_o353 : feChk2 cert2 o353 = true := by decide +kernel

noncomputable def o354 : FE := { u := ⟨7, 7, 7, 6⟩, cl := [⟨7, 7, 7, 6⟩], A := (-928425854674820410374778876635427655067001440770363078781798736395299158973376941260800000), i := 0, f := 0, σ := ⟨7, 7, 7, 6⟩ }
theorem ok_o354 : feChk2 cert2 o354 = true := by decide +kernel

noncomputable def o355 : FE := { u := ⟨7, 7, 7, 7⟩, cl := [⟨7, 7, 7, 7⟩], A := (-2022757967720290622468426388235609878618738832680129507456357972864743927201074564300800000), i := 0, f := 0, σ := ⟨7, 7, 7, 7⟩ }
theorem ok_o355 : feChk2 cert2 o355 = true := by decide +kernel

noncomputable def o356 : FE := { u := ⟨7, 7, 8, 0⟩, cl := [⟨7, 7, 8, 0⟩, ⟨7, 8, 7, 0⟩, ⟨8, 7, 7, 0⟩], A := (-38844439007511377446893112886654730903489802154450633816023035011053577351158824960000), i := 0, f := 0, σ := ⟨7, 7, 8, 0⟩ }
theorem ok_o356 : feChk2 cert2 o356 = true := by decide +kernel

noncomputable def o357 : FE := { u := ⟨7, 7, 8, 1⟩, cl := [⟨7, 7, 8, 1⟩, ⟨7, 8, 7, 1⟩, ⟨8, 7, 7, 1⟩], A := (-540491781409658993673463737103458176280103875552112008993717263740689709258506240000), i := 0, f := 0, σ := ⟨7, 7, 8, 1⟩ }
theorem ok_o357 : feChk2 cert2 o357 = true := by decide +kernel

noncomputable def o358 : FE := { u := ⟨7, 7, 8, 2⟩, cl := [⟨7, 7, 8, 2⟩, ⟨7, 8, 7, 2⟩, ⟨8, 7, 7, 2⟩], A := (-28000731481965529619718937685182608176555025404055016299929809836505691797114060800), i := 0, f := 0, σ := ⟨7, 7, 8, 2⟩ }
theorem ok_o358 : feChk2 cert2 o358 = true := by decide +kernel

noncomputable def o359 : FE := { u := ⟨7, 7, 8, 3⟩, cl := [⟨7, 7, 8, 3⟩, ⟨7, 8, 7, 3⟩, ⟨8, 7, 7, 3⟩], A := (-10250586114542957138337462653022968005725187937722405484757750472308288089009160192), i := 0, f := 0, σ := ⟨7, 7, 8, 3⟩ }
theorem ok_o359 : feChk2 cert2 o359 = true := by decide +kernel

noncomputable def E44 : List FE := [o352, o353, o354, o355, o356, o357, o358, o359]

theorem ok_E44 : E44.all (feChk2 cert2) = true := by
  simp only [E44, List.all_cons, List.all_nil, ok_o352, ok_o353, ok_o354, ok_o355, ok_o356, ok_o357, ok_o358, ok_o359, Bool.and_true]

end TripleSum.A28
