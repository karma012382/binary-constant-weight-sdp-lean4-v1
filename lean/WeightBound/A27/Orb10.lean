import WeightBound.A27.Rows
/-! Orbit values, chunk 10 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o80 : FE := { u := ⟨4, 8, 10, 1⟩, cl := [⟨4, 8, 10, 1⟩, ⟨4, 10, 8, 1⟩, ⟨8, 4, 10, 1⟩, ⟨8, 10, 4, 1⟩, ⟨10, 4, 8, 1⟩, ⟨10, 8, 4, 1⟩], A := (-7117117565670418601337539924031071846400), i := 0, f := 0, σ := ⟨4, 8, 10, 1⟩ }
theorem ok_o80 : feChk cert o80 = true := by decide +kernel

noncomputable def o81 : FE := { u := ⟨4, 8, 10, 2⟩, cl := [⟨4, 8, 10, 2⟩, ⟨4, 10, 8, 2⟩, ⟨8, 4, 10, 2⟩, ⟨8, 10, 4, 2⟩, ⟨10, 4, 8, 2⟩, ⟨10, 8, 4, 2⟩], A := 4664940560689615451260590888357514444800, i := 8, f := 5880, σ := ⟨8, 4, 10, 2⟩ }
theorem ok_o81 : feChk cert o81 = true := by decide +kernel

noncomputable def o82 : FE := { u := ⟨4, 8, 11, 0⟩, cl := [⟨4, 8, 11, 0⟩, ⟨4, 11, 8, 0⟩, ⟨8, 4, 11, 0⟩, ⟨8, 11, 4, 0⟩, ⟨11, 4, 8, 0⟩, ⟨11, 8, 4, 0⟩], A := 248603323951240394121556511234446275379200, i := 8, f := 280, σ := ⟨8, 4, 11, 0⟩ }
theorem ok_o82 : feChk cert o82 = true := by decide +kernel

noncomputable def o83 : FE := { u := ⟨4, 8, 11, 1⟩, cl := [⟨4, 8, 11, 1⟩, ⟨4, 11, 8, 1⟩, ⟨8, 4, 11, 1⟩, ⟨8, 11, 4, 1⟩, ⟨11, 4, 8, 1⟩, ⟨11, 8, 4, 1⟩], A := 11201861332994236920202843590124319539200, i := 8, f := 1120, σ := ⟨8, 4, 11, 1⟩ }
theorem ok_o83 : feChk cert o83 = true := by decide +kernel

noncomputable def o84 : FE := { u := ⟨4, 8, 12, 0⟩, cl := [⟨4, 8, 12, 0⟩, ⟨4, 12, 8, 0⟩, ⟨8, 4, 12, 0⟩, ⟨8, 12, 4, 0⟩, ⟨12, 4, 8, 0⟩, ⟨12, 8, 4, 0⟩], A := (-2008722450951342485957302506584051559904051200), i := 0, f := 0, σ := ⟨4, 8, 12, 0⟩ }
theorem ok_o84 : feChk cert o84 = true := by decide +kernel

noncomputable def o85 : FE := { u := ⟨4, 9, 9, 0⟩, cl := [⟨4, 9, 9, 0⟩, ⟨9, 4, 9, 0⟩, ⟨9, 9, 4, 0⟩], A := (-96632235038525298122183232911466037248000), i := 0, f := 0, σ := ⟨4, 9, 9, 0⟩ }
theorem ok_o85 : feChk cert o85 = true := by decide +kernel

noncomputable def o86 : FE := { u := ⟨4, 9, 9, 1⟩, cl := [⟨4, 9, 9, 1⟩, ⟨9, 4, 9, 1⟩, ⟨9, 9, 4, 1⟩], A := (-2003977369210172458425304607980152422400), i := 0, f := 0, σ := ⟨4, 9, 9, 1⟩ }
theorem ok_o86 : feChk cert o86 = true := by decide +kernel

noncomputable def o87 : FE := { u := ⟨4, 9, 9, 2⟩, cl := [⟨4, 9, 9, 2⟩, ⟨9, 4, 9, 2⟩, ⟨9, 9, 4, 2⟩], A := 6375848121338175451836114061869711360000, i := 9, f := 45360, σ := ⟨9, 4, 9, 2⟩ }
theorem ok_o87 : feChk cert o87 = true := by decide +kernel

noncomputable def E10 : List FE := [o80, o81, o82, o83, o84, o85, o86, o87]

theorem ok_E10 : E10.all (feChk cert) = true := by
  simp only [E10, List.all_cons, List.all_nil, ok_o80, ok_o81, ok_o82, ok_o83, ok_o84, ok_o85, ok_o86, ok_o87, Bool.and_true]

end TripleSum.A27
