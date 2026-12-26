import WeightBound.A27.Rows
/-! Orbit values, chunk 6 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o48 : FE := { u := ⟨4, 6, 7, 5⟩, cl := [⟨4, 6, 7, 5⟩, ⟨4, 7, 6, 5⟩, ⟨6, 4, 7, 5⟩, ⟨6, 7, 4, 5⟩, ⟨7, 4, 6, 5⟩, ⟨7, 6, 4, 5⟩], A := (-483862605841647228120376219111784448000), i := 0, f := 0, σ := ⟨4, 6, 7, 5⟩ }
theorem ok_o48 : feChk cert o48 = true := by decide +kernel

noncomputable def o49 : FE := { u := ⟨4, 6, 8, 2⟩, cl := [⟨4, 6, 8, 2⟩, ⟨4, 8, 6, 2⟩, ⟨6, 4, 8, 2⟩, ⟨6, 8, 4, 2⟩, ⟨8, 4, 6, 2⟩, ⟨8, 6, 4, 2⟩], A := (-526932744826210546195759298360691916800), i := 0, f := 0, σ := ⟨4, 6, 8, 2⟩ }
theorem ok_o49 : feChk cert o49 = true := by decide +kernel

noncomputable def o50 : FE := { u := ⟨4, 6, 8, 3⟩, cl := [⟨4, 6, 8, 3⟩, ⟨4, 8, 6, 3⟩, ⟨6, 4, 8, 3⟩, ⟨6, 8, 4, 3⟩, ⟨8, 4, 6, 3⟩, ⟨8, 6, 4, 3⟩], A := (-39552597060634318235981566244290560000), i := 0, f := 0, σ := ⟨4, 6, 8, 3⟩ }
theorem ok_o50 : feChk cert o50 = true := by decide +kernel

noncomputable def o51 : FE := { u := ⟨4, 6, 8, 4⟩, cl := [⟨4, 6, 8, 4⟩, ⟨4, 8, 6, 4⟩, ⟨6, 4, 8, 4⟩, ⟨6, 8, 4, 4⟩, ⟨8, 4, 6, 4⟩, ⟨8, 6, 4, 4⟩], A := 1367870942878783136404140585235827916800, i := 6, f := 28350, σ := ⟨6, 4, 8, 4⟩ }
theorem ok_o51 : feChk cert o51 = true := by decide +kernel

noncomputable def o52 : FE := { u := ⟨4, 6, 9, 2⟩, cl := [⟨4, 6, 9, 2⟩, ⟨4, 9, 6, 2⟩, ⟨6, 4, 9, 2⟩, ⟨6, 9, 4, 2⟩, ⟨9, 4, 6, 2⟩, ⟨9, 6, 4, 2⟩], A := (-1952264198858223779371589387082006528000), i := 0, f := 0, σ := ⟨4, 6, 9, 2⟩ }
theorem ok_o52 : feChk cert o52 = true := by decide +kernel

noncomputable def o53 : FE := { u := ⟨4, 6, 9, 3⟩, cl := [⟨4, 6, 9, 3⟩, ⟨4, 9, 6, 3⟩, ⟨6, 4, 9, 3⟩, ⟨6, 9, 4, 3⟩, ⟨9, 4, 6, 3⟩, ⟨9, 6, 4, 3⟩], A := 401710844339137332550882943022661632000, i := 6, f := 15120, σ := ⟨6, 4, 9, 3⟩ }
theorem ok_o53 : feChk cert o53 = true := by decide +kernel

noncomputable def o54 : FE := { u := ⟨4, 6, 10, 2⟩, cl := [⟨4, 6, 10, 2⟩, ⟨4, 10, 6, 2⟩, ⟨6, 4, 10, 2⟩, ⟨6, 10, 4, 2⟩, ⟨10, 4, 6, 2⟩, ⟨10, 6, 4, 2⟩], A := 825830673101464043133119614169382912000, i := 6, f := 1890, σ := ⟨6, 4, 10, 2⟩ }
theorem ok_o54 : feChk cert o54 = true := by decide +kernel

noncomputable def o55 : FE := { u := ⟨4, 7, 7, 1⟩, cl := [⟨4, 7, 7, 1⟩, ⟨7, 4, 7, 1⟩, ⟨7, 7, 4, 1⟩], A := 222552440628347069322414746851525577932800, i := 7, f := 175, σ := ⟨7, 4, 7, 1⟩ }
theorem ok_o55 : feChk cert o55 = true := by decide +kernel

noncomputable def E6 : List FE := [o48, o49, o50, o51, o52, o53, o54, o55]

theorem ok_E6 : E6.all (feChk cert) = true := by
  simp only [E6, List.all_cons, List.all_nil, ok_o48, ok_o49, ok_o50, ok_o51, ok_o52, ok_o53, ok_o54, ok_o55, Bool.and_true]

end TripleSum.A27
