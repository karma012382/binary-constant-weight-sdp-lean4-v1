import WeightBound.A27.Rows
/-! Orbit values, chunk 8 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o64 : FE := { u := ⟨4, 7, 9, 1⟩, cl := [⟨4, 7, 9, 1⟩, ⟨4, 9, 7, 1⟩, ⟨7, 4, 9, 1⟩, ⟨7, 9, 4, 1⟩, ⟨9, 4, 7, 1⟩, ⟨9, 7, 4, 1⟩], A := (-31386483021799564618568106328637571072000), i := 0, f := 0, σ := ⟨4, 7, 9, 1⟩ }
theorem ok_o64 : feChk cert o64 = true := by decide +kernel

noncomputable def o65 : FE := { u := ⟨4, 7, 9, 2⟩, cl := [⟨4, 7, 9, 2⟩, ⟨4, 9, 7, 2⟩, ⟨7, 4, 9, 2⟩, ⟨7, 9, 4, 2⟩, ⟨9, 4, 7, 2⟩, ⟨9, 7, 4, 2⟩], A := (-1050088380552020984244364089174786048000), i := 0, f := 0, σ := ⟨4, 7, 9, 2⟩ }
theorem ok_o65 : feChk cert o65 = true := by decide +kernel

noncomputable def o66 : FE := { u := ⟨4, 7, 9, 3⟩, cl := [⟨4, 7, 9, 3⟩, ⟨4, 9, 7, 3⟩, ⟨7, 4, 9, 3⟩, ⟨7, 9, 4, 3⟩, ⟨9, 4, 7, 3⟩, ⟨9, 7, 4, 3⟩], A := (-5165787414818423481679030937988995481600), i := 0, f := 0, σ := ⟨4, 7, 9, 3⟩ }
theorem ok_o66 : feChk cert o66 = true := by decide +kernel

noncomputable def o67 : FE := { u := ⟨4, 7, 10, 1⟩, cl := [⟨4, 7, 10, 1⟩, ⟨4, 10, 7, 1⟩, ⟨7, 4, 10, 1⟩, ⟨7, 10, 4, 1⟩, ⟨10, 4, 7, 1⟩, ⟨10, 7, 4, 1⟩], A := (-36242167575961108800255444652079972352000), i := 0, f := 0, σ := ⟨4, 7, 10, 1⟩ }
theorem ok_o67 : feChk cert o67 = true := by decide +kernel

noncomputable def o68 : FE := { u := ⟨4, 7, 10, 2⟩, cl := [⟨4, 7, 10, 2⟩, ⟨4, 10, 7, 2⟩, ⟨7, 4, 10, 2⟩, ⟨7, 10, 4, 2⟩, ⟨10, 4, 7, 2⟩, ⟨10, 7, 4, 2⟩], A := (-7637953661806591511245266492614875545600), i := 0, f := 0, σ := ⟨4, 7, 10, 2⟩ }
theorem ok_o68 : feChk cert o68 = true := by decide +kernel

noncomputable def o69 : FE := { u := ⟨4, 7, 11, 1⟩, cl := [⟨4, 7, 11, 1⟩, ⟨4, 11, 7, 1⟩, ⟨7, 4, 11, 1⟩, ⟨7, 11, 4, 1⟩, ⟨11, 4, 7, 1⟩, ⟨11, 7, 4, 1⟩], A := 40328446544658401797215414223563128832000, i := 7, f := 350, σ := ⟨7, 4, 11, 1⟩ }
theorem ok_o69 : feChk cert o69 = true := by decide +kernel

noncomputable def o70 : FE := { u := ⟨4, 8, 8, 0⟩, cl := [⟨4, 8, 8, 0⟩, ⟨8, 4, 8, 0⟩, ⟨8, 8, 4, 0⟩], A := (-22724325476113186704992984212656734443929600), i := 0, f := 0, σ := ⟨4, 8, 8, 0⟩ }
theorem ok_o70 : feChk cert o70 = true := by decide +kernel

noncomputable def o71 : FE := { u := ⟨4, 8, 8, 1⟩, cl := [⟨4, 8, 8, 1⟩, ⟨8, 4, 8, 1⟩, ⟨8, 8, 4, 1⟩], A := (-3213510987530620800735497401707528192000), i := 0, f := 0, σ := ⟨4, 8, 8, 1⟩ }
theorem ok_o71 : feChk cert o71 = true := by decide +kernel

noncomputable def E8 : List FE := [o64, o65, o66, o67, o68, o69, o70, o71]

theorem ok_E8 : E8.all (feChk cert) = true := by
  simp only [E8, List.all_cons, List.all_nil, ok_o64, ok_o65, ok_o66, ok_o67, ok_o68, ok_o69, ok_o70, ok_o71, Bool.and_true]

end TripleSum.A27
