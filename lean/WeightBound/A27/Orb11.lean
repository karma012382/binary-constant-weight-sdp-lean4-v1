import WeightBound.A27.Rows
/-! Orbit values, chunk 11 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o88 : FE := { u := ⟨4, 9, 9, 3⟩, cl := [⟨4, 9, 9, 3⟩, ⟨9, 4, 9, 3⟩, ⟨9, 9, 4, 3⟩], A := (-158361555963937384831246092961148672409600), i := 0, f := 0, σ := ⟨4, 9, 9, 3⟩ }
theorem ok_o88 : feChk cert o88 = true := by decide +kernel

noncomputable def o89 : FE := { u := ⟨4, 9, 10, 0⟩, cl := [⟨4, 9, 10, 0⟩, ⟨4, 10, 9, 0⟩, ⟨9, 4, 10, 0⟩, ⟨9, 10, 4, 0⟩, ⟨10, 4, 9, 0⟩, ⟨10, 9, 4, 0⟩], A := (-79591473737013613233116148647830172467200), i := 0, f := 0, σ := ⟨4, 9, 10, 0⟩ }
theorem ok_o89 : feChk cert o89 = true := by decide +kernel

noncomputable def o90 : FE := { u := ⟨4, 9, 10, 1⟩, cl := [⟨4, 9, 10, 1⟩, ⟨4, 10, 9, 1⟩, ⟨9, 4, 10, 1⟩, ⟨9, 10, 4, 1⟩, ⟨10, 4, 9, 1⟩, ⟨10, 9, 4, 1⟩], A := (-3497458582216409329739689812366144307200), i := 0, f := 0, σ := ⟨4, 9, 10, 1⟩ }
theorem ok_o90 : feChk cert o90 = true := by decide +kernel

noncomputable def o91 : FE := { u := ⟨4, 9, 10, 2⟩, cl := [⟨4, 9, 10, 2⟩, ⟨4, 10, 9, 2⟩, ⟨9, 4, 10, 2⟩, ⟨9, 10, 4, 2⟩, ⟨10, 4, 9, 2⟩, ⟨10, 9, 4, 2⟩], A := 7267348130874065803332873225894887424000, i := 9, f := 3780, σ := ⟨9, 4, 10, 2⟩ }
theorem ok_o91 : feChk cert o91 = true := by decide +kernel

noncomputable def o92 : FE := { u := ⟨4, 9, 11, 0⟩, cl := [⟨4, 9, 11, 0⟩, ⟨4, 11, 9, 0⟩, ⟨9, 4, 11, 0⟩, ⟨9, 11, 4, 0⟩, ⟨11, 4, 9, 0⟩, ⟨11, 9, 4, 0⟩], A := 49890534603017894793996304189743326822400, i := 9, f := 1620, σ := ⟨9, 4, 11, 0⟩ }
theorem ok_o92 : feChk cert o92 = true := by decide +kernel

noncomputable def o93 : FE := { u := ⟨4, 9, 11, 1⟩, cl := [⟨4, 9, 11, 1⟩, ⟨4, 11, 9, 1⟩, ⟨9, 4, 11, 1⟩, ⟨9, 11, 4, 1⟩, ⟨11, 4, 9, 1⟩, ⟨11, 9, 4, 1⟩], A := 229999724118952894568770857983214511718400, i := 9, f := 1620, σ := ⟨9, 4, 11, 1⟩ }
theorem ok_o93 : feChk cert o93 = true := by decide +kernel

noncomputable def o94 : FE := { u := ⟨4, 9, 12, 0⟩, cl := [⟨4, 9, 12, 0⟩, ⟨4, 12, 9, 0⟩, ⟨9, 4, 12, 0⟩, ⟨9, 12, 4, 0⟩, ⟨12, 4, 9, 0⟩, ⟨12, 9, 4, 0⟩], A := (-1641461014641290762202729957530004110494924800), i := 0, f := 0, σ := ⟨4, 9, 12, 0⟩ }
theorem ok_o94 : feChk cert o94 = true := by decide +kernel

noncomputable def o95 : FE := { u := ⟨4, 10, 10, 0⟩, cl := [⟨4, 10, 10, 0⟩, ⟨10, 4, 10, 0⟩, ⟨10, 10, 4, 0⟩], A := (-342691884627935578141330436447305256140800), i := 0, f := 0, σ := ⟨4, 10, 10, 0⟩ }
theorem ok_o95 : feChk cert o95 = true := by decide +kernel

noncomputable def E11 : List FE := [o88, o89, o90, o91, o92, o93, o94, o95]

theorem ok_E11 : E11.all (feChk cert) = true := by
  simp only [E11, List.all_cons, List.all_nil, ok_o88, ok_o89, ok_o90, ok_o91, ok_o92, ok_o93, ok_o94, ok_o95, Bool.and_true]

end TripleSum.A27
