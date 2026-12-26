import WeightBound.A27.Rows
/-! Orbit values, chunk 21 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o168 : FE := { u := ⟨5, 8, 8, 1⟩, cl := [⟨5, 8, 8, 1⟩, ⟨8, 5, 8, 1⟩, ⟨8, 8, 5, 1⟩], A := (-3849702894160778960570745635393765376000), i := 0, f := 0, σ := ⟨5, 8, 8, 1⟩ }
theorem ok_o168 : feChk cert o168 = true := by decide +kernel

noncomputable def o169 : FE := { u := ⟨5, 8, 8, 2⟩, cl := [⟨5, 8, 8, 2⟩, ⟨8, 5, 8, 2⟩, ⟨8, 8, 5, 2⟩], A := (-1694281279025984253847504982347087872000), i := 0, f := 0, σ := ⟨5, 8, 8, 2⟩ }
theorem ok_o169 : feChk cert o169 = true := by decide +kernel

noncomputable def o170 : FE := { u := ⟨5, 8, 8, 3⟩, cl := [⟨5, 8, 8, 3⟩, ⟨8, 5, 8, 3⟩, ⟨8, 8, 5, 3⟩], A := (-3398252883476042647209009100520958197760), i := 0, f := 0, σ := ⟨5, 8, 8, 3⟩ }
theorem ok_o170 : feChk cert o170 = true := by decide +kernel

noncomputable def o171 : FE := { u := ⟨5, 8, 8, 4⟩, cl := [⟨5, 8, 8, 4⟩, ⟨8, 5, 8, 4⟩, ⟨8, 8, 5, 4⟩], A := (-190801043800896570929283287464147943424000), i := 0, f := 0, σ := ⟨5, 8, 8, 4⟩ }
theorem ok_o171 : feChk cert o171 = true := by decide +kernel

noncomputable def o172 : FE := { u := ⟨5, 8, 9, 0⟩, cl := [⟨5, 8, 9, 0⟩, ⟨5, 9, 8, 0⟩, ⟨8, 5, 9, 0⟩, ⟨8, 9, 5, 0⟩, ⟨9, 5, 8, 0⟩, ⟨9, 8, 5, 0⟩], A := (-3633475432498715715861309760846430208000), i := 0, f := 0, σ := ⟨5, 8, 9, 0⟩ }
theorem ok_o172 : feChk cert o172 = true := by decide +kernel

noncomputable def o173 : FE := { u := ⟨5, 8, 9, 1⟩, cl := [⟨5, 8, 9, 1⟩, ⟨5, 9, 8, 1⟩, ⟨8, 5, 9, 1⟩, ⟨8, 9, 5, 1⟩, ⟨9, 5, 8, 1⟩, ⟨9, 8, 5, 1⟩], A := 54133707409640888778046104743706624000, i := 8, f := 109760, σ := ⟨8, 5, 9, 1⟩ }
theorem ok_o173 : feChk cert o173 = true := by decide +kernel

noncomputable def o174 : FE := { u := ⟨5, 8, 9, 2⟩, cl := [⟨5, 8, 9, 2⟩, ⟨5, 9, 8, 2⟩, ⟨8, 5, 9, 2⟩, ⟨8, 9, 5, 2⟩, ⟨9, 5, 8, 2⟩, ⟨9, 8, 5, 2⟩], A := (-5822877472066973141231454546164711424000), i := 0, f := 0, σ := ⟨5, 8, 9, 2⟩ }
theorem ok_o174 : feChk cert o174 = true := by decide +kernel

noncomputable def o175 : FE := { u := ⟨5, 8, 9, 3⟩, cl := [⟨5, 8, 9, 3⟩, ⟨5, 9, 8, 3⟩, ⟨8, 5, 9, 3⟩, ⟨8, 9, 5, 3⟩, ⟨9, 5, 8, 3⟩, ⟨9, 8, 5, 3⟩], A := (-36618050289862633974979283755134938932838400), i := 0, f := 0, σ := ⟨5, 8, 9, 3⟩ }
theorem ok_o175 : feChk cert o175 = true := by decide +kernel

noncomputable def E21 : List FE := [o168, o169, o170, o171, o172, o173, o174, o175]

theorem ok_E21 : E21.all (feChk cert) = true := by
  simp only [E21, List.all_cons, List.all_nil, ok_o168, ok_o169, ok_o170, ok_o171, ok_o172, ok_o173, ok_o174, ok_o175, Bool.and_true]

end TripleSum.A27
