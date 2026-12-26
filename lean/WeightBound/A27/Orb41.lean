import WeightBound.A27.Rows
/-! Orbit values, chunk 41 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o328 : FE := { u := ⟨8, 8, 11, 0⟩, cl := [⟨8, 8, 11, 0⟩, ⟨8, 11, 8, 0⟩, ⟨11, 8, 8, 0⟩], A := (-125494475741119745009816730868567454515200), i := 0, f := 0, σ := ⟨8, 8, 11, 0⟩ }
theorem ok_o328 : feChk cert o328 = true := by decide +kernel

noncomputable def o329 : FE := { u := ⟨8, 9, 9, 0⟩, cl := [⟨8, 9, 9, 0⟩, ⟨9, 8, 9, 0⟩, ⟨9, 9, 8, 0⟩], A := (-8066247909704252092501717590554443776000), i := 0, f := 0, σ := ⟨8, 9, 9, 0⟩ }
theorem ok_o329 : feChk cert o329 = true := by decide +kernel

noncomputable def o330 : FE := { u := ⟨8, 9, 9, 1⟩, cl := [⟨8, 9, 9, 1⟩, ⟨9, 8, 9, 1⟩, ⟨9, 9, 8, 1⟩], A := (-14696100531224660438905800652983631872000), i := 0, f := 0, σ := ⟨8, 9, 9, 1⟩ }
theorem ok_o330 : feChk cert o330 = true := by decide +kernel

noncomputable def o331 : FE := { u := ⟨8, 9, 10, 0⟩, cl := [⟨8, 9, 10, 0⟩, ⟨8, 10, 9, 0⟩, ⟨9, 8, 10, 0⟩, ⟨9, 10, 8, 0⟩, ⟨10, 8, 9, 0⟩, ⟨10, 9, 8, 0⟩], A := (-82933271633272017179317194637896056832000), i := 0, f := 0, σ := ⟨8, 9, 10, 0⟩ }
theorem ok_o331 : feChk cert o331 = true := by decide +kernel

noncomputable def o332 : FE := { u := ⟨9, 9, 9, 0⟩, cl := [⟨9, 9, 9, 0⟩], A := (-483653606742796636642499872807798702080000), i := 0, f := 0, σ := ⟨9, 9, 9, 0⟩ }
theorem ok_o332 : feChk cert o332 = true := by decide +kernel

noncomputable def E41 : List FE := [o328, o329, o330, o331, o332]

theorem ok_E41 : E41.all (feChk cert) = true := by
  simp only [E41, List.all_cons, List.all_nil, ok_o328, ok_o329, ok_o330, ok_o331, ok_o332, Bool.and_true]

end TripleSum.A27
