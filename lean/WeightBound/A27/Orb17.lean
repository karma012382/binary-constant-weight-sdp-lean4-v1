import WeightBound.A27.Rows
/-! Orbit values, chunk 17 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o136 : FE := { u := ⟨5, 6, 8, 1⟩, cl := [⟨5, 6, 8, 1⟩, ⟨5, 8, 6, 1⟩, ⟨6, 5, 8, 1⟩, ⟨6, 8, 5, 1⟩, ⟨8, 5, 6, 1⟩, ⟨8, 6, 5, 1⟩], A := (-12950296935331880187155790852406640640000), i := 0, f := 0, σ := ⟨5, 6, 8, 1⟩ }
theorem ok_o136 : feChk cert o136 = true := by decide +kernel

noncomputable def o137 : FE := { u := ⟨5, 6, 8, 2⟩, cl := [⟨5, 6, 8, 2⟩, ⟨5, 8, 6, 2⟩, ⟨6, 5, 8, 2⟩, ⟨6, 8, 5, 2⟩, ⟨8, 5, 6, 2⟩, ⟨8, 6, 5, 2⟩], A := (-487583790990698267338007575704423628800), i := 0, f := 0, σ := ⟨5, 6, 8, 2⟩ }
theorem ok_o137 : feChk cert o137 = true := by decide +kernel

noncomputable def o138 : FE := { u := ⟨5, 6, 8, 3⟩, cl := [⟨5, 6, 8, 3⟩, ⟨5, 8, 6, 3⟩, ⟨6, 5, 8, 3⟩, ⟨6, 8, 5, 3⟩, ⟨8, 5, 6, 3⟩, ⟨8, 6, 5, 3⟩], A := (-257908539891093430492600905260806963200), i := 0, f := 0, σ := ⟨5, 6, 8, 3⟩ }
theorem ok_o138 : feChk cert o138 = true := by decide +kernel

noncomputable def o139 : FE := { u := ⟨5, 6, 8, 4⟩, cl := [⟨5, 6, 8, 4⟩, ⟨5, 8, 6, 4⟩, ⟨6, 5, 8, 4⟩, ⟨6, 8, 5, 4⟩, ⟨8, 5, 6, 4⟩, ⟨8, 6, 5, 4⟩], A := (-2079996332877867639994455709736710963200), i := 0, f := 0, σ := ⟨5, 6, 8, 4⟩ }
theorem ok_o139 : feChk cert o139 = true := by decide +kernel

noncomputable def o140 : FE := { u := ⟨5, 6, 9, 1⟩, cl := [⟨5, 6, 9, 1⟩, ⟨5, 9, 6, 1⟩, ⟨6, 5, 9, 1⟩, ⟨6, 9, 5, 1⟩, ⟨9, 5, 6, 1⟩, ⟨9, 6, 5, 1⟩], A := (-17968189762089078963975255856118759424000), i := 0, f := 0, σ := ⟨5, 6, 9, 1⟩ }
theorem ok_o140 : feChk cert o140 = true := by decide +kernel

noncomputable def o141 : FE := { u := ⟨5, 6, 9, 2⟩, cl := [⟨5, 6, 9, 2⟩, ⟨5, 9, 6, 2⟩, ⟨6, 5, 9, 2⟩, ⟨6, 9, 5, 2⟩, ⟨9, 5, 6, 2⟩, ⟨9, 6, 5, 2⟩], A := (-524670503781267206543734720570589184000), i := 0, f := 0, σ := ⟨5, 6, 9, 2⟩ }
theorem ok_o141 : feChk cert o141 = true := by decide +kernel

noncomputable def o142 : FE := { u := ⟨5, 6, 9, 3⟩, cl := [⟨5, 6, 9, 3⟩, ⟨5, 9, 6, 3⟩, ⟨6, 5, 9, 3⟩, ⟨6, 9, 5, 3⟩, ⟨9, 5, 6, 3⟩, ⟨9, 6, 5, 3⟩], A := (-7169197173057275115624703930700660736000), i := 0, f := 0, σ := ⟨5, 6, 9, 3⟩ }
theorem ok_o142 : feChk cert o142 = true := by decide +kernel

noncomputable def o143 : FE := { u := ⟨5, 6, 10, 1⟩, cl := [⟨5, 6, 10, 1⟩, ⟨5, 10, 6, 1⟩, ⟨6, 5, 10, 1⟩, ⟨6, 10, 5, 1⟩, ⟨10, 5, 6, 1⟩, ⟨10, 6, 5, 1⟩], A := (-2328859427038987954149390906933903360000), i := 0, f := 0, σ := ⟨5, 6, 10, 1⟩ }
theorem ok_o143 : feChk cert o143 = true := by decide +kernel

noncomputable def E17 : List FE := [o136, o137, o138, o139, o140, o141, o142, o143]

theorem ok_E17 : E17.all (feChk cert) = true := by
  simp only [E17, List.all_cons, List.all_nil, ok_o136, ok_o137, ok_o138, ok_o139, ok_o140, ok_o141, ok_o142, ok_o143, Bool.and_true]

end TripleSum.A27
