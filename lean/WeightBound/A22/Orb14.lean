import WeightBound.A22.Rows
/-! Orbit values, chunk 14 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o112 : FE := { u := ⟨5, 5, 5, 4⟩, cl := [⟨5, 5, 5, 4⟩], A := (-3871302299399459971933951178292847981327939325802465638848713333814591488000), i := 0, f := 0, σ := ⟨5, 5, 5, 4⟩ }
theorem ok_o112 : feChk2 cert2 o112 = true := by decide +kernel

noncomputable def o113 : FE := { u := ⟨5, 5, 6, 0⟩, cl := [⟨5, 5, 6, 0⟩, ⟨5, 6, 5, 0⟩, ⟨6, 5, 5, 0⟩], A := (-7461961568246777450405687516702389814072913978929448629997655818240), i := 0, f := 0, σ := ⟨5, 5, 6, 0⟩ }
theorem ok_o113 : feChk2 cert2 o113 = true := by decide +kernel

noncomputable def o114 : FE := { u := ⟨5, 5, 6, 1⟩, cl := [⟨5, 5, 6, 1⟩, ⟨5, 6, 5, 1⟩, ⟨6, 5, 5, 1⟩], A := (-615392204174179849571420562421540614353029275762678745625914245120), i := 0, f := 0, σ := ⟨5, 5, 6, 1⟩ }
theorem ok_o114 : feChk2 cert2 o114 = true := by decide +kernel

noncomputable def o115 : FE := { u := ⟨5, 5, 6, 2⟩, cl := [⟨5, 5, 6, 2⟩, ⟨5, 6, 5, 2⟩, ⟨6, 5, 5, 2⟩], A := (-580715383374898163112982524767920169376173105722562715322769473536), i := 0, f := 0, σ := ⟨5, 5, 6, 2⟩ }
theorem ok_o115 : feChk2 cert2 o115 = true := by decide +kernel

noncomputable def o116 : FE := { u := ⟨5, 5, 6, 3⟩, cl := [⟨5, 5, 6, 3⟩, ⟨5, 6, 5, 3⟩, ⟨6, 5, 5, 3⟩], A := (-9635637361174162614981774087980874959207580945267956214663217152000), i := 0, f := 0, σ := ⟨5, 5, 6, 3⟩ }
theorem ok_o116 : feChk2 cert2 o116 = true := by decide +kernel

noncomputable def o117 : FE := { u := ⟨5, 5, 7, 0⟩, cl := [⟨5, 5, 7, 0⟩, ⟨5, 7, 5, 0⟩, ⟨7, 5, 5, 0⟩], A := (-3171750455923459398536807620038872719286908768322077295871849922560), i := 0, f := 0, σ := ⟨5, 5, 7, 0⟩ }
theorem ok_o117 : feChk2 cert2 o117 = true := by decide +kernel

noncomputable def o118 : FE := { u := ⟨5, 5, 7, 1⟩, cl := [⟨5, 5, 7, 1⟩, ⟨5, 7, 5, 1⟩, ⟨7, 5, 5, 1⟩], A := (-529053434490418483664014969262850238685931225895273026313588310016), i := 0, f := 0, σ := ⟨5, 5, 7, 1⟩ }
theorem ok_o118 : feChk2 cert2 o118 = true := by decide +kernel

noncomputable def o119 : FE := { u := ⟨5, 5, 7, 2⟩, cl := [⟨5, 5, 7, 2⟩, ⟨5, 7, 5, 2⟩, ⟨7, 5, 5, 2⟩], A := (-2774816505875024217185191335931090134141190865808142574392914739200), i := 0, f := 0, σ := ⟨5, 5, 7, 2⟩ }
theorem ok_o119 : feChk2 cert2 o119 = true := by decide +kernel

noncomputable def E14 : List FE := [o112, o113, o114, o115, o116, o117, o118, o119]

theorem ok_E14 : E14.all (feChk2 cert2) = true := by
  simp only [E14, List.all_cons, List.all_nil, ok_o112, ok_o113, ok_o114, ok_o115, ok_o116, ok_o117, ok_o118, ok_o119, Bool.and_true]

end TripleSum.A22
