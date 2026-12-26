import WeightBound.A22.Rows
/-! Orbit values, chunk 4 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o32 : FE := { u := ⟨3, 5, 6, 1⟩, cl := [⟨3, 5, 6, 1⟩, ⟨3, 6, 5, 1⟩, ⟨5, 3, 6, 1⟩, ⟨5, 6, 3, 1⟩, ⟨6, 3, 5, 1⟩, ⟨6, 5, 3, 1⟩], A := (-36623626547227312072826596520835612238855886255320065465611452416000), i := 0, f := 0, σ := ⟨3, 5, 6, 1⟩ }
theorem ok_o32 : feChk2 cert2 o32 = true := by decide +kernel

noncomputable def o33 : FE := { u := ⟨3, 5, 6, 2⟩, cl := [⟨3, 5, 6, 2⟩, ⟨3, 6, 5, 2⟩, ⟨5, 3, 6, 2⟩, ⟨5, 6, 3, 2⟩, ⟨6, 3, 5, 2⟩, ⟨6, 5, 3, 2⟩], A := (-3668549383302886819397251214767633612079452399011929567652992778240), i := 0, f := 0, σ := ⟨3, 5, 6, 2⟩ }
theorem ok_o33 : feChk2 cert2 o33 = true := by decide +kernel

noncomputable def o34 : FE := { u := ⟨3, 5, 6, 3⟩, cl := [⟨3, 5, 6, 3⟩, ⟨3, 6, 5, 3⟩, ⟨5, 3, 6, 3⟩, ⟨5, 6, 3, 3⟩, ⟨6, 3, 5, 3⟩, ⟨6, 5, 3, 3⟩], A := (-5566196828762499436514600680016824375001615270195960357471649792000), i := 0, f := 0, σ := ⟨3, 5, 6, 3⟩ }
theorem ok_o34 : feChk2 cert2 o34 = true := by decide +kernel

noncomputable def o35 : FE := { u := ⟨3, 5, 7, 1⟩, cl := [⟨3, 5, 7, 1⟩, ⟨3, 7, 5, 1⟩, ⟨5, 3, 7, 1⟩, ⟨5, 7, 3, 1⟩, ⟨7, 3, 5, 1⟩, ⟨7, 5, 3, 1⟩], A := (-20983159199116063956127246276160343137632454818900326785419837440000), i := 0, f := 0, σ := ⟨3, 5, 7, 1⟩ }
theorem ok_o35 : feChk2 cert2 o35 = true := by decide +kernel

noncomputable def o36 : FE := { u := ⟨3, 5, 7, 2⟩, cl := [⟨3, 5, 7, 2⟩, ⟨3, 7, 5, 2⟩, ⟨5, 3, 7, 2⟩, ⟨5, 7, 3, 2⟩, ⟨7, 3, 5, 2⟩, ⟨7, 5, 3, 2⟩], A := (-6692231898040382817769695646309641017916932941467269205517035110400), i := 0, f := 0, σ := ⟨3, 5, 7, 2⟩ }
theorem ok_o36 : feChk2 cert2 o36 = true := by decide +kernel

noncomputable def o37 : FE := { u := ⟨3, 5, 8, 1⟩, cl := [⟨3, 5, 8, 1⟩, ⟨3, 8, 5, 1⟩, ⟨5, 3, 8, 1⟩, ⟨5, 8, 3, 1⟩, ⟨8, 3, 5, 1⟩, ⟨8, 5, 3, 1⟩], A := (-49332574700046461882283232446658224448557488152685389347500851200000), i := 0, f := 0, σ := ⟨3, 5, 8, 1⟩ }
theorem ok_o37 : feChk2 cert2 o37 = true := by decide +kernel

noncomputable def o38 : FE := { u := ⟨3, 6, 6, 0⟩, cl := [⟨3, 6, 6, 0⟩, ⟨6, 3, 6, 0⟩, ⟨6, 6, 3, 0⟩], A := (-387238856812576253730778292618315040204422822493557539802736859545600), i := 0, f := 0, σ := ⟨3, 6, 6, 0⟩ }
theorem ok_o38 : feChk2 cert2 o38 = true := by decide +kernel

noncomputable def o39 : FE := { u := ⟨3, 6, 6, 1⟩, cl := [⟨3, 6, 6, 1⟩, ⟨6, 3, 6, 1⟩, ⟨6, 6, 3, 1⟩], A := (-7171539667760435916493934720250878786254094060908968126131365478400), i := 0, f := 0, σ := ⟨3, 6, 6, 1⟩ }
theorem ok_o39 : feChk2 cert2 o39 = true := by decide +kernel

noncomputable def E4 : List FE := [o32, o33, o34, o35, o36, o37, o38, o39]

theorem ok_E4 : E4.all (feChk2 cert2) = true := by
  simp only [E4, List.all_cons, List.all_nil, ok_o32, ok_o33, ok_o34, ok_o35, ok_o36, ok_o37, ok_o38, ok_o39, Bool.and_true]

end TripleSum.A22
