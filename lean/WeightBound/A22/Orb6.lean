import WeightBound.A22.Rows
/-! Orbit values, chunk 6 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o48 : FE := { u := ⟨3, 7, 7, 0⟩, cl := [⟨3, 7, 7, 0⟩, ⟨7, 3, 7, 0⟩, ⟨7, 7, 3, 0⟩], A := (-26257147902431366350324202232687357417096716004048013968537550848000), i := 0, f := 0, σ := ⟨3, 7, 7, 0⟩ }
theorem ok_o48 : feChk2 cert2 o48 = true := by decide +kernel

noncomputable def o49 : FE := { u := ⟨3, 7, 7, 1⟩, cl := [⟨3, 7, 7, 1⟩, ⟨7, 3, 7, 1⟩, ⟨7, 7, 3, 1⟩], A := (-8928884956295322418726973609013829342670420127012370298490480230400), i := 0, f := 0, σ := ⟨3, 7, 7, 1⟩ }
theorem ok_o49 : feChk2 cert2 o49 = true := by decide +kernel

noncomputable def o50 : FE := { u := ⟨3, 7, 7, 2⟩, cl := [⟨3, 7, 7, 2⟩, ⟨7, 3, 7, 2⟩, ⟨7, 7, 3, 2⟩], A := (-37945235994371821653314659870987028142054712299693799143848552693760), i := 0, f := 0, σ := ⟨3, 7, 7, 2⟩ }
theorem ok_o50 : feChk2 cert2 o50 = true := by decide +kernel

noncomputable def o51 : FE := { u := ⟨3, 7, 8, 0⟩, cl := [⟨3, 7, 8, 0⟩, ⟨3, 8, 7, 0⟩, ⟨7, 3, 8, 0⟩, ⟨7, 8, 3, 0⟩, ⟨8, 3, 7, 0⟩, ⟨8, 7, 3, 0⟩], A := (-52571585145332664642757752452009422040860551442189400755513432473600), i := 0, f := 0, σ := ⟨3, 7, 8, 0⟩ }
theorem ok_o51 : feChk2 cert2 o51 = true := by decide +kernel

noncomputable def o52 : FE := { u := ⟨3, 7, 8, 1⟩, cl := [⟨3, 7, 8, 1⟩, ⟨3, 8, 7, 1⟩, ⟨7, 3, 8, 1⟩, ⟨7, 8, 3, 1⟩, ⟨8, 3, 7, 1⟩, ⟨8, 7, 3, 1⟩], A := (-57448879019083467288733942658556835021138423031647689646603763712000), i := 0, f := 0, σ := ⟨3, 7, 8, 1⟩ }
theorem ok_o52 : feChk2 cert2 o52 = true := by decide +kernel

noncomputable def o53 : FE := { u := ⟨3, 7, 9, 0⟩, cl := [⟨3, 7, 9, 0⟩, ⟨3, 9, 7, 0⟩, ⟨7, 3, 9, 0⟩, ⟨7, 9, 3, 0⟩, ⟨9, 3, 7, 0⟩, ⟨9, 7, 3, 0⟩], A := (-216738519549781762054001869280203979908101919596495075880697069568000), i := 0, f := 0, σ := ⟨3, 7, 9, 0⟩ }
theorem ok_o53 : feChk2 cert2 o53 = true := by decide +kernel

noncomputable def o54 : FE := { u := ⟨3, 8, 8, 0⟩, cl := [⟨3, 8, 8, 0⟩, ⟨8, 3, 8, 0⟩, ⟨8, 8, 3, 0⟩], A := (-83406106697071756837591292705567940909266594169710183749317663129600), i := 0, f := 0, σ := ⟨3, 8, 8, 0⟩ }
theorem ok_o54 : feChk2 cert2 o54 = true := by decide +kernel

noncomputable def o55 : FE := { u := ⟨3, 8, 8, 1⟩, cl := [⟨3, 8, 8, 1⟩, ⟨8, 3, 8, 1⟩, ⟨8, 8, 3, 1⟩], A := (-298537460993047154531442552274569524009158082579899117341648932044800), i := 0, f := 0, σ := ⟨3, 8, 8, 1⟩ }
theorem ok_o55 : feChk2 cert2 o55 = true := by decide +kernel

noncomputable def E6 : List FE := [o48, o49, o50, o51, o52, o53, o54, o55]

theorem ok_E6 : E6.all (feChk2 cert2) = true := by
  simp only [E6, List.all_cons, List.all_nil, ok_o48, ok_o49, ok_o50, ok_o51, ok_o52, ok_o53, ok_o54, ok_o55, Bool.and_true]

end TripleSum.A22
