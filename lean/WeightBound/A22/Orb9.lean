import WeightBound.A22.Rows
/-! Orbit values, chunk 9 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o72 : FE := { u := ⟨4, 4, 8, 1⟩, cl := [⟨4, 4, 8, 1⟩, ⟨4, 8, 4, 1⟩, ⟨8, 4, 4, 1⟩], A := (-66223306472677769818123876944924020699075216080164241870115328491520), i := 0, f := 0, σ := ⟨4, 4, 8, 1⟩ }
theorem ok_o72 : feChk2 cert2 o72 = true := by decide +kernel

noncomputable def o73 : FE := { u := ⟨4, 5, 5, 0⟩, cl := [⟨4, 5, 5, 0⟩, ⟨5, 4, 5, 0⟩, ⟨5, 5, 4, 0⟩], A := (-239735188271548247299004377814848941424108018682163852961908365721600), i := 0, f := 0, σ := ⟨4, 5, 5, 0⟩ }
theorem ok_o73 : feChk2 cert2 o73 = true := by decide +kernel

noncomputable def o74 : FE := { u := ⟨4, 5, 5, 1⟩, cl := [⟨4, 5, 5, 1⟩, ⟨5, 4, 5, 1⟩, ⟨5, 5, 4, 1⟩], A := (-7453325707226294838695881594401161369573116740011913634032270704640), i := 0, f := 0, σ := ⟨4, 5, 5, 1⟩ }
theorem ok_o74 : feChk2 cert2 o74 = true := by decide +kernel

noncomputable def o75 : FE := { u := ⟨4, 5, 5, 2⟩, cl := [⟨4, 5, 5, 2⟩, ⟨5, 4, 5, 2⟩, ⟨5, 5, 4, 2⟩], A := (-934937524264111341866642143111685537581484111743028126299749089280), i := 0, f := 0, σ := ⟨4, 5, 5, 2⟩ }
theorem ok_o75 : feChk2 cert2 o75 = true := by decide +kernel

noncomputable def o76 : FE := { u := ⟨4, 5, 5, 3⟩, cl := [⟨4, 5, 5, 3⟩, ⟨5, 4, 5, 3⟩, ⟨5, 5, 4, 3⟩], A := (-1527042294055009557858852716435988379502021233179697483758541209600), i := 0, f := 0, σ := ⟨4, 5, 5, 3⟩ }
theorem ok_o76 : feChk2 cert2 o76 = true := by decide +kernel

noncomputable def o77 : FE := { u := ⟨4, 5, 5, 4⟩, cl := [⟨4, 5, 5, 4⟩, ⟨5, 4, 5, 4⟩, ⟨5, 5, 4, 4⟩], A := (-26311999911418847351524296338153596859906587782782280540935757496320), i := 0, f := 0, σ := ⟨4, 5, 5, 4⟩ }
theorem ok_o77 : feChk2 cert2 o77 = true := by decide +kernel

noncomputable def o78 : FE := { u := ⟨4, 5, 6, 0⟩, cl := [⟨4, 5, 6, 0⟩, ⟨4, 6, 5, 0⟩, ⟨5, 4, 6, 0⟩, ⟨5, 6, 4, 0⟩, ⟨6, 4, 5, 0⟩, ⟨6, 5, 4, 0⟩], A := (-654993017991734790677858299965240111789160753542015235310568131788800), i := 0, f := 0, σ := ⟨4, 5, 6, 0⟩ }
theorem ok_o78 : feChk2 cert2 o78 = true := by decide +kernel

noncomputable def o79 : FE := { u := ⟨4, 5, 6, 1⟩, cl := [⟨4, 5, 6, 1⟩, ⟨4, 6, 5, 1⟩, ⟨5, 4, 6, 1⟩, ⟨5, 6, 4, 1⟩, ⟨6, 4, 5, 1⟩, ⟨6, 5, 4, 1⟩], A := (-3309831271190637099499635774041733370956478431038095936013834649600), i := 0, f := 0, σ := ⟨4, 5, 6, 1⟩ }
theorem ok_o79 : feChk2 cert2 o79 = true := by decide +kernel

noncomputable def E9 : List FE := [o72, o73, o74, o75, o76, o77, o78, o79]

theorem ok_E9 : E9.all (feChk2 cert2) = true := by
  simp only [E9, List.all_cons, List.all_nil, ok_o72, ok_o73, ok_o74, ok_o75, ok_o76, ok_o77, ok_o78, ok_o79, Bool.and_true]

end TripleSum.A22
