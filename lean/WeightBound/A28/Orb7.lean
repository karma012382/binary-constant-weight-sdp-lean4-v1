import WeightBound.A28.Rows
/-! Orbit values, chunk 7 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o56 : FE := { u := ⟨4, 6, 10, 4⟩, cl := [⟨4, 6, 10, 4⟩, ⟨4, 10, 6, 4⟩, ⟨6, 4, 10, 4⟩, ⟨6, 10, 4, 4⟩, ⟨10, 4, 6, 4⟩, ⟨10, 6, 4, 4⟩], A := (-1700295793253482534458228992319168807752863079987597841564576077144019391563694080000), i := 0, f := 0, σ := ⟨4, 6, 10, 4⟩ }
theorem ok_o56 : feChk2 cert2 o56 = true := by decide +kernel

noncomputable def o57 : FE := { u := ⟨4, 7, 7, 3⟩, cl := [⟨4, 7, 7, 3⟩, ⟨7, 4, 7, 3⟩, ⟨7, 7, 4, 3⟩], A := (-5028814459934904184090991552699485232427621155572424077490674684182907684356567859200), i := 0, f := 0, σ := ⟨4, 7, 7, 3⟩ }
theorem ok_o57 : feChk2 cert2 o57 = true := by decide +kernel

noncomputable def o58 : FE := { u := ⟨4, 7, 7, 4⟩, cl := [⟨4, 7, 7, 4⟩, ⟨7, 4, 7, 4⟩, ⟨7, 7, 4, 4⟩], A := (-142613789195732538509375843105416409780690485884430564274486308017741476630259302400), i := 0, f := 0, σ := ⟨4, 7, 7, 4⟩ }
theorem ok_o58 : feChk2 cert2 o58 = true := by decide +kernel

noncomputable def o59 : FE := { u := ⟨4, 7, 7, 5⟩, cl := [⟨4, 7, 7, 5⟩, ⟨7, 4, 7, 5⟩, ⟨7, 7, 4, 5⟩], A := (-44446585289360609555009106028494516425817667849544400285462958440558654463672320000), i := 0, f := 0, σ := ⟨4, 7, 7, 5⟩ }
theorem ok_o59 : feChk2 cert2 o59 = true := by decide +kernel

noncomputable def o60 : FE := { u := ⟨4, 7, 7, 6⟩, cl := [⟨4, 7, 7, 6⟩, ⟨7, 4, 7, 6⟩, ⟨7, 7, 4, 6⟩], A := (-142613198524413202855832239494505875071338235679655821696370972210377421147550515200), i := 0, f := 0, σ := ⟨4, 7, 7, 6⟩ }
theorem ok_o60 : feChk2 cert2 o60 = true := by decide +kernel

noncomputable def o61 : FE := { u := ⟨4, 7, 7, 7⟩, cl := [⟨4, 7, 7, 7⟩, ⟨7, 4, 7, 7⟩, ⟨7, 7, 4, 7⟩], A := (-5028775160349060464869708338101221480137747108637969315275960271801757055515099136000), i := 0, f := 0, σ := ⟨4, 7, 7, 7⟩ }
theorem ok_o61 : feChk2 cert2 o61 = true := by decide +kernel

noncomputable def o62 : FE := { u := ⟨4, 7, 8, 3⟩, cl := [⟨4, 7, 8, 3⟩, ⟨4, 8, 7, 3⟩, ⟨7, 4, 8, 3⟩, ⟨7, 8, 4, 3⟩, ⟨8, 4, 7, 3⟩, ⟨8, 7, 4, 3⟩], A := (-768044321287205985587403425955530905436034954662179249483286255782315645066857676800), i := 0, f := 0, σ := ⟨4, 7, 8, 3⟩ }
theorem ok_o62 : feChk2 cert2 o62 = true := by decide +kernel

noncomputable def o63 : FE := { u := ⟨4, 7, 8, 4⟩, cl := [⟨4, 7, 8, 4⟩, ⟨4, 8, 7, 4⟩, ⟨7, 4, 8, 4⟩, ⟨7, 8, 4, 4⟩, ⟨8, 4, 7, 4⟩, ⟨8, 7, 4, 4⟩], A := (-61955236993869995758816254129734970083351511633000565664916693641115041047511040000), i := 0, f := 0, σ := ⟨4, 7, 8, 4⟩ }
theorem ok_o63 : feChk2 cert2 o63 = true := by decide +kernel

noncomputable def E7 : List FE := [o56, o57, o58, o59, o60, o61, o62, o63]

theorem ok_E7 : E7.all (feChk2 cert2) = true := by
  simp only [E7, List.all_cons, List.all_nil, ok_o56, ok_o57, ok_o58, ok_o59, ok_o60, ok_o61, ok_o62, ok_o63, Bool.and_true]

end TripleSum.A28
