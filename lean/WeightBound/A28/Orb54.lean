import WeightBound.A28.Rows
/-! Orbit values, chunk 54 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o432 : FE := { u := ⟨8, 8, 12, 0⟩, cl := [⟨8, 8, 12, 0⟩, ⟨8, 12, 8, 0⟩, ⟨12, 8, 8, 0⟩], A := (-38137467821195738075242517009412342740147311388225114446402764235104123147434065920000), i := 0, f := 0, σ := ⟨8, 8, 12, 0⟩ }
theorem ok_o432 : feChk2 cert2 o432 = true := by decide +kernel

noncomputable def o433 : FE := { u := ⟨8, 9, 9, 0⟩, cl := [⟨8, 9, 9, 0⟩, ⟨9, 8, 9, 0⟩, ⟨9, 9, 8, 0⟩], A := (-259239984969458901742284426565707141814693159716851392790666419386627333958926336000), i := 0, f := 0, σ := ⟨8, 9, 9, 0⟩ }
theorem ok_o433 : feChk2 cert2 o433 = true := by decide +kernel

noncomputable def o434 : FE := { u := ⟨8, 9, 9, 1⟩, cl := [⟨8, 9, 9, 1⟩, ⟨9, 8, 9, 1⟩, ⟨9, 9, 8, 1⟩], A := (-70257063758195751457841378628078199636745443389102573635713331379290985933570048000), i := 0, f := 0, σ := ⟨8, 9, 9, 1⟩ }
theorem ok_o434 : feChk2 cert2 o434 = true := by decide +kernel

noncomputable def o435 : FE := { u := ⟨8, 9, 9, 2⟩, cl := [⟨8, 9, 9, 2⟩, ⟨9, 8, 9, 2⟩, ⟨9, 9, 8, 2⟩], A := (-259244106130960622177841028145071172426315499452959162184281753091769823137890304000), i := 0, f := 0, σ := ⟨8, 9, 9, 2⟩ }
theorem ok_o435 : feChk2 cert2 o435 = true := by decide +kernel

noncomputable def o436 : FE := { u := ⟨8, 9, 10, 0⟩, cl := [⟨8, 9, 10, 0⟩, ⟨8, 10, 9, 0⟩, ⟨9, 8, 10, 0⟩, ⟨9, 10, 8, 0⟩, ⟨10, 8, 9, 0⟩, ⟨10, 9, 8, 0⟩], A := (-731074854727971351847730856880459644949868498323021782096333690677269776247554048000), i := 0, f := 0, σ := ⟨8, 9, 10, 0⟩ }
theorem ok_o436 : feChk2 cert2 o436 = true := by decide +kernel

noncomputable def o437 : FE := { u := ⟨8, 9, 10, 1⟩, cl := [⟨8, 9, 10, 1⟩, ⟨8, 10, 9, 1⟩, ⟨9, 8, 10, 1⟩, ⟨9, 10, 8, 1⟩, ⟨10, 8, 9, 1⟩, ⟨10, 9, 8, 1⟩], A := (-731067041687838817582949557643392340975777965072560493363511144513350641962188800000), i := 0, f := 0, σ := ⟨8, 9, 10, 1⟩ }
theorem ok_o437 : feChk2 cert2 o437 = true := by decide +kernel

noncomputable def o438 : FE := { u := ⟨8, 9, 11, 0⟩, cl := [⟨8, 9, 11, 0⟩, ⟨8, 11, 9, 0⟩, ⟨9, 8, 11, 0⟩, ⟨9, 11, 8, 0⟩, ⟨11, 8, 9, 0⟩, ⟨11, 9, 8, 0⟩], A := (-2904795657024015287382138489381209072745927486932715334755893378957784235345182720000), i := 0, f := 0, σ := ⟨8, 9, 11, 0⟩ }
theorem ok_o438 : feChk2 cert2 o438 = true := by decide +kernel

noncomputable def o439 : FE := { u := ⟨8, 10, 10, 0⟩, cl := [⟨8, 10, 10, 0⟩, ⟨10, 8, 10, 0⟩, ⟨10, 10, 8, 0⟩], A := (-3865309355935404956746445499609139849308043139206116749054042910438797961938023219200), i := 0, f := 0, σ := ⟨8, 10, 10, 0⟩ }
theorem ok_o439 : feChk2 cert2 o439 = true := by decide +kernel

noncomputable def E54 : List FE := [o432, o433, o434, o435, o436, o437, o438, o439]

theorem ok_E54 : E54.all (feChk2 cert2) = true := by
  simp only [E54, List.all_cons, List.all_nil, ok_o432, ok_o433, ok_o434, ok_o435, ok_o436, ok_o437, ok_o438, ok_o439, Bool.and_true]

end TripleSum.A28
