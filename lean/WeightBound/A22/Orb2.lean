import WeightBound.A22.Rows
/-! Orbit values, chunk 2 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o16 : FE := { u := ⟨3, 3, 5, 4⟩, cl := [⟨3, 3, 5, 4⟩, ⟨3, 5, 3, 4⟩, ⟨5, 3, 3, 4⟩], A := (-9498758714427472809369117493457447069018850300135660656334974484480), i := 0, f := 0, σ := ⟨3, 3, 5, 4⟩ }
theorem ok_o16 : feChk2 cert2 o16 = true := by decide +kernel

noncomputable def o17 : FE := { u := ⟨3, 3, 6, 3⟩, cl := [⟨3, 3, 6, 3⟩, ⟨3, 6, 3, 3⟩, ⟨6, 3, 3, 3⟩], A := (-18082069581764483513092282930064402262419968086812539089478515425280), i := 0, f := 0, σ := ⟨3, 3, 6, 3⟩ }
theorem ok_o17 : feChk2 cert2 o17 = true := by decide +kernel

noncomputable def o18 : FE := { u := ⟨3, 4, 4, 2⟩, cl := [⟨3, 4, 4, 2⟩, ⟨4, 3, 4, 2⟩, ⟨4, 4, 3, 2⟩], A := (-407959727787171302917215315258098100258456831317991488809398907699200), i := 0, f := 0, σ := ⟨3, 4, 4, 2⟩ }
theorem ok_o18 : feChk2 cert2 o18 = true := by decide +kernel

noncomputable def o19 : FE := { u := ⟨3, 4, 4, 3⟩, cl := [⟨3, 4, 4, 3⟩, ⟨4, 3, 4, 3⟩, ⟨4, 4, 3, 3⟩], A := (-13967188685188522110944006238747277720054827160101325582563299819520), i := 0, f := 0, σ := ⟨3, 4, 4, 3⟩ }
theorem ok_o19 : feChk2 cert2 o19 = true := by decide +kernel

noncomputable def o20 : FE := { u := ⟨3, 4, 4, 4⟩, cl := [⟨3, 4, 4, 4⟩, ⟨4, 3, 4, 4⟩, ⟨4, 4, 3, 4⟩], A := (-8204203959789729083642336231758909108973281965181243836022023782400), i := 0, f := 0, σ := ⟨3, 4, 4, 4⟩ }
theorem ok_o20 : feChk2 cert2 o20 = true := by decide +kernel

noncomputable def o21 : FE := { u := ⟨3, 4, 4, 5⟩, cl := [⟨3, 4, 4, 5⟩, ⟨4, 3, 4, 5⟩, ⟨4, 4, 3, 5⟩], A := (-78360455304454601706930777988953699902838993155438479471153879449600), i := 0, f := 0, σ := ⟨3, 4, 4, 5⟩ }
theorem ok_o21 : feChk2 cert2 o21 = true := by decide +kernel

noncomputable def o22 : FE := { u := ⟨3, 4, 5, 2⟩, cl := [⟨3, 4, 5, 2⟩, ⟨3, 5, 4, 2⟩, ⟨4, 3, 5, 2⟩, ⟨4, 5, 3, 2⟩, ⟨5, 3, 4, 2⟩, ⟨5, 4, 3, 2⟩], A := (-44011495850590868884273130052429967175610993746575924288275968163840), i := 0, f := 0, σ := ⟨3, 4, 5, 2⟩ }
theorem ok_o22 : feChk2 cert2 o22 = true := by decide +kernel

noncomputable def o23 : FE := { u := ⟨3, 4, 5, 3⟩, cl := [⟨3, 4, 5, 3⟩, ⟨3, 5, 4, 3⟩, ⟨4, 3, 5, 3⟩, ⟨4, 5, 3, 3⟩, ⟨5, 3, 4, 3⟩, ⟨5, 4, 3, 3⟩], A := (-5952828976378058550419544006084326856494081688382439665203350077440), i := 0, f := 0, σ := ⟨3, 4, 5, 3⟩ }
theorem ok_o23 : feChk2 cert2 o23 = true := by decide +kernel

noncomputable def E2 : List FE := [o16, o17, o18, o19, o20, o21, o22, o23]

theorem ok_E2 : E2.all (feChk2 cert2) = true := by
  simp only [E2, List.all_cons, List.all_nil, ok_o16, ok_o17, ok_o18, ok_o19, ok_o20, ok_o21, ok_o22, ok_o23, Bool.and_true]

end TripleSum.A22
