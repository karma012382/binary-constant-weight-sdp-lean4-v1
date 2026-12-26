import WeightBound.A28.Rows
/-! Orbit values, chunk 34 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o272 : FE := { u := ⟨6, 7, 7, 3⟩, cl := [⟨6, 7, 7, 3⟩, ⟨7, 6, 7, 3⟩, ⟨7, 7, 6, 3⟩], A := (-23275921520419978536639684075495518344598434316233693507476744405424024774193971200), i := 0, f := 0, σ := ⟨6, 7, 7, 3⟩ }
theorem ok_o272 : feChk2 cert2 o272 = true := by decide +kernel

noncomputable def o273 : FE := { u := ⟨6, 7, 7, 4⟩, cl := [⟨6, 7, 7, 4⟩, ⟨7, 6, 7, 4⟩, ⟨7, 7, 6, 4⟩], A := (-8273853056054930354927869542859223140561329504773421326577094902958041606540754944), i := 0, f := 0, σ := ⟨6, 7, 7, 4⟩ }
theorem ok_o273 : feChk2 cert2 o273 = true := by decide +kernel

noncomputable def o274 : FE := { u := ⟨6, 7, 7, 5⟩, cl := [⟨6, 7, 7, 5⟩, ⟨7, 6, 7, 5⟩, ⟨7, 7, 6, 5⟩], A := (-23275685482393731015672006972598509415955774924084479678268564112501718217706700800), i := 0, f := 0, σ := ⟨6, 7, 7, 5⟩ }
theorem ok_o274 : feChk2 cert2 o274 = true := by decide +kernel

noncomputable def o275 : FE := { u := ⟨6, 7, 7, 6⟩, cl := [⟨6, 7, 7, 6⟩, ⟨7, 6, 7, 6⟩, ⟨7, 7, 6, 6⟩], A := (-524073771341685289045664618198518584584607279228276757183631976455220890613841920000), i := 0, f := 0, σ := ⟨6, 7, 7, 6⟩ }
theorem ok_o275 : feChk2 cert2 o275 = true := by decide +kernel

noncomputable def o276 : FE := { u := ⟨6, 7, 7, 7⟩, cl := [⟨6, 7, 7, 7⟩, ⟨7, 6, 7, 7⟩, ⟨7, 7, 6, 7⟩], A := (-22986598255019750253348617166303150257501530756554437804786631800478840468341812258406400000), i := 0, f := 0, σ := ⟨6, 7, 7, 7⟩ }
theorem ok_o276 : feChk2 cert2 o276 = true := by decide +kernel

noncomputable def o277 : FE := { u := ⟨6, 7, 8, 1⟩, cl := [⟨6, 7, 8, 1⟩, ⟨6, 8, 7, 1⟩, ⟨7, 6, 8, 1⟩, ⟨7, 8, 6, 1⟩, ⟨8, 6, 7, 1⟩, ⟨8, 7, 6, 1⟩], A := (-11054973101814403282472859078345223533372209283676206979864803158569529926137937920000), i := 0, f := 0, σ := ⟨6, 7, 8, 1⟩ }
theorem ok_o277 : feChk2 cert2 o277 = true := by decide +kernel

noncomputable def o278 : FE := { u := ⟨6, 7, 8, 2⟩, cl := [⟨6, 7, 8, 2⟩, ⟨6, 8, 7, 2⟩, ⟨7, 6, 8, 2⟩, ⟨7, 8, 6, 2⟩, ⟨8, 6, 7, 2⟩, ⟨8, 7, 6, 2⟩], A := (-88353445472199842763168513463359517102637055288773817761704105743532527137587200000), i := 0, f := 0, σ := ⟨6, 7, 8, 2⟩ }
theorem ok_o278 : feChk2 cert2 o278 = true := by decide +kernel

noncomputable def o279 : FE := { u := ⟨6, 7, 8, 3⟩, cl := [⟨6, 7, 8, 3⟩, ⟨6, 8, 7, 3⟩, ⟨7, 6, 8, 3⟩, ⟨7, 8, 6, 3⟩, ⟨8, 6, 7, 3⟩, ⟨8, 7, 6, 3⟩], A := (-10274736961177168687062642911163959466818926079179837566576935854566875051254087680), i := 0, f := 0, σ := ⟨6, 7, 8, 3⟩ }
theorem ok_o279 : feChk2 cert2 o279 = true := by decide +kernel

noncomputable def E34 : List FE := [o272, o273, o274, o275, o276, o277, o278, o279]

theorem ok_E34 : E34.all (feChk2 cert2) = true := by
  simp only [E34, List.all_cons, List.all_nil, ok_o272, ok_o273, ok_o274, ok_o275, ok_o276, ok_o277, ok_o278, ok_o279, Bool.and_true]

end TripleSum.A28
