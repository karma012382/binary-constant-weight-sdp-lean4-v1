import WeightBound.A22.Rows
/-! Orbit values, chunk 15 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o120 : FE := { u := ⟨5, 5, 8, 0⟩, cl := [⟨5, 5, 8, 0⟩, ⟨5, 8, 5, 0⟩, ⟨8, 5, 5, 0⟩], A := (-5617608191625707942559712800020493641883546469065197196241312677888), i := 0, f := 0, σ := ⟨5, 5, 8, 0⟩ }
theorem ok_o120 : feChk2 cert2 o120 = true := by decide +kernel

noncomputable def o121 : FE := { u := ⟨5, 5, 8, 1⟩, cl := [⟨5, 5, 8, 1⟩, ⟨5, 8, 5, 1⟩, ⟨8, 5, 5, 1⟩], A := (-4481558325842786613857976518312260449083735111922081963819663360000), i := 0, f := 0, σ := ⟨5, 5, 8, 1⟩ }
theorem ok_o121 : feChk2 cert2 o121 = true := by decide +kernel

noncomputable def o122 : FE := { u := ⟨5, 5, 9, 0⟩, cl := [⟨5, 5, 9, 0⟩, ⟨5, 9, 5, 0⟩, ⟨9, 5, 5, 0⟩], A := (-31425201522268450508351971878781287727496016510327394166355945062400), i := 0, f := 0, σ := ⟨5, 5, 9, 0⟩ }
theorem ok_o122 : feChk2 cert2 o122 = true := by decide +kernel

noncomputable def o123 : FE := { u := ⟨5, 6, 6, 0⟩, cl := [⟨5, 6, 6, 0⟩, ⟨6, 5, 6, 0⟩, ⟨6, 6, 5, 0⟩], A := (-1848569401044042112984885137864064857617463826657284619294369382400), i := 0, f := 0, σ := ⟨5, 6, 6, 0⟩ }
theorem ok_o123 : feChk2 cert2 o123 = true := by decide +kernel

noncomputable def o124 : FE := { u := ⟨5, 6, 6, 1⟩, cl := [⟨5, 6, 6, 1⟩, ⟨6, 5, 6, 1⟩, ⟨6, 6, 5, 1⟩], A := (-649122689085819362771923385427295133886093622523850737975606378496), i := 0, f := 0, σ := ⟨5, 6, 6, 1⟩ }
theorem ok_o124 : feChk2 cert2 o124 = true := by decide +kernel

noncomputable def o125 : FE := { u := ⟨5, 6, 6, 2⟩, cl := [⟨5, 6, 6, 2⟩, ⟨6, 5, 6, 2⟩, ⟨6, 6, 5, 2⟩], A := (-1667232785286275025408041381474533183958522703383713912891291729920), i := 0, f := 0, σ := ⟨5, 6, 6, 2⟩ }
theorem ok_o125 : feChk2 cert2 o125 = true := by decide +kernel

noncomputable def o126 : FE := { u := ⟨5, 6, 6, 3⟩, cl := [⟨5, 6, 6, 3⟩, ⟨6, 5, 6, 3⟩, ⟨6, 6, 5, 3⟩], A := (-88795874579806343222233612903995087869499465631075280172104024064000), i := 0, f := 0, σ := ⟨5, 6, 6, 3⟩ }
theorem ok_o126 : feChk2 cert2 o126 = true := by decide +kernel

noncomputable def o127 : FE := { u := ⟨5, 6, 7, 0⟩, cl := [⟨5, 6, 7, 0⟩, ⟨5, 7, 6, 0⟩, ⟨6, 5, 7, 0⟩, ⟨6, 7, 5, 0⟩, ⟨7, 5, 6, 0⟩, ⟨7, 6, 5, 0⟩], A := (-1586435492136497872605210607485133625564008604220387680371750207488), i := 0, f := 0, σ := ⟨5, 6, 7, 0⟩ }
theorem ok_o127 : feChk2 cert2 o127 = true := by decide +kernel

noncomputable def E15 : List FE := [o120, o121, o122, o123, o124, o125, o126, o127]

theorem ok_E15 : E15.all (feChk2 cert2) = true := by
  simp only [E15, List.all_cons, List.all_nil, ok_o120, ok_o121, ok_o122, ok_o123, ok_o124, ok_o125, ok_o126, ok_o127, Bool.and_true]

end TripleSum.A22
