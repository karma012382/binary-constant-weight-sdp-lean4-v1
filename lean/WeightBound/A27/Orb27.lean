import WeightBound.A27.Rows
/-! Orbit values, chunk 27 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o216 : FE := { u := ⟨6, 6, 8, 4⟩, cl := [⟨6, 6, 8, 4⟩, ⟨6, 8, 6, 4⟩, ⟨8, 6, 6, 4⟩], A := 12342720956175278389496762031144960000, i := 6, f := 18900, σ := ⟨6, 6, 8, 4⟩ }
theorem ok_o216 : feChk cert o216 = true := by decide +kernel

noncomputable def o217 : FE := { u := ⟨6, 6, 9, 0⟩, cl := [⟨6, 6, 9, 0⟩, ⟨6, 9, 6, 0⟩, ⟨9, 6, 6, 0⟩], A := (-115381581560294963131097770423964663808000), i := 0, f := 0, σ := ⟨6, 6, 9, 0⟩ }
theorem ok_o217 : feChk cert o217 = true := by decide +kernel

noncomputable def o218 : FE := { u := ⟨6, 6, 9, 1⟩, cl := [⟨6, 6, 9, 1⟩, ⟨6, 9, 6, 1⟩, ⟨9, 6, 6, 1⟩], A := (-824323574755546064400684626856640512000), i := 0, f := 0, σ := ⟨6, 6, 9, 1⟩ }
theorem ok_o218 : feChk cert o218 = true := by decide +kernel

noncomputable def o219 : FE := { u := ⟨6, 6, 9, 2⟩, cl := [⟨6, 6, 9, 2⟩, ⟨6, 9, 6, 2⟩, ⟨9, 6, 6, 2⟩], A := (-748196999335343919320050412455723008000), i := 0, f := 0, σ := ⟨6, 6, 9, 2⟩ }
theorem ok_o219 : feChk cert o219 = true := by decide +kernel

noncomputable def o220 : FE := { u := ⟨6, 6, 9, 3⟩, cl := [⟨6, 6, 9, 3⟩, ⟨6, 9, 6, 3⟩, ⟨9, 6, 6, 3⟩], A := (-2282613794303892886028404574405001216000), i := 0, f := 0, σ := ⟨6, 6, 9, 3⟩ }
theorem ok_o220 : feChk cert o220 = true := by decide +kernel

noncomputable def o221 : FE := { u := ⟨6, 6, 10, 0⟩, cl := [⟨6, 6, 10, 0⟩, ⟨6, 10, 6, 0⟩, ⟨10, 6, 6, 0⟩], A := (-47902985294196218576412361729247281152000), i := 0, f := 0, σ := ⟨6, 6, 10, 0⟩ }
theorem ok_o221 : feChk cert o221 = true := by decide +kernel

noncomputable def o222 : FE := { u := ⟨6, 6, 10, 1⟩, cl := [⟨6, 6, 10, 1⟩, ⟨6, 10, 6, 1⟩, ⟨10, 6, 6, 1⟩], A := (-4001618550963989047877234067756810240000), i := 0, f := 0, σ := ⟨6, 6, 10, 1⟩ }
theorem ok_o222 : feChk cert o222 = true := by decide +kernel

noncomputable def o223 : FE := { u := ⟨6, 6, 10, 2⟩, cl := [⟨6, 6, 10, 2⟩, ⟨6, 10, 6, 2⟩, ⟨10, 6, 6, 2⟩], A := (-11315692966738818382243222706454528000000), i := 0, f := 0, σ := ⟨6, 6, 10, 2⟩ }
theorem ok_o223 : feChk cert o223 = true := by decide +kernel

noncomputable def E27 : List FE := [o216, o217, o218, o219, o220, o221, o222, o223]

theorem ok_E27 : E27.all (feChk cert) = true := by
  simp only [E27, List.all_cons, List.all_nil, ok_o216, ok_o217, ok_o218, ok_o219, ok_o220, ok_o221, ok_o222, ok_o223, Bool.and_true]

end TripleSum.A27
