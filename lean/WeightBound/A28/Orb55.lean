import WeightBound.A28.Rows
/-! Orbit values, chunk 55 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o440 : FE := { u := ⟨9, 9, 9, 0⟩, cl := [⟨9, 9, 9, 0⟩], A := (-359847206813542972391431849777643834453983265696852325760331478413534093245415424000), i := 0, f := 0, σ := ⟨9, 9, 9, 0⟩ }
theorem ok_o440 : feChk2 cert2 o440 = true := by decide +kernel

noncomputable def o441 : FE := { u := ⟨9, 9, 9, 1⟩, cl := [⟨9, 9, 9, 1⟩], A := (-359845882292036044102100216231301423610737633240081165461195822351475046197755904000), i := 0, f := 0, σ := ⟨9, 9, 9, 1⟩ }
theorem ok_o441 : feChk2 cert2 o441 = true := by decide +kernel

noncomputable def o442 : FE := { u := ⟨9, 9, 10, 0⟩, cl := [⟨9, 9, 10, 0⟩, ⟨9, 10, 9, 0⟩, ⟨10, 9, 9, 0⟩], A := (-2199922204182845135762493143605768880392622617858226036710943809911506028504023040000), i := 0, f := 0, σ := ⟨9, 9, 10, 0⟩ }
theorem ok_o442 : feChk2 cert2 o442 = true := by decide +kernel

noncomputable def E55 : List FE := [o440, o441, o442]

theorem ok_E55 : E55.all (feChk2 cert2) = true := by
  simp only [E55, List.all_cons, List.all_nil, ok_o440, ok_o441, ok_o442, Bool.and_true]

end TripleSum.A28
