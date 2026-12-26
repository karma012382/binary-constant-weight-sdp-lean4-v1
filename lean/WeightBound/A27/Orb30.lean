import WeightBound.A27.Rows
/-! Orbit values, chunk 30 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o240 : FE := { u := ⟨6, 7, 9, 2⟩, cl := [⟨6, 7, 9, 2⟩, ⟨6, 9, 7, 2⟩, ⟨7, 6, 9, 2⟩, ⟨7, 9, 6, 2⟩, ⟨9, 6, 7, 2⟩, ⟨9, 7, 6, 2⟩], A := 48946388105674159722728570610096537600, i := 7, f := 137200, σ := ⟨7, 6, 9, 2⟩ }
theorem ok_o240 : feChk cert o240 = true := by decide +kernel

noncomputable def o241 : FE := { u := ⟨6, 7, 9, 3⟩, cl := [⟨6, 7, 9, 3⟩, ⟨6, 9, 7, 3⟩, ⟨7, 6, 9, 3⟩, ⟨7, 9, 6, 3⟩, ⟨9, 6, 7, 3⟩, ⟨9, 7, 6, 3⟩], A := (-6149538026505829228451177993955862118400), i := 0, f := 0, σ := ⟨6, 7, 9, 3⟩ }
theorem ok_o241 : feChk cert o241 = true := by decide +kernel

noncomputable def o242 : FE := { u := ⟨6, 7, 10, 0⟩, cl := [⟨6, 7, 10, 0⟩, ⟨6, 10, 7, 0⟩, ⟨7, 6, 10, 0⟩, ⟨7, 10, 6, 0⟩, ⟨10, 6, 7, 0⟩, ⟨10, 7, 6, 0⟩], A := (-11687079719611884014893220087891755008000), i := 0, f := 0, σ := ⟨6, 7, 10, 0⟩ }
theorem ok_o242 : feChk cert o242 = true := by decide +kernel

noncomputable def o243 : FE := { u := ⟨6, 7, 10, 1⟩, cl := [⟨6, 7, 10, 1⟩, ⟨6, 10, 7, 1⟩, ⟨7, 6, 10, 1⟩, ⟨7, 10, 6, 1⟩, ⟨10, 6, 7, 1⟩, ⟨10, 7, 6, 1⟩], A := (-572619554613254569350242269233414144000), i := 0, f := 0, σ := ⟨6, 7, 10, 1⟩ }
theorem ok_o243 : feChk cert o243 = true := by decide +kernel

noncomputable def o244 : FE := { u := ⟨6, 7, 10, 2⟩, cl := [⟨6, 7, 10, 2⟩, ⟨6, 10, 7, 2⟩, ⟨7, 6, 10, 2⟩, ⟨7, 10, 6, 2⟩, ⟨10, 6, 7, 2⟩, ⟨10, 7, 6, 2⟩], A := (-1165997453056468474156706924964347904000), i := 0, f := 0, σ := ⟨6, 7, 10, 2⟩ }
theorem ok_o244 : feChk cert o244 = true := by decide +kernel

noncomputable def o245 : FE := { u := ⟨6, 7, 11, 0⟩, cl := [⟨6, 7, 11, 0⟩, ⟨6, 11, 7, 0⟩, ⟨7, 6, 11, 0⟩, ⟨7, 11, 6, 0⟩, ⟨11, 6, 7, 0⟩, ⟨11, 7, 6, 0⟩], A := (-1881290952938902327462114770372526080000), i := 0, f := 0, σ := ⟨6, 7, 11, 0⟩ }
theorem ok_o245 : feChk cert o245 = true := by decide +kernel

noncomputable def o246 : FE := { u := ⟨6, 7, 11, 1⟩, cl := [⟨6, 7, 11, 1⟩, ⟨6, 11, 7, 1⟩, ⟨7, 6, 11, 1⟩, ⟨7, 11, 6, 1⟩, ⟨11, 6, 7, 1⟩, ⟨11, 7, 6, 1⟩], A := (-17575625378133836915050435665633214464000), i := 0, f := 0, σ := ⟨6, 7, 11, 1⟩ }
theorem ok_o246 : feChk cert o246 = true := by decide +kernel

noncomputable def o247 : FE := { u := ⟨6, 7, 12, 0⟩, cl := [⟨6, 7, 12, 0⟩, ⟨6, 12, 7, 0⟩, ⟨7, 6, 12, 0⟩, ⟨7, 12, 6, 0⟩, ⟨12, 6, 7, 0⟩, ⟨12, 7, 6, 0⟩], A := (-45447919708345315326722528048459777310720000), i := 0, f := 0, σ := ⟨6, 7, 12, 0⟩ }
theorem ok_o247 : feChk cert o247 = true := by decide +kernel

noncomputable def E30 : List FE := [o240, o241, o242, o243, o244, o245, o246, o247]

theorem ok_E30 : E30.all (feChk cert) = true := by
  simp only [E30, List.all_cons, List.all_nil, ok_o240, ok_o241, ok_o242, ok_o243, ok_o244, ok_o245, ok_o246, ok_o247, Bool.and_true]

end TripleSum.A27
