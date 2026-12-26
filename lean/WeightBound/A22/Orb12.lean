import WeightBound.A22.Rows
/-! Orbit values, chunk 12 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o96 : FE := { u := ⟨4, 6, 8, 1⟩, cl := [⟨4, 6, 8, 1⟩, ⟨4, 8, 6, 1⟩, ⟨6, 4, 8, 1⟩, ⟨6, 8, 4, 1⟩, ⟨8, 4, 6, 1⟩, ⟨8, 6, 4, 1⟩], A := (-15643767486485379655765209107238061912672969807765934319654729154560), i := 0, f := 0, σ := ⟨4, 6, 8, 1⟩ }
theorem ok_o96 : feChk2 cert2 o96 = true := by decide +kernel

noncomputable def o97 : FE := { u := ⟨4, 6, 9, 0⟩, cl := [⟨4, 6, 9, 0⟩, ⟨4, 9, 6, 0⟩, ⟨6, 4, 9, 0⟩, ⟨6, 9, 4, 0⟩, ⟨9, 4, 6, 0⟩, ⟨9, 6, 4, 0⟩], A := (-98734234624506391944778828405565296864098119748573928065867133747200), i := 0, f := 0, σ := ⟨4, 6, 9, 0⟩ }
theorem ok_o97 : feChk2 cert2 o97 = true := by decide +kernel

noncomputable def o98 : FE := { u := ⟨4, 7, 7, 0⟩, cl := [⟨4, 7, 7, 0⟩, ⟨7, 4, 7, 0⟩, ⟨7, 7, 4, 0⟩], A := (-5060383190755295220611564232080238556120298777956390965792158515200), i := 0, f := 0, σ := ⟨4, 7, 7, 0⟩ }
theorem ok_o98 : feChk2 cert2 o98 = true := by decide +kernel

noncomputable def o99 : FE := { u := ⟨4, 7, 7, 1⟩, cl := [⟨4, 7, 7, 1⟩, ⟨7, 4, 7, 1⟩, ⟨7, 7, 4, 1⟩], A := (-4762279610997548502512773621258594275746677839132712201525049425920), i := 0, f := 0, σ := ⟨4, 7, 7, 1⟩ }
theorem ok_o99 : feChk2 cert2 o99 = true := by decide +kernel

noncomputable def o100 : FE := { u := ⟨4, 7, 7, 2⟩, cl := [⟨4, 7, 7, 2⟩, ⟨7, 4, 7, 2⟩, ⟨7, 7, 4, 2⟩], A := (-79940264000455934315219649440104431207216053191942415345976826920960), i := 0, f := 0, σ := ⟨4, 7, 7, 2⟩ }
theorem ok_o100 : feChk2 cert2 o100 = true := by decide +kernel

noncomputable def o101 : FE := { u := ⟨4, 7, 8, 0⟩, cl := [⟨4, 7, 8, 0⟩, ⟨4, 8, 7, 0⟩, ⟨7, 4, 8, 0⟩, ⟨7, 8, 4, 0⟩, ⟨8, 4, 7, 0⟩, ⟨8, 7, 4, 0⟩], A := (-17356712605285570652875911337350400209926602235258752533193870540800), i := 0, f := 0, σ := ⟨4, 7, 8, 0⟩ }
theorem ok_o101 : feChk2 cert2 o101 = true := by decide +kernel

noncomputable def o102 : FE := { u := ⟨4, 7, 8, 1⟩, cl := [⟨4, 7, 8, 1⟩, ⟨4, 8, 7, 1⟩, ⟨7, 4, 8, 1⟩, ⟨7, 8, 4, 1⟩, ⟨8, 4, 7, 1⟩, ⟨8, 7, 4, 1⟩], A := (-54662559760765256142918672658059872499431397029707429236173155860480), i := 0, f := 0, σ := ⟨4, 7, 8, 1⟩ }
theorem ok_o102 : feChk2 cert2 o102 = true := by decide +kernel

noncomputable def o103 : FE := { u := ⟨4, 7, 9, 0⟩, cl := [⟨4, 7, 9, 0⟩, ⟨4, 9, 7, 0⟩, ⟨7, 4, 9, 0⟩, ⟨7, 9, 4, 0⟩, ⟨9, 4, 7, 0⟩, ⟨9, 7, 4, 0⟩], A := (-146006091817864755887156057324015726512825435043836434489855600230400), i := 0, f := 0, σ := ⟨4, 7, 9, 0⟩ }
theorem ok_o103 : feChk2 cert2 o103 = true := by decide +kernel

noncomputable def E12 : List FE := [o96, o97, o98, o99, o100, o101, o102, o103]

theorem ok_E12 : E12.all (feChk2 cert2) = true := by
  simp only [E12, List.all_cons, List.all_nil, ok_o96, ok_o97, ok_o98, ok_o99, ok_o100, ok_o101, ok_o102, ok_o103, Bool.and_true]

end TripleSum.A22
