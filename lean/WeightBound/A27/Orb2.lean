import WeightBound.A27.Rows
/-! Orbit values, chunk 2 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o16 : FE := { u := ⟨4, 4, 5, 5⟩, cl := [⟨4, 4, 5, 5⟩, ⟨4, 5, 4, 5⟩, ⟨5, 4, 4, 5⟩], A := (-919857653167535931766971673208055398400), i := 0, f := 0, σ := ⟨4, 4, 5, 5⟩ }
theorem ok_o16 : feChk cert o16 = true := by decide +kernel

noncomputable def o17 : FE := { u := ⟨4, 4, 5, 6⟩, cl := [⟨4, 4, 5, 6⟩, ⟨4, 5, 4, 6⟩, ⟨5, 4, 4, 6⟩], A := (-2466649864199684877411517328751014707200), i := 0, f := 0, σ := ⟨4, 4, 5, 6⟩ }
theorem ok_o17 : feChk cert o17 = true := by decide +kernel

noncomputable def o18 : FE := { u := ⟨4, 4, 5, 7⟩, cl := [⟨4, 4, 5, 7⟩, ⟨4, 5, 4, 7⟩, ⟨5, 4, 4, 7⟩], A := (-73747385640834936145303720297503286886400), i := 0, f := 0, σ := ⟨4, 4, 5, 7⟩ }
theorem ok_o18 : feChk cert o18 = true := by decide +kernel

noncomputable def o19 : FE := { u := ⟨4, 4, 6, 4⟩, cl := [⟨4, 4, 6, 4⟩, ⟨4, 6, 4, 4⟩, ⟨6, 4, 4, 4⟩], A := 711503644430313907685980458736995532800, i := 6, f := 3375, σ := ⟨6, 4, 4, 4⟩ }
theorem ok_o19 : feChk cert o19 = true := by decide +kernel

noncomputable def o20 : FE := { u := ⟨4, 4, 6, 5⟩, cl := [⟨4, 4, 6, 5⟩, ⟨4, 6, 4, 5⟩, ⟨6, 4, 4, 5⟩], A := (-915415292760339705800123401930329292800), i := 0, f := 0, σ := ⟨4, 4, 6, 5⟩ }
theorem ok_o20 : feChk cert o20 = true := by decide +kernel

noncomputable def o21 : FE := { u := ⟨4, 4, 6, 6⟩, cl := [⟨4, 4, 6, 6⟩, ⟨4, 6, 4, 6⟩, ⟨6, 4, 4, 6⟩], A := (-7696734894543616891023544107601703731200), i := 0, f := 0, σ := ⟨4, 4, 6, 6⟩ }
theorem ok_o21 : feChk cert o21 = true := by decide +kernel

noncomputable def o22 : FE := { u := ⟨4, 4, 7, 4⟩, cl := [⟨4, 4, 7, 4⟩, ⟨4, 7, 4, 4⟩, ⟨7, 4, 4, 4⟩], A := (-4598705487912587329812530949876665548800), i := 0, f := 0, σ := ⟨4, 4, 7, 4⟩ }
theorem ok_o22 : feChk cert o22 = true := by decide +kernel

noncomputable def o23 : FE := { u := ⟨4, 4, 7, 5⟩, cl := [⟨4, 4, 7, 5⟩, ⟨4, 7, 4, 5⟩, ⟨7, 4, 4, 5⟩], A := (-11616752786981757827451910310945252966400), i := 0, f := 0, σ := ⟨4, 4, 7, 5⟩ }
theorem ok_o23 : feChk cert o23 = true := by decide +kernel

noncomputable def E2 : List FE := [o16, o17, o18, o19, o20, o21, o22, o23]

theorem ok_E2 : E2.all (feChk cert) = true := by
  simp only [E2, List.all_cons, List.all_nil, ok_o16, ok_o17, ok_o18, ok_o19, ok_o20, ok_o21, ok_o22, ok_o23, Bool.and_true]

end TripleSum.A27
