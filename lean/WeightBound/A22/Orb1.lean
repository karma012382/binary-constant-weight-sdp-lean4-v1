import WeightBound.A22.Rows
/-! Orbit values, chunk 1 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o8 : FE := { u := ⟨3, 3, 3, 3⟩, cl := [⟨3, 3, 3, 3⟩], A := (-216978933427806775918430361615900810701942386935681285593918708121600), i := 0, f := 0, σ := ⟨3, 3, 3, 3⟩ }
theorem ok_o8 : feChk2 cert2 o8 = true := by decide +kernel

noncomputable def o9 : FE := { u := ⟨3, 3, 3, 4⟩, cl := [⟨3, 3, 3, 4⟩], A := (-19648637313061168318856706978219902135487366143268079427999005409280), i := 0, f := 0, σ := ⟨3, 3, 3, 4⟩ }
theorem ok_o9 : feChk2 cert2 o9 = true := by decide +kernel

noncomputable def o10 : FE := { u := ⟨3, 3, 3, 5⟩, cl := [⟨3, 3, 3, 5⟩], A := (-18052011951353669888400035337206830657116263592041185058748786278400), i := 0, f := 0, σ := ⟨3, 3, 3, 5⟩ }
theorem ok_o10 : feChk2 cert2 o10 = true := by decide +kernel

noncomputable def o11 : FE := { u := ⟨3, 3, 3, 6⟩, cl := [⟨3, 3, 3, 6⟩], A := (-121323179951125386634506756196399593878625111901752654209002084761600), i := 0, f := 0, σ := ⟨3, 3, 3, 6⟩ }
theorem ok_o11 : feChk2 cert2 o11 = true := by decide +kernel

noncomputable def o12 : FE := { u := ⟨3, 3, 4, 3⟩, cl := [⟨3, 3, 4, 3⟩, ⟨3, 4, 3, 3⟩, ⟨4, 3, 3, 3⟩], A := (-136059023433820761672262855695203618554590423209052009576407110778880), i := 0, f := 0, σ := ⟨3, 3, 4, 3⟩ }
theorem ok_o12 : feChk2 cert2 o12 = true := by decide +kernel

noncomputable def o13 : FE := { u := ⟨3, 3, 4, 4⟩, cl := [⟨3, 3, 4, 4⟩, ⟨3, 4, 3, 4⟩, ⟨4, 3, 3, 4⟩], A := (-12637341076351305293747730500554911790318469203505254370484431093760), i := 0, f := 0, σ := ⟨3, 3, 4, 4⟩ }
theorem ok_o13 : feChk2 cert2 o13 = true := by decide +kernel

noncomputable def o14 : FE := { u := ⟨3, 3, 4, 5⟩, cl := [⟨3, 3, 4, 5⟩, ⟨3, 4, 3, 5⟩, ⟨4, 3, 3, 5⟩], A := (-31576944940740756028979859558832534717286829444429632726351059353600), i := 0, f := 0, σ := ⟨3, 3, 4, 5⟩ }
theorem ok_o14 : feChk2 cert2 o14 = true := by decide +kernel

noncomputable def o15 : FE := { u := ⟨3, 3, 5, 3⟩, cl := [⟨3, 3, 5, 3⟩, ⟨3, 5, 3, 3⟩, ⟨5, 3, 3, 3⟩], A := (-14887311372465608659639853006321908388291563958908950875167952732160), i := 0, f := 0, σ := ⟨3, 3, 5, 3⟩ }
theorem ok_o15 : feChk2 cert2 o15 = true := by decide +kernel

noncomputable def E1 : List FE := [o8, o9, o10, o11, o12, o13, o14, o15]

theorem ok_E1 : E1.all (feChk2 cert2) = true := by
  simp only [E1, List.all_cons, List.all_nil, ok_o8, ok_o9, ok_o10, ok_o11, ok_o12, ok_o13, ok_o14, ok_o15, Bool.and_true]

end TripleSum.A22
