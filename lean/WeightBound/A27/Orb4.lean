import WeightBound.A27.Rows
/-! Orbit values, chunk 4 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o32 : FE := { u := ⟨4, 5, 6, 5⟩, cl := [⟨4, 5, 6, 5⟩, ⟨4, 6, 5, 5⟩, ⟨5, 4, 6, 5⟩, ⟨5, 6, 4, 5⟩, ⟨6, 4, 5, 5⟩, ⟨6, 5, 4, 5⟩], A := (-133392815151372663206370365471824281600), i := 0, f := 0, σ := ⟨4, 5, 6, 5⟩ }
theorem ok_o32 : feChk cert o32 = true := by decide +kernel

noncomputable def o33 : FE := { u := ⟨4, 5, 6, 6⟩, cl := [⟨4, 5, 6, 6⟩, ⟨4, 6, 5, 6⟩, ⟨5, 4, 6, 6⟩, ⟨5, 6, 4, 6⟩, ⟨6, 4, 5, 6⟩, ⟨6, 5, 4, 6⟩], A := (-14336890952059815663417413549420445696000), i := 0, f := 0, σ := ⟨4, 5, 6, 6⟩ }
theorem ok_o33 : feChk cert o33 = true := by decide +kernel

noncomputable def o34 : FE := { u := ⟨4, 5, 7, 3⟩, cl := [⟨4, 5, 7, 3⟩, ⟨4, 7, 5, 3⟩, ⟨5, 4, 7, 3⟩, ⟨5, 7, 4, 3⟩, ⟨7, 4, 5, 3⟩, ⟨7, 5, 4, 3⟩], A := (-10927705951017840114626432131082590617600), i := 0, f := 0, σ := ⟨4, 5, 7, 3⟩ }
theorem ok_o34 : feChk cert o34 = true := by decide +kernel

noncomputable def o35 : FE := { u := ⟨4, 5, 7, 4⟩, cl := [⟨4, 5, 7, 4⟩, ⟨4, 7, 5, 4⟩, ⟨5, 4, 7, 4⟩, ⟨5, 7, 4, 4⟩, ⟨7, 4, 5, 4⟩, ⟨7, 5, 4, 4⟩], A := 200837071503341224718719312157736960000, i := 7, f := 49000, σ := ⟨7, 4, 5, 4⟩ }
theorem ok_o35 : feChk cert o35 = true := by decide +kernel

noncomputable def o36 : FE := { u := ⟨4, 5, 7, 5⟩, cl := [⟨4, 5, 7, 5⟩, ⟨4, 7, 5, 5⟩, ⟨5, 4, 7, 5⟩, ⟨5, 7, 4, 5⟩, ⟨7, 4, 5, 5⟩, ⟨7, 5, 4, 5⟩], A := 118415785573254532555641659559247872000, i := 7, f := 20580, σ := ⟨7, 4, 5, 5⟩ }
theorem ok_o36 : feChk cert o36 = true := by decide +kernel

noncomputable def o37 : FE := { u := ⟨4, 5, 8, 3⟩, cl := [⟨4, 5, 8, 3⟩, ⟨4, 8, 5, 3⟩, ⟨5, 4, 8, 3⟩, ⟨5, 8, 4, 3⟩, ⟨8, 4, 5, 3⟩, ⟨8, 5, 4, 3⟩], A := (-11763122376499532171820737019717982617600), i := 0, f := 0, σ := ⟨4, 5, 8, 3⟩ }
theorem ok_o37 : feChk cert o37 = true := by decide +kernel

noncomputable def o38 : FE := { u := ⟨4, 5, 8, 4⟩, cl := [⟨4, 5, 8, 4⟩, ⟨4, 8, 5, 4⟩, ⟨5, 4, 8, 4⟩, ⟨5, 8, 4, 4⟩, ⟨8, 4, 5, 4⟩, ⟨8, 5, 4, 4⟩], A := (-5114586355052139273363113969735801241600), i := 0, f := 0, σ := ⟨4, 5, 8, 4⟩ }
theorem ok_o38 : feChk cert o38 = true := by decide +kernel

noncomputable def o39 : FE := { u := ⟨4, 5, 9, 3⟩, cl := [⟨4, 5, 9, 3⟩, ⟨4, 9, 5, 3⟩, ⟨5, 4, 9, 3⟩, ⟨5, 9, 4, 3⟩, ⟨9, 4, 5, 3⟩, ⟨9, 5, 4, 3⟩], A := (-45696105606727636664056491329439399936000), i := 0, f := 0, σ := ⟨4, 5, 9, 3⟩ }
theorem ok_o39 : feChk cert o39 = true := by decide +kernel

noncomputable def E4 : List FE := [o32, o33, o34, o35, o36, o37, o38, o39]

theorem ok_E4 : E4.all (feChk cert) = true := by
  simp only [E4, List.all_cons, List.all_nil, ok_o32, ok_o33, ok_o34, ok_o35, ok_o36, ok_o37, ok_o38, ok_o39, Bool.and_true]

end TripleSum.A27
