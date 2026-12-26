import WeightBound.A28.Rows
/-! Orbit values, chunk 9 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o72 : FE := { u := ⟨4, 8, 8, 2⟩, cl := [⟨4, 8, 8, 2⟩, ⟨8, 4, 8, 2⟩, ⟨8, 8, 4, 2⟩], A := (-9184889991013873114112187988196199748522389746674329759239142969389595121531905638400), i := 0, f := 0, σ := ⟨4, 8, 8, 2⟩ }
theorem ok_o72 : feChk2 cert2 o72 = true := by decide +kernel

noncomputable def o73 : FE := { u := ⟨4, 8, 8, 3⟩, cl := [⟨4, 8, 8, 3⟩, ⟨8, 4, 8, 3⟩, ⟨8, 8, 4, 3⟩], A := (-140941141229605958222178409048041630272816002516924513576106493674963363237462016000), i := 0, f := 0, σ := ⟨4, 8, 8, 3⟩ }
theorem ok_o73 : feChk2 cert2 o73 = true := by decide +kernel

noncomputable def o74 : FE := { u := ⟨4, 8, 8, 4⟩, cl := [⟨4, 8, 8, 4⟩, ⟨8, 4, 8, 4⟩, ⟨8, 8, 4, 4⟩], A := (-41853676984643203018717614761330463983388787392486587840180109396748649556344832000), i := 0, f := 0, σ := ⟨4, 8, 8, 4⟩ }
theorem ok_o74 : feChk2 cert2 o74 = true := by decide +kernel

noncomputable def o75 : FE := { u := ⟨4, 8, 8, 5⟩, cl := [⟨4, 8, 8, 5⟩, ⟨8, 4, 8, 5⟩, ⟨8, 8, 4, 5⟩], A := (-140941863915528555045274023049982987198514015601054681580229368171522189615431680000), i := 0, f := 0, σ := ⟨4, 8, 8, 5⟩ }
theorem ok_o75 : feChk2 cert2 o75 = true := by decide +kernel

noncomputable def o76 : FE := { u := ⟨4, 8, 8, 6⟩, cl := [⟨4, 8, 8, 6⟩, ⟨8, 4, 8, 6⟩, ⟨8, 8, 4, 6⟩], A := (-9184534600996909217457564751640594088580378092149652145421729405656819940226131558400), i := 0, f := 0, σ := ⟨4, 8, 8, 6⟩ }
theorem ok_o76 : feChk2 cert2 o76 = true := by decide +kernel

noncomputable def o77 : FE := { u := ⟨4, 8, 9, 2⟩, cl := [⟨4, 8, 9, 2⟩, ⟨4, 9, 8, 2⟩, ⟨8, 4, 9, 2⟩, ⟨8, 9, 4, 2⟩, ⟨9, 4, 8, 2⟩, ⟨9, 8, 4, 2⟩], A := (-1292183443707494084626421980924913282357925619252079099227107883071632136090943488000), i := 0, f := 0, σ := ⟨4, 8, 9, 2⟩ }
theorem ok_o77 : feChk2 cert2 o77 = true := by decide +kernel

noncomputable def o78 : FE := { u := ⟨4, 8, 9, 3⟩, cl := [⟨4, 8, 9, 3⟩, ⟨4, 9, 8, 3⟩, ⟨8, 4, 9, 3⟩, ⟨8, 9, 4, 3⟩, ⟨9, 4, 8, 3⟩, ⟨9, 8, 4, 3⟩], A := (-105957459797981428621552202385925555857678660918311444129008865797350130886639616000), i := 0, f := 0, σ := ⟨4, 8, 9, 3⟩ }
theorem ok_o78 : feChk2 cert2 o78 = true := by decide +kernel

noncomputable def o79 : FE := { u := ⟨4, 8, 9, 4⟩, cl := [⟨4, 8, 9, 4⟩, ⟨4, 9, 8, 4⟩, ⟨8, 4, 9, 4⟩, ⟨8, 9, 4, 4⟩, ⟨9, 4, 8, 4⟩, ⟨9, 8, 4, 4⟩], A := (-105957510720775035569566651694876588971284067826692704775557226715123617865977036800), i := 0, f := 0, σ := ⟨4, 8, 9, 4⟩ }
theorem ok_o79 : feChk2 cert2 o79 = true := by decide +kernel

noncomputable def E9 : List FE := [o72, o73, o74, o75, o76, o77, o78, o79]

theorem ok_E9 : E9.all (feChk2 cert2) = true := by
  simp only [E9, List.all_cons, List.all_nil, ok_o72, ok_o73, ok_o74, ok_o75, ok_o76, ok_o77, ok_o78, ok_o79, Bool.and_true]

end TripleSum.A28
