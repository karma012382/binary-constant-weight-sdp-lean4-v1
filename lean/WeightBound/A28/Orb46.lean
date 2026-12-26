import WeightBound.A28.Rows
/-! Orbit values, chunk 46 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o368 : FE := { u := ⟨7, 7, 9, 5⟩, cl := [⟨7, 7, 9, 5⟩, ⟨7, 9, 7, 5⟩, ⟨9, 7, 7, 5⟩], A := (-9377976706194211247382992792777466780664811235052568043376617934527398733832047317483520000), i := 0, f := 0, σ := ⟨7, 7, 9, 5⟩ }
theorem ok_o368 : feChk2 cert2 o368 = true := by decide +kernel

noncomputable def o369 : FE := { u := ⟨7, 7, 10, 0⟩, cl := [⟨7, 7, 10, 0⟩, ⟨7, 10, 7, 0⟩, ⟨10, 7, 7, 0⟩], A := (-14064842722061435944254252053398337962326544616985706242578227286812427764226850816000), i := 0, f := 0, σ := ⟨7, 7, 10, 0⟩ }
theorem ok_o369 : feChk2 cert2 o369 = true := by decide +kernel

noncomputable def o370 : FE := { u := ⟨7, 7, 10, 1⟩, cl := [⟨7, 7, 10, 1⟩, ⟨7, 10, 7, 1⟩, ⟨10, 7, 7, 1⟩], A := (-308068573445594958790844566275455637767573065241850230981148795508503693998476492800), i := 0, f := 0, σ := ⟨7, 7, 10, 1⟩ }
theorem ok_o370 : feChk2 cert2 o370 = true := by decide +kernel

noncomputable def o371 : FE := { u := ⟨7, 7, 10, 2⟩, cl := [⟨7, 7, 10, 2⟩, ⟨7, 10, 7, 2⟩, ⟨10, 7, 7, 2⟩], A := (-91805921986636373506807694867333140027391005560045371141489657254376370245468160000), i := 0, f := 0, σ := ⟨7, 7, 10, 2⟩ }
theorem ok_o371 : feChk2 cert2 o371 = true := by decide +kernel

noncomputable def o372 : FE := { u := ⟨7, 7, 10, 3⟩, cl := [⟨7, 7, 10, 3⟩, ⟨7, 10, 7, 3⟩, ⟨10, 7, 7, 3⟩], A := (-308076560767539525469993609392542322264417512722723279993462954619077406135785881600), i := 0, f := 0, σ := ⟨7, 7, 10, 3⟩ }
theorem ok_o372 : feChk2 cert2 o372 = true := by decide +kernel

noncomputable def o373 : FE := { u := ⟨7, 7, 10, 4⟩, cl := [⟨7, 7, 10, 4⟩, ⟨7, 10, 7, 4⟩, ⟨10, 7, 7, 4⟩], A := (-14066060891224501314850269897378888216306641521049152708323756898286991827945285222400), i := 0, f := 0, σ := ⟨7, 7, 10, 4⟩ }
theorem ok_o373 : feChk2 cert2 o373 = true := by decide +kernel

noncomputable def o374 : FE := { u := ⟨7, 7, 11, 0⟩, cl := [⟨7, 7, 11, 0⟩, ⟨7, 11, 7, 0⟩, ⟨11, 7, 7, 0⟩], A := (-8306415435679987037655025579902679145378329253593214368791403028079069373676283494400), i := 0, f := 0, σ := ⟨7, 7, 11, 0⟩ }
theorem ok_o374 : feChk2 cert2 o374 = true := by decide +kernel

noncomputable def o375 : FE := { u := ⟨7, 7, 11, 1⟩, cl := [⟨7, 7, 11, 1⟩, ⟨7, 11, 7, 1⟩, ⟨11, 7, 7, 1⟩], A := (-488439892396905428658677345313570563185811965556361138352852977236160144966942720000), i := 0, f := 0, σ := ⟨7, 7, 11, 1⟩ }
theorem ok_o375 : feChk2 cert2 o375 = true := by decide +kernel

noncomputable def E46 : List FE := [o368, o369, o370, o371, o372, o373, o374, o375]

theorem ok_E46 : E46.all (feChk2 cert2) = true := by
  simp only [E46, List.all_cons, List.all_nil, ok_o368, ok_o369, ok_o370, ok_o371, ok_o372, ok_o373, ok_o374, ok_o375, Bool.and_true]

end TripleSum.A28
