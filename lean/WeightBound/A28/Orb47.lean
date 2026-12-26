import WeightBound.A28.Rows
/-! Orbit values, chunk 47 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o376 : FE := { u := ⟨7, 7, 11, 2⟩, cl := [⟨7, 7, 11, 2⟩, ⟨7, 11, 7, 2⟩, ⟨11, 7, 7, 2⟩], A := (-488440626638870798614469208615868104471072960729226280911210299975019796040253440000), i := 0, f := 0, σ := ⟨7, 7, 11, 2⟩ }
theorem ok_o376 : feChk2 cert2 o376 = true := by decide +kernel

noncomputable def o377 : FE := { u := ⟨7, 7, 11, 3⟩, cl := [⟨7, 7, 11, 3⟩, ⟨7, 11, 7, 3⟩, ⟨11, 7, 7, 3⟩], A := (-8306328491967835486797807757359418262992240505367835739749814202981584006015247974400), i := 0, f := 0, σ := ⟨7, 7, 11, 3⟩ }
theorem ok_o377 : feChk2 cert2 o377 = true := by decide +kernel

noncomputable def o378 : FE := { u := ⟨7, 7, 12, 0⟩, cl := [⟨7, 7, 12, 0⟩, ⟨7, 12, 7, 0⟩, ⟨12, 7, 7, 0⟩], A := (-93220652133621581639177794243421388118661473562946199510583201012848648209133731840000), i := 0, f := 0, σ := ⟨7, 7, 12, 0⟩ }
theorem ok_o378 : feChk2 cert2 o378 = true := by decide +kernel

noncomputable def o379 : FE := { u := ⟨7, 7, 12, 1⟩, cl := [⟨7, 7, 12, 1⟩, ⟨7, 12, 7, 1⟩, ⟨12, 7, 7, 1⟩], A := (-21240129053070079509119591728336362693329899057022961383089862714713525499021230080000), i := 0, f := 0, σ := ⟨7, 7, 12, 1⟩ }
theorem ok_o379 : feChk2 cert2 o379 = true := by decide +kernel

noncomputable def o380 : FE := { u := ⟨7, 7, 12, 2⟩, cl := [⟨7, 7, 12, 2⟩, ⟨7, 12, 7, 2⟩, ⟨12, 7, 7, 2⟩], A := (-93210140619641673536015739089419751369761397668147633710074384549045173546301521920000), i := 0, f := 0, σ := ⟨7, 7, 12, 2⟩ }
theorem ok_o380 : feChk2 cert2 o380 = true := by decide +kernel

noncomputable def o381 : FE := { u := ⟨7, 7, 13, 0⟩, cl := [⟨7, 7, 13, 0⟩, ⟨7, 13, 7, 0⟩, ⟨13, 7, 7, 0⟩], A := (-702787399584852147175652205360416437957713694590851739640289284499889084240596261928960000), i := 0, f := 0, σ := ⟨7, 7, 13, 0⟩ }
theorem ok_o381 : feChk2 cert2 o381 = true := by decide +kernel

noncomputable def o382 : FE := { u := ⟨7, 7, 13, 1⟩, cl := [⟨7, 7, 13, 1⟩, ⟨7, 13, 7, 1⟩, ⟨13, 7, 7, 1⟩], A := (-702804490016337893708178582299180662136983537251043584326420782404143567877166690467840000), i := 0, f := 0, σ := ⟨7, 7, 13, 1⟩ }
theorem ok_o382 : feChk2 cert2 o382 = true := by decide +kernel

noncomputable def o383 : FE := { u := ⟨7, 7, 14, 0⟩, cl := [⟨7, 7, 14, 0⟩, ⟨7, 14, 7, 0⟩, ⟨14, 7, 7, 0⟩], A := (-5149737868485407867849311063654344637506815430454599230013944202737514856391165167534080000), i := 0, f := 0, σ := ⟨7, 7, 14, 0⟩ }
theorem ok_o383 : feChk2 cert2 o383 = true := by decide +kernel

noncomputable def E47 : List FE := [o376, o377, o378, o379, o380, o381, o382, o383]

theorem ok_E47 : E47.all (feChk2 cert2) = true := by
  simp only [E47, List.all_cons, List.all_nil, ok_o376, ok_o377, ok_o378, ok_o379, ok_o380, ok_o381, ok_o382, ok_o383, Bool.and_true]

end TripleSum.A28
