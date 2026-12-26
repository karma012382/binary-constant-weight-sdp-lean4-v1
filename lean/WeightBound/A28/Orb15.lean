import WeightBound.A28.Rows
/-! Orbit values, chunk 15 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o120 : FE := { u := ⟨4, 11, 12, 0⟩, cl := [⟨4, 11, 12, 0⟩, ⟨4, 12, 11, 0⟩, ⟨11, 4, 12, 0⟩, ⟨11, 12, 4, 0⟩, ⟨12, 4, 11, 0⟩, ⟨12, 11, 4, 0⟩], A := (-639572290936768155273060104450137995148838750495693245082227095155860790485161345024000), i := 0, f := 0, σ := ⟨4, 11, 12, 0⟩ }
theorem ok_o120 : feChk2 cert2 o120 = true := by decide +kernel

noncomputable def o121 : FE := { u := ⟨4, 11, 12, 1⟩, cl := [⟨4, 11, 12, 1⟩, ⟨4, 12, 11, 1⟩, ⟨11, 4, 12, 1⟩, ⟨11, 12, 4, 1⟩, ⟨12, 4, 11, 1⟩, ⟨12, 11, 4, 1⟩], A := (-639545777978417474910198910731870830943865946700295620831577722227220756365744013312000), i := 0, f := 0, σ := ⟨4, 11, 12, 1⟩ }
theorem ok_o121 : feChk2 cert2 o121 = true := by decide +kernel

noncomputable def o122 : FE := { u := ⟨4, 11, 13, 0⟩, cl := [⟨4, 11, 13, 0⟩, ⟨4, 13, 11, 0⟩, ⟨11, 4, 13, 0⟩, ⟨11, 13, 4, 0⟩, ⟨13, 4, 11, 0⟩, ⟨13, 11, 4, 0⟩], A := (-7559071246107121435421546688009128523792686141128200169387355531318458962299416655953920000), i := 0, f := 0, σ := ⟨4, 11, 13, 0⟩ }
theorem ok_o122 : feChk2 cert2 o122 = true := by decide +kernel

noncomputable def o123 : FE := { u := ⟨4, 12, 12, 0⟩, cl := [⟨4, 12, 12, 0⟩, ⟨12, 4, 12, 0⟩, ⟨12, 12, 4, 0⟩], A := (-8498645612265000111413771857507071597842739503129143110824437688522045949047451156480000), i := 0, f := 0, σ := ⟨4, 12, 12, 0⟩ }
theorem ok_o123 : feChk2 cert2 o123 = true := by decide +kernel

noncomputable def o124 : FE := { u := ⟨5, 5, 5, 4⟩, cl := [⟨5, 5, 5, 4⟩], A := (-178819583561974470007852298899868121269949555781603172914831837783070243946202398720000), i := 0, f := 0, σ := ⟨5, 5, 5, 4⟩ }
theorem ok_o124 : feChk2 cert2 o124 = true := by decide +kernel

noncomputable def o125 : FE := { u := ⟨5, 5, 5, 5⟩, cl := [⟨5, 5, 5, 5⟩], A := (-17078756035013025222899882740502687347139027404019350728420119091166504919683301376000), i := 0, f := 0, σ := ⟨5, 5, 5, 5⟩ }
theorem ok_o125 : feChk2 cert2 o125 = true := by decide +kernel

noncomputable def o126 : FE := { u := ⟨5, 5, 5, 6⟩, cl := [⟨5, 5, 5, 6⟩], A := (-577060282896039614454296043052794994171160600491011014478320941753315571439501312000), i := 0, f := 0, σ := ⟨5, 5, 5, 6⟩ }
theorem ok_o126 : feChk2 cert2 o126 = true := by decide +kernel

noncomputable def o127 : FE := { u := ⟨5, 5, 5, 7⟩, cl := [⟨5, 5, 5, 7⟩], A := (-577024839703117624725333542434543748066840696824368401822750418967007860135192166400), i := 0, f := 0, σ := ⟨5, 5, 5, 7⟩ }
theorem ok_o127 : feChk2 cert2 o127 = true := by decide +kernel

noncomputable def E15 : List FE := [o120, o121, o122, o123, o124, o125, o126, o127]

theorem ok_E15 : E15.all (feChk2 cert2) = true := by
  simp only [E15, List.all_cons, List.all_nil, ok_o120, ok_o121, ok_o122, ok_o123, ok_o124, ok_o125, ok_o126, ok_o127, Bool.and_true]

end TripleSum.A28
