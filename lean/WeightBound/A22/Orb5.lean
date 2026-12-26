import WeightBound.A22.Rows
/-! Orbit values, chunk 5 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o40 : FE := { u := ⟨3, 6, 6, 2⟩, cl := [⟨3, 6, 6, 2⟩, ⟨6, 3, 6, 2⟩, ⟨6, 6, 3, 2⟩], A := (-3093192004958476966691309095517621509269603179664177854930327961600), i := 0, f := 0, σ := ⟨3, 6, 6, 2⟩ }
theorem ok_o40 : feChk2 cert2 o40 = true := by decide +kernel

noncomputable def o41 : FE := { u := ⟨3, 6, 6, 3⟩, cl := [⟨3, 6, 6, 3⟩, ⟨6, 3, 6, 3⟩, ⟨6, 6, 3, 3⟩], A := (-17560217059155558558176333546100554055996779056374470126954694574080), i := 0, f := 0, σ := ⟨3, 6, 6, 3⟩ }
theorem ok_o41 : feChk2 cert2 o41 = true := by decide +kernel

noncomputable def o42 : FE := { u := ⟨3, 6, 7, 0⟩, cl := [⟨3, 6, 7, 0⟩, ⟨3, 7, 6, 0⟩, ⟨6, 3, 7, 0⟩, ⟨6, 7, 3, 0⟩, ⟨7, 3, 6, 0⟩, ⟨7, 6, 3, 0⟩], A := (-127807097183058565087646330722653054185518366569600191855939970662400), i := 0, f := 0, σ := ⟨3, 6, 7, 0⟩ }
theorem ok_o42 : feChk2 cert2 o42 = true := by decide +kernel

noncomputable def o43 : FE := { u := ⟨3, 6, 7, 1⟩, cl := [⟨3, 6, 7, 1⟩, ⟨3, 7, 6, 1⟩, ⟨6, 3, 7, 1⟩, ⟨6, 7, 3, 1⟩, ⟨7, 3, 6, 1⟩, ⟨7, 6, 3, 1⟩], A := (-8220518209556661597684774689437829927250156748003660483258220544000), i := 0, f := 0, σ := ⟨3, 6, 7, 1⟩ }
theorem ok_o43 : feChk2 cert2 o43 = true := by decide +kernel

noncomputable def o44 : FE := { u := ⟨3, 6, 7, 2⟩, cl := [⟨3, 6, 7, 2⟩, ⟨3, 7, 6, 2⟩, ⟨6, 3, 7, 2⟩, ⟨6, 7, 3, 2⟩, ⟨7, 3, 6, 2⟩, ⟨7, 6, 3, 2⟩], A := (-12057790012044401943164915457551555344041412266212529604015423488000), i := 0, f := 0, σ := ⟨3, 6, 7, 2⟩ }
theorem ok_o44 : feChk2 cert2 o44 = true := by decide +kernel

noncomputable def o45 : FE := { u := ⟨3, 6, 8, 0⟩, cl := [⟨3, 6, 8, 0⟩, ⟨3, 8, 6, 0⟩, ⟨6, 3, 8, 0⟩, ⟨6, 8, 3, 0⟩, ⟨8, 3, 6, 0⟩, ⟨8, 6, 3, 0⟩], A := (-110445503140874289263348748091799583227040544364703876095158517760000), i := 0, f := 0, σ := ⟨3, 6, 8, 0⟩ }
theorem ok_o45 : feChk2 cert2 o45 = true := by decide +kernel

noncomputable def o46 : FE := { u := ⟨3, 6, 8, 1⟩, cl := [⟨3, 6, 8, 1⟩, ⟨3, 8, 6, 1⟩, ⟨6, 3, 8, 1⟩, ⟨6, 8, 3, 1⟩, ⟨8, 3, 6, 1⟩, ⟨8, 6, 3, 1⟩], A := (-25176063543476052643425337178895879653954073186435069102588218572800), i := 0, f := 0, σ := ⟨3, 6, 8, 1⟩ }
theorem ok_o46 : feChk2 cert2 o46 = true := by decide +kernel

noncomputable def o47 : FE := { u := ⟨3, 6, 9, 0⟩, cl := [⟨3, 6, 9, 0⟩, ⟨3, 9, 6, 0⟩, ⟨6, 3, 9, 0⟩, ⟨6, 9, 3, 0⟩, ⟨9, 3, 6, 0⟩, ⟨9, 6, 3, 0⟩], A := (-310318062225824839459234490433847035022773544931460004482470274662400), i := 0, f := 0, σ := ⟨3, 6, 9, 0⟩ }
theorem ok_o47 : feChk2 cert2 o47 = true := by decide +kernel

noncomputable def E5 : List FE := [o40, o41, o42, o43, o44, o45, o46, o47]

theorem ok_E5 : E5.all (feChk2 cert2) = true := by
  simp only [E5, List.all_cons, List.all_nil, ok_o40, ok_o41, ok_o42, ok_o43, ok_o44, ok_o45, ok_o46, ok_o47, Bool.and_true]

end TripleSum.A22
