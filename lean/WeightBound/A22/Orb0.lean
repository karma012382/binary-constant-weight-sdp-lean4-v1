import WeightBound.A22.Rows
/-! Orbit values, chunk 0 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o0 : FE := { u := ⟨0, 0, 0, 9⟩, cl := [⟨0, 0, 0, 9⟩], A := 1136284244003990920725652795496723556024539065784049869899462143286161419796480000, i := 0, f := 1, σ := ⟨0, 0, 0, 9⟩ }
theorem ok_o0 : feChk2 cert2 o0 = true := by decide +kernel

noncomputable def o1 : FE := { u := ⟨0, 3, 3, 6⟩, cl := [⟨0, 3, 3, 6⟩, ⟨3, 0, 3, 6⟩, ⟨3, 3, 0, 6⟩], A := (-309856891964618854493988851937225081076795582950990926526400664570047758336000), i := 3, f := 1, σ := ⟨0, 3, 3, 6⟩ }
theorem ok_o1 : feChk2 cert2 o1 = true := by decide +kernel

noncomputable def o2 : FE := { u := ⟨0, 4, 4, 5⟩, cl := [⟨0, 4, 4, 5⟩, ⟨4, 0, 4, 5⟩, ⟨4, 4, 0, 5⟩], A := (-309856905885434600122779246784531556149012778265223545203665250459233497907200), i := 4, f := 1, σ := ⟨0, 4, 4, 5⟩ }
theorem ok_o2 : feChk2 cert2 o2 = true := by decide +kernel

noncomputable def o3 : FE := { u := ⟨0, 5, 5, 4⟩, cl := [⟨0, 5, 5, 4⟩, ⟨5, 0, 5, 4⟩, ⟨5, 5, 0, 4⟩], A := (-309856910738589172541992397581280896137886047505281643453918225187809001472000), i := 5, f := 1, σ := ⟨0, 5, 5, 4⟩ }
theorem ok_o3 : feChk2 cert2 o3 = true := by decide +kernel

noncomputable def o4 : FE := { u := ⟨0, 6, 6, 3⟩, cl := [⟨0, 6, 6, 3⟩, ⟨6, 0, 6, 3⟩, ⟨6, 6, 0, 3⟩], A := (-309856910851063746256423045037027960612323553211109604859226418104693161984000), i := 6, f := 1, σ := ⟨0, 6, 6, 3⟩ }
theorem ok_o4 : feChk2 cert2 o4 = true := by decide +kernel

noncomputable def o5 : FE := { u := ⟨0, 7, 7, 2⟩, cl := [⟨0, 7, 7, 2⟩, ⟨7, 0, 7, 2⟩, ⟨7, 7, 0, 2⟩], A := (-309856906558975471322260681422258223068931691792512038892400711022132854784000), i := 7, f := 1, σ := ⟨0, 7, 7, 2⟩ }
theorem ok_o5 : feChk2 cert2 o5 = true := by decide +kernel

noncomputable def o6 : FE := { u := ⟨0, 8, 8, 1⟩, cl := [⟨0, 8, 8, 1⟩, ⟨8, 0, 8, 1⟩, ⟨8, 8, 0, 1⟩], A := (-309856885208655718690649868909315186000735971534320375216804830716331294720000), i := 8, f := 1, σ := ⟨0, 8, 8, 1⟩ }
theorem ok_o6 : feChk2 cert2 o6 = true := by decide +kernel

noncomputable def o7 : FE := { u := ⟨0, 9, 9, 0⟩, cl := [⟨0, 9, 9, 0⟩, ⟨9, 0, 9, 0⟩, ⟨9, 9, 0, 0⟩], A := (-309856768604696049846394467309258205508230273187722814333845225845301444608000), i := 9, f := 1, σ := ⟨0, 9, 9, 0⟩ }
theorem ok_o7 : feChk2 cert2 o7 = true := by decide +kernel

noncomputable def E0 : List FE := [o0, o1, o2, o3, o4, o5, o6, o7]

theorem ok_E0 : E0.all (feChk2 cert2) = true := by
  simp only [E0, List.all_cons, List.all_nil, ok_o0, ok_o1, ok_o2, ok_o3, ok_o4, ok_o5, ok_o6, ok_o7, Bool.and_true]

end TripleSum.A22
