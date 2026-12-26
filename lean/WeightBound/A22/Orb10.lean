import WeightBound.A22.Rows
/-! Orbit values, chunk 10 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o80 : FE := { u := ⟨4, 5, 6, 2⟩, cl := [⟨4, 5, 6, 2⟩, ⟨4, 6, 5, 2⟩, ⟨5, 4, 6, 2⟩, ⟨5, 6, 4, 2⟩, ⟨6, 4, 5, 2⟩, ⟨6, 5, 4, 2⟩], A := (-1488526656488020723017965865019034998066209369294054208715473551360), i := 0, f := 0, σ := ⟨4, 5, 6, 2⟩ }
theorem ok_o80 : feChk2 cert2 o80 = true := by decide +kernel

noncomputable def o81 : FE := { u := ⟨4, 5, 6, 3⟩, cl := [⟨4, 5, 6, 3⟩, ⟨4, 6, 5, 3⟩, ⟨5, 4, 6, 3⟩, ⟨5, 6, 4, 3⟩, ⟨6, 4, 5, 3⟩, ⟨6, 5, 4, 3⟩], A := (-6697121772038889316313884441295779760048317163093031130780139520000), i := 0, f := 0, σ := ⟨4, 5, 6, 3⟩ }
theorem ok_o81 : feChk2 cert2 o81 = true := by decide +kernel

noncomputable def o82 : FE := { u := ⟨4, 5, 7, 0⟩, cl := [⟨4, 5, 7, 0⟩, ⟨4, 7, 5, 0⟩, ⟨5, 4, 7, 0⟩, ⟨5, 7, 4, 0⟩, ⟨7, 4, 5, 0⟩, ⟨7, 5, 4, 0⟩], A := (-52529233173838951500073176822605994711591229717256180409790837555200), i := 0, f := 0, σ := ⟨4, 5, 7, 0⟩ }
theorem ok_o82 : feChk2 cert2 o82 = true := by decide +kernel

noncomputable def o83 : FE := { u := ⟨4, 5, 7, 1⟩, cl := [⟨4, 5, 7, 1⟩, ⟨4, 7, 5, 1⟩, ⟨5, 4, 7, 1⟩, ⟨5, 7, 4, 1⟩, ⟨7, 4, 5, 1⟩, ⟨7, 5, 4, 1⟩], A := (-2853906793729836688451927949110855080157524889659358382156498862080), i := 0, f := 0, σ := ⟨4, 5, 7, 1⟩ }
theorem ok_o83 : feChk2 cert2 o83 = true := by decide +kernel

noncomputable def o84 : FE := { u := ⟨4, 5, 7, 2⟩, cl := [⟨4, 5, 7, 2⟩, ⟨4, 7, 5, 2⟩, ⟨5, 4, 7, 2⟩, ⟨5, 7, 4, 2⟩, ⟨7, 4, 5, 2⟩, ⟨7, 5, 4, 2⟩], A := (-4094173250730494976636921165102545857393447332830884234002935316480), i := 0, f := 0, σ := ⟨4, 5, 7, 2⟩ }
theorem ok_o84 : feChk2 cert2 o84 = true := by decide +kernel

noncomputable def o85 : FE := { u := ⟨4, 5, 8, 0⟩, cl := [⟨4, 5, 8, 0⟩, ⟨4, 8, 5, 0⟩, ⟨5, 4, 8, 0⟩, ⟨5, 8, 4, 0⟩, ⟨8, 4, 5, 0⟩, ⟨8, 5, 4, 0⟩], A := (-56615128295738595018378096564525066254706551930266965767327475302400), i := 0, f := 0, σ := ⟨4, 5, 8, 0⟩ }
theorem ok_o85 : feChk2 cert2 o85 = true := by decide +kernel

noncomputable def o86 : FE := { u := ⟨4, 5, 8, 1⟩, cl := [⟨4, 5, 8, 1⟩, ⟨4, 8, 5, 1⟩, ⟨5, 4, 8, 1⟩, ⟨5, 8, 4, 1⟩, ⟨8, 4, 5, 1⟩, ⟨8, 5, 4, 1⟩], A := (-11408815276882330418081240404360072380267568730853411502518435840000), i := 0, f := 0, σ := ⟨4, 5, 8, 1⟩ }
theorem ok_o86 : feChk2 cert2 o86 = true := by decide +kernel

noncomputable def o87 : FE := { u := ⟨4, 5, 9, 0⟩, cl := [⟨4, 5, 9, 0⟩, ⟨4, 9, 5, 0⟩, ⟨5, 4, 9, 0⟩, ⟨5, 9, 4, 0⟩, ⟨9, 4, 5, 0⟩, ⟨9, 5, 4, 0⟩], A := (-209890762091328831224953041881285973427169251941330574038365582131200), i := 0, f := 0, σ := ⟨4, 5, 9, 0⟩ }
theorem ok_o87 : feChk2 cert2 o87 = true := by decide +kernel

noncomputable def E10 : List FE := [o80, o81, o82, o83, o84, o85, o86, o87]

theorem ok_E10 : E10.all (feChk2 cert2) = true := by
  simp only [E10, List.all_cons, List.all_nil, ok_o80, ok_o81, ok_o82, ok_o83, ok_o84, ok_o85, ok_o86, ok_o87, Bool.and_true]

end TripleSum.A22
