import WeightBound.A28.Rows
/-! Orbit values, chunk 5 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o40 : FE := { u := ⟨4, 5, 8, 6⟩, cl := [⟨4, 5, 8, 6⟩, ⟨4, 8, 5, 6⟩, ⟨5, 4, 8, 6⟩, ⟨5, 8, 4, 6⟩, ⟨8, 4, 5, 6⟩, ⟨8, 5, 4, 6⟩], A := (-624071839717520404810948817966713910767706693336838249936150439376216233051422720000), i := 0, f := 0, σ := ⟨4, 5, 8, 6⟩ }
theorem ok_o40 : feChk2 cert2 o40 = true := by decide +kernel

noncomputable def o41 : FE := { u := ⟨4, 5, 9, 5⟩, cl := [⟨4, 5, 9, 5⟩, ⟨4, 9, 5, 5⟩, ⟨5, 4, 9, 5⟩, ⟨5, 9, 4, 5⟩, ⟨9, 4, 5, 5⟩, ⟨9, 5, 4, 5⟩], A := (-1941142512125190559180877123146238691961441353264501229601034058455740262918389760000), i := 0, f := 0, σ := ⟨4, 5, 9, 5⟩ }
theorem ok_o41 : feChk2 cert2 o41 = true := by decide +kernel

noncomputable def o42 : FE := { u := ⟨4, 6, 6, 4⟩, cl := [⟨4, 6, 6, 4⟩, ⟨6, 4, 6, 4⟩, ⟨6, 6, 4, 4⟩], A := (-4355090231654926861693218042914944381216421830010153028812329925472843886174509465600), i := 0, f := 0, σ := ⟨4, 6, 6, 4⟩ }
theorem ok_o42 : feChk2 cert2 o42 = true := by decide +kernel

noncomputable def o43 : FE := { u := ⟨4, 6, 6, 5⟩, cl := [⟨4, 6, 6, 5⟩, ⟨6, 4, 6, 5⟩, ⟨6, 6, 4, 5⟩], A := (-91579020183288007668019109835987199019016750038185362720139038932154740216168448000), i := 0, f := 0, σ := ⟨4, 6, 6, 5⟩ }
theorem ok_o43 : feChk2 cert2 o43 = true := by decide +kernel

noncomputable def o44 : FE := { u := ⟨4, 6, 6, 6⟩, cl := [⟨4, 6, 6, 6⟩, ⟨6, 4, 6, 6⟩, ⟨6, 6, 4, 6⟩], A := (-29038585516156010997577977313303585652210590896242593088497186211499463953245798400), i := 0, f := 0, σ := ⟨4, 6, 6, 6⟩ }
theorem ok_o44 : feChk2 cert2 o44 = true := by decide +kernel

noncomputable def o45 : FE := { u := ⟨4, 6, 6, 7⟩, cl := [⟨4, 6, 6, 7⟩, ⟨6, 4, 6, 7⟩, ⟨6, 6, 4, 7⟩], A := (-91579282523889664369740331428775003911984592919898787537098856703839426163245056000), i := 0, f := 0, σ := ⟨4, 6, 6, 7⟩ }
theorem ok_o45 : feChk2 cert2 o45 = true := by decide +kernel

noncomputable def o46 : FE := { u := ⟨4, 6, 6, 8⟩, cl := [⟨4, 6, 6, 8⟩, ⟨6, 4, 6, 8⟩, ⟨6, 6, 4, 8⟩], A := (-4355199151101734957324061207869717423461846905877744561674153325853600743575414374400), i := 0, f := 0, σ := ⟨4, 6, 6, 8⟩ }
theorem ok_o46 : feChk2 cert2 o46 = true := by decide +kernel

noncomputable def o47 : FE := { u := ⟨4, 6, 7, 4⟩, cl := [⟨4, 6, 7, 4⟩, ⟨4, 7, 6, 4⟩, ⟨6, 4, 7, 4⟩, ⟨6, 7, 4, 4⟩, ⟨7, 4, 6, 4⟩, ⟨7, 6, 4, 4⟩], A := (-730223162021113246175661680959206630008504990111222424780041749086905872794255360000), i := 0, f := 0, σ := ⟨4, 6, 7, 4⟩ }
theorem ok_o47 : feChk2 cert2 o47 = true := by decide +kernel

noncomputable def E5 : List FE := [o40, o41, o42, o43, o44, o45, o46, o47]

theorem ok_E5 : E5.all (feChk2 cert2) = true := by
  simp only [E5, List.all_cons, List.all_nil, ok_o40, ok_o41, ok_o42, ok_o43, ok_o44, ok_o45, ok_o46, ok_o47, Bool.and_true]

end TripleSum.A28
