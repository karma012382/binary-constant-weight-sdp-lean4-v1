import WeightBound.A22.Rows
/-! Orbit values, chunk 16 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o128 : FE := { u := ⟨5, 6, 7, 1⟩, cl := [⟨5, 6, 7, 1⟩, ⟨5, 7, 6, 1⟩, ⟨6, 5, 7, 1⟩, ⟨6, 7, 5, 1⟩, ⟨7, 5, 6, 1⟩, ⟨7, 6, 5, 1⟩], A := (-1347590959840646700341062998603807528545514385560295443502548910080), i := 0, f := 0, σ := ⟨5, 6, 7, 1⟩ }
theorem ok_o128 : feChk2 cert2 o128 = true := by decide +kernel

noncomputable def o129 : FE := { u := ⟨5, 6, 7, 2⟩, cl := [⟨5, 6, 7, 2⟩, ⟨5, 7, 6, 2⟩, ⟨6, 5, 7, 2⟩, ⟨6, 7, 5, 2⟩, ⟨7, 5, 6, 2⟩, ⟨7, 6, 5, 2⟩], A := (-19388834913073723562912570690076570547569935141218880207670214656000), i := 0, f := 0, σ := ⟨5, 6, 7, 2⟩ }
theorem ok_o129 : feChk2 cert2 o129 = true := by decide +kernel

noncomputable def o130 : FE := { u := ⟨5, 6, 8, 0⟩, cl := [⟨5, 6, 8, 0⟩, ⟨5, 8, 6, 0⟩, ⟨6, 5, 8, 0⟩, ⟨6, 8, 5, 0⟩, ⟨8, 5, 6, 0⟩, ⟨8, 6, 5, 0⟩], A := (-5239562256716317133640621367699827406351084684487427069090893660160), i := 0, f := 0, σ := ⟨5, 6, 8, 0⟩ }
theorem ok_o130 : feChk2 cert2 o130 = true := by decide +kernel

noncomputable def o131 : FE := { u := ⟨5, 6, 8, 1⟩, cl := [⟨5, 6, 8, 1⟩, ⟨5, 8, 6, 1⟩, ⟨6, 5, 8, 1⟩, ⟨6, 8, 5, 1⟩, ⟨8, 5, 6, 1⟩, ⟨8, 6, 5, 1⟩], A := (-14350516261828141625150618544257666926640894131407150951522788966400), i := 0, f := 0, σ := ⟨5, 6, 8, 1⟩ }
theorem ok_o131 : feChk2 cert2 o131 = true := by decide +kernel

noncomputable def o132 : FE := { u := ⟨5, 6, 9, 0⟩, cl := [⟨5, 6, 9, 0⟩, ⟨5, 9, 6, 0⟩, ⟨6, 5, 9, 0⟩, ⟨6, 9, 5, 0⟩, ⟨9, 5, 6, 0⟩, ⟨9, 6, 5, 0⟩], A := (-49407982657925884277940451607740435890722786989777085678123954995200), i := 0, f := 0, σ := ⟨5, 6, 9, 0⟩ }
theorem ok_o132 : feChk2 cert2 o132 = true := by decide +kernel

noncomputable def o133 : FE := { u := ⟨5, 7, 7, 0⟩, cl := [⟨5, 7, 7, 0⟩, ⟨7, 5, 7, 0⟩, ⟨7, 7, 5, 0⟩], A := (-1306886311771435888083205611292301730804392220687152282578704138240), i := 0, f := 0, σ := ⟨5, 7, 7, 0⟩ }
theorem ok_o133 : feChk2 cert2 o133 = true := by decide +kernel

noncomputable def o134 : FE := { u := ⟨5, 7, 7, 1⟩, cl := [⟨5, 7, 7, 1⟩, ⟨7, 5, 7, 1⟩, ⟨7, 7, 5, 1⟩], A := (-3175522424266527930892414297912305117978753999160842615621439979520), i := 0, f := 0, σ := ⟨5, 7, 7, 1⟩ }
theorem ok_o134 : feChk2 cert2 o134 = true := by decide +kernel

noncomputable def o135 : FE := { u := ⟨5, 7, 7, 2⟩, cl := [⟨5, 7, 7, 2⟩, ⟨7, 5, 7, 2⟩, ⟨7, 7, 5, 2⟩], A := (-197344188218386180065994278271430446771881683970030123670126460928000), i := 0, f := 0, σ := ⟨5, 7, 7, 2⟩ }
theorem ok_o135 : feChk2 cert2 o135 = true := by decide +kernel

noncomputable def E16 : List FE := [o128, o129, o130, o131, o132, o133, o134, o135]

theorem ok_E16 : E16.all (feChk2 cert2) = true := by
  simp only [E16, List.all_cons, List.all_nil, ok_o128, ok_o129, ok_o130, ok_o131, ok_o132, ok_o133, ok_o134, ok_o135, Bool.and_true]

end TripleSum.A22
