import WeightBound.A27.Rows
/-! Orbit values, chunk 34 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o272 : FE := { u := ⟨6, 9, 12, 0⟩, cl := [⟨6, 9, 12, 0⟩, ⟨6, 12, 9, 0⟩, ⟨9, 6, 12, 0⟩, ⟨9, 12, 6, 0⟩, ⟨12, 6, 9, 0⟩, ⟨12, 9, 6, 0⟩], A := (-1782019381765453907940819258709409487912960000), i := 0, f := 0, σ := ⟨6, 9, 12, 0⟩ }
theorem ok_o272 : feChk cert o272 = true := by decide +kernel

noncomputable def o273 : FE := { u := ⟨6, 10, 10, 0⟩, cl := [⟨6, 10, 10, 0⟩, ⟨10, 6, 10, 0⟩, ⟨10, 10, 6, 0⟩], A := (-77745483857385483338139372875137469644800), i := 0, f := 0, σ := ⟨6, 10, 10, 0⟩ }
theorem ok_o273 : feChk cert o273 = true := by decide +kernel

noncomputable def o274 : FE := { u := ⟨6, 10, 10, 1⟩, cl := [⟨6, 10, 10, 1⟩, ⟨10, 6, 10, 1⟩, ⟨10, 10, 6, 1⟩], A := (-448835776469533634173209618242391244800000), i := 0, f := 0, σ := ⟨6, 10, 10, 1⟩ }
theorem ok_o274 : feChk cert o274 = true := by decide +kernel

noncomputable def o275 : FE := { u := ⟨6, 10, 11, 0⟩, cl := [⟨6, 10, 11, 0⟩, ⟨6, 11, 10, 0⟩, ⟨10, 6, 11, 0⟩, ⟨10, 11, 6, 0⟩, ⟨11, 6, 10, 0⟩, ⟨11, 10, 6, 0⟩], A := (-664429794443862760377547319323983347712000), i := 0, f := 0, σ := ⟨6, 10, 11, 0⟩ }
theorem ok_o275 : feChk cert o275 = true := by decide +kernel

noncomputable def o276 : FE := { u := ⟨7, 7, 7, 0⟩, cl := [⟨7, 7, 7, 0⟩], A := (-75958855918828416612053255819121131520000), i := 0, f := 0, σ := ⟨7, 7, 7, 0⟩ }
theorem ok_o276 : feChk cert o276 = true := by decide +kernel

noncomputable def o277 : FE := { u := ⟨7, 7, 7, 1⟩, cl := [⟨7, 7, 7, 1⟩], A := (-2982879523868917470842484782517725429760), i := 0, f := 0, σ := ⟨7, 7, 7, 1⟩ }
theorem ok_o277 : feChk cert o277 = true := by decide +kernel

noncomputable def o278 : FE := { u := ⟨7, 7, 7, 2⟩, cl := [⟨7, 7, 7, 2⟩], A := (-986324164261300857385720665914726154240), i := 0, f := 0, σ := ⟨7, 7, 7, 2⟩ }
theorem ok_o278 : feChk cert o278 = true := by decide +kernel

noncomputable def o279 : FE := { u := ⟨7, 7, 7, 3⟩, cl := [⟨7, 7, 7, 3⟩], A := (-3363224021068956458454102910194155520000), i := 0, f := 0, σ := ⟨7, 7, 7, 3⟩ }
theorem ok_o279 : feChk cert o279 = true := by decide +kernel

noncomputable def E34 : List FE := [o272, o273, o274, o275, o276, o277, o278, o279]

theorem ok_E34 : E34.all (feChk cert) = true := by
  simp only [E34, List.all_cons, List.all_nil, ok_o272, ok_o273, ok_o274, ok_o275, ok_o276, ok_o277, ok_o278, ok_o279, Bool.and_true]

end TripleSum.A27
