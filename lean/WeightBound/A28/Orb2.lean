import WeightBound.A28.Rows
/-! Orbit values, chunk 2 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o16 : FE := { u := ⟨4, 4, 4, 10⟩, cl := [⟨4, 4, 4, 10⟩], A := (-1818035036795843892110651884045201226135197424698291851880835424568785435622316703744000), i := 0, f := 0, σ := ⟨4, 4, 4, 10⟩ }
theorem ok_o16 : feChk2 cert2 o16 = true := by decide +kernel

noncomputable def o17 : FE := { u := ⟨4, 4, 5, 6⟩, cl := [⟨4, 4, 5, 6⟩, ⟨4, 5, 4, 6⟩, ⟨5, 4, 4, 6⟩], A := (-9152994421506853654098608544457893346307558816600293400198472123787694262909822566400), i := 0, f := 0, σ := ⟨4, 4, 5, 6⟩ }
theorem ok_o17 : feChk2 cert2 o17 = true := by decide +kernel

noncomputable def o18 : FE := { u := ⟨4, 4, 5, 7⟩, cl := [⟨4, 4, 5, 7⟩, ⟨4, 5, 4, 7⟩, ⟨5, 4, 4, 7⟩], A := (-564128615272234009545591300049062968287381254386545887497568658587869830175313100800), i := 0, f := 0, σ := ⟨4, 4, 5, 7⟩ }
theorem ok_o18 : feChk2 cert2 o18 = true := by decide +kernel

noncomputable def o19 : FE := { u := ⟨4, 4, 5, 8⟩, cl := [⟨4, 4, 5, 8⟩, ⟨4, 5, 4, 8⟩, ⟨5, 4, 4, 8⟩], A := (-564127429972861464372453854886779275522795505031537112916467838781404436534971596800), i := 0, f := 0, σ := ⟨4, 4, 5, 8⟩ }
theorem ok_o19 : feChk2 cert2 o19 = true := by decide +kernel

noncomputable def o20 : FE := { u := ⟨4, 4, 5, 9⟩, cl := [⟨4, 4, 5, 9⟩, ⟨4, 5, 4, 9⟩, ⟨5, 4, 4, 9⟩], A := (-9152670643166705355390775852700164403898807653930424419774685404774105738919070924800), i := 0, f := 0, σ := ⟨4, 4, 5, 9⟩ }
theorem ok_o20 : feChk2 cert2 o20 = true := by decide +kernel

noncomputable def o21 : FE := { u := ⟨4, 4, 6, 6⟩, cl := [⟨4, 4, 6, 6⟩, ⟨4, 6, 4, 6⟩, ⟨6, 4, 4, 6⟩], A := (-557295804490002016184313421709319460941867382040941002083820327512210801618111692800), i := 0, f := 0, σ := ⟨4, 4, 6, 6⟩ }
theorem ok_o21 : feChk2 cert2 o21 = true := by decide +kernel

noncomputable def o22 : FE := { u := ⟨4, 4, 6, 7⟩, cl := [⟨4, 4, 6, 7⟩, ⟨4, 6, 4, 7⟩, ⟨6, 4, 4, 7⟩], A := (-140010457157633096144558595113437668226405044598740806736493020493540895990847897600), i := 0, f := 0, σ := ⟨4, 4, 6, 7⟩ }
theorem ok_o22 : feChk2 cert2 o22 = true := by decide +kernel

noncomputable def o23 : FE := { u := ⟨4, 4, 6, 8⟩, cl := [⟨4, 4, 6, 8⟩, ⟨4, 6, 4, 8⟩, ⟨6, 4, 4, 8⟩], A := (-557294553471272628077227097146118426089525021409063780807787653087051138779525939200), i := 0, f := 0, σ := ⟨4, 4, 6, 8⟩ }
theorem ok_o23 : feChk2 cert2 o23 = true := by decide +kernel

noncomputable def E2 : List FE := [o16, o17, o18, o19, o20, o21, o22, o23]

theorem ok_E2 : E2.all (feChk2 cert2) = true := by
  simp only [E2, List.all_cons, List.all_nil, ok_o16, ok_o17, ok_o18, ok_o19, ok_o20, ok_o21, ok_o22, ok_o23, Bool.and_true]

end TripleSum.A28
