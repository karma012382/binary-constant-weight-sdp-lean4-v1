import WeightBound.A28.Rows
/-! Orbit values, chunk 45 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o360 : FE := { u := ⟨7, 7, 8, 4⟩, cl := [⟨7, 7, 8, 4⟩, ⟨7, 8, 7, 4⟩, ⟨8, 7, 7, 4⟩], A := (-28000835618466470460891498220735462225261536161482358474899885975820497355538432000), i := 0, f := 0, σ := ⟨7, 7, 8, 4⟩ }
theorem ok_o360 : feChk2 cert2 o360 = true := by decide +kernel

noncomputable def o361 : FE := { u := ⟨7, 7, 8, 5⟩, cl := [⟨7, 7, 8, 5⟩, ⟨7, 8, 7, 5⟩, ⟨8, 7, 7, 5⟩], A := (-540494587144983954490252206683872969804341532869287895069408330893612425370664960000), i := 0, f := 0, σ := ⟨7, 7, 8, 5⟩ }
theorem ok_o361 : feChk2 cert2 o361 = true := by decide +kernel

noncomputable def o362 : FE := { u := ⟨7, 7, 8, 6⟩, cl := [⟨7, 7, 8, 6⟩, ⟨7, 8, 7, 6⟩, ⟨8, 7, 7, 6⟩], A := (-38842812511033731600477461823556965896987484751633402837158009810036910936660377600000), i := 0, f := 0, σ := ⟨7, 7, 8, 6⟩ }
theorem ok_o362 : feChk2 cert2 o362 = true := by decide +kernel

noncomputable def o363 : FE := { u := ⟨7, 7, 9, 0⟩, cl := [⟨7, 7, 9, 0⟩, ⟨7, 9, 7, 0⟩, ⟨9, 7, 7, 0⟩], A := (-9378695634813251203926515565279438112735812466972923239929787884216715057253091828039680000), i := 0, f := 0, σ := ⟨7, 7, 9, 0⟩ }
theorem ok_o363 : feChk2 cert2 o363 = true := by decide +kernel

noncomputable def o364 : FE := { u := ⟨7, 7, 9, 1⟩, cl := [⟨7, 7, 9, 1⟩, ⟨7, 9, 7, 1⟩, ⟨9, 7, 7, 1⟩], A := (-229158681439629619441734354419329987980024166740947031215810692976681809986610790400), i := 0, f := 0, σ := ⟨7, 7, 9, 1⟩ }
theorem ok_o364 : feChk2 cert2 o364 = true := by decide +kernel

noncomputable def o365 : FE := { u := ⟨7, 7, 9, 2⟩, cl := [⟨7, 7, 9, 2⟩, ⟨7, 9, 7, 2⟩, ⟨9, 7, 7, 2⟩], A := (-25371441284577534435987665926833899876132964397512554368823259904198853464267161600), i := 0, f := 0, σ := ⟨7, 7, 9, 2⟩ }
theorem ok_o365 : feChk2 cert2 o365 = true := by decide +kernel

noncomputable def o366 : FE := { u := ⟨7, 7, 9, 3⟩, cl := [⟨7, 7, 9, 3⟩, ⟨7, 9, 7, 3⟩, ⟨9, 7, 7, 3⟩], A := (-25371417052057172982381750823413329102217548861976150173770854535841271943004160000), i := 0, f := 0, σ := ⟨7, 7, 9, 3⟩ }
theorem ok_o366 : feChk2 cert2 o366 = true := by decide +kernel

noncomputable def o367 : FE := { u := ⟨7, 7, 9, 4⟩, cl := [⟨7, 7, 9, 4⟩, ⟨7, 9, 7, 4⟩, ⟨9, 7, 7, 4⟩], A := (-229154557206221810783024794304076506863436828516441389588637414298192082780343500800), i := 0, f := 0, σ := ⟨7, 7, 9, 4⟩ }
theorem ok_o367 : feChk2 cert2 o367 = true := by decide +kernel

noncomputable def E45 : List FE := [o360, o361, o362, o363, o364, o365, o366, o367]

theorem ok_E45 : E45.all (feChk2 cert2) = true := by
  simp only [E45, List.all_cons, List.all_nil, ok_o360, ok_o361, ok_o362, ok_o363, ok_o364, ok_o365, ok_o366, ok_o367, Bool.and_true]

end TripleSum.A28
