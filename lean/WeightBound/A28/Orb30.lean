import WeightBound.A28.Rows
/-! Orbit values, chunk 30 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o240 : FE := { u := ⟨5, 11, 11, 1⟩, cl := [⟨5, 11, 11, 1⟩, ⟨11, 5, 11, 1⟩, ⟨11, 11, 5, 1⟩], A := (-28803268085616883922183058784688943164581768711607279372107208509415336293419083366400), i := 0, f := 0, σ := ⟨5, 11, 11, 1⟩ }
theorem ok_o240 : feChk2 cert2 o240 = true := by decide +kernel

noncomputable def o241 : FE := { u := ⟨5, 11, 12, 0⟩, cl := [⟨5, 11, 12, 0⟩, ⟨5, 12, 11, 0⟩, ⟨11, 5, 12, 0⟩, ⟨11, 12, 5, 0⟩, ⟨12, 5, 11, 0⟩, ⟨12, 11, 5, 0⟩], A := (-1080770771242510503903595687656275310679461036376353193504480251105016025990966122905600), i := 0, f := 0, σ := ⟨5, 11, 12, 0⟩ }
theorem ok_o241 : feChk2 cert2 o241 = true := by decide +kernel

noncomputable def o242 : FE := { u := ⟨6, 6, 6, 2⟩, cl := [⟨6, 6, 6, 2⟩], A := (-10692350954297752910640954635334995440631084311933721472981274942474997406199971840000), i := 0, f := 0, σ := ⟨6, 6, 6, 2⟩ }
theorem ok_o242 : feChk2 cert2 o242 = true := by decide +kernel

noncomputable def o243 : FE := { u := ⟨6, 6, 6, 3⟩, cl := [⟨6, 6, 6, 3⟩], A := (-594978261942358999196969330689723830927431875284401403554015372173008166799278080000), i := 0, f := 0, σ := ⟨6, 6, 6, 3⟩ }
theorem ok_o243 : feChk2 cert2 o243 = true := by decide +kernel

noncomputable def o244 : FE := { u := ⟨6, 6, 6, 4⟩, cl := [⟨6, 6, 6, 4⟩], A := (-16253967192390441328493090254562601561760075939130874121385866832235821714594856960), i := 0, f := 0, σ := ⟨6, 6, 6, 4⟩ }
theorem ok_o244 : feChk2 cert2 o244 = true := by decide +kernel

noncomputable def o245 : FE := { u := ⟨6, 6, 6, 5⟩, cl := [⟨6, 6, 6, 5⟩], A := (-5600787177188225282651965977253199913691093624572487657626341393598593679281356800), i := 0, f := 0, σ := ⟨6, 6, 6, 5⟩ }
theorem ok_o245 : feChk2 cert2 o245 = true := by decide +kernel

noncomputable def o246 : FE := { u := ⟨6, 6, 6, 6⟩, cl := [⟨6, 6, 6, 6⟩], A := (-16253531519094764191470376051037011896400659827696278619317101664130909701951979520), i := 0, f := 0, σ := ⟨6, 6, 6, 6⟩ }
theorem ok_o246 : feChk2 cert2 o246 = true := by decide +kernel

noncomputable def o247 : FE := { u := ⟨6, 6, 6, 7⟩, cl := [⟨6, 6, 6, 7⟩], A := (-594938605286056575941549069850442799363013187091071453090170686496649577182003200000), i := 0, f := 0, σ := ⟨6, 6, 6, 7⟩ }
theorem ok_o247 : feChk2 cert2 o247 = true := by decide +kernel

noncomputable def E30 : List FE := [o240, o241, o242, o243, o244, o245, o246, o247]

theorem ok_E30 : E30.all (feChk2 cert2) = true := by
  simp only [E30, List.all_cons, List.all_nil, ok_o240, ok_o241, ok_o242, ok_o243, ok_o244, ok_o245, ok_o246, ok_o247, Bool.and_true]

end TripleSum.A28
