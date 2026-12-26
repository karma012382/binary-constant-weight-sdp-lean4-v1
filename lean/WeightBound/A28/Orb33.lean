import WeightBound.A28.Rows
/-! Orbit values, chunk 33 (A28). -/
namespace TripleSum.A28
open TripleSum
set_option maxRecDepth 100000

noncomputable def o264 : FE := { u := ⟨6, 6, 10, 2⟩, cl := [⟨6, 6, 10, 2⟩, ⟨6, 10, 6, 2⟩, ⟨10, 6, 6, 2⟩], A := (-376143639293662620940690498112303812339291093747602064165368887961454483016672870400), i := 0, f := 0, σ := ⟨6, 6, 10, 2⟩ }
theorem ok_o264 : feChk2 cert2 o264 = true := by decide +kernel

noncomputable def o265 : FE := { u := ⟨6, 6, 10, 3⟩, cl := [⟨6, 6, 10, 3⟩, ⟨6, 10, 6, 3⟩, ⟨10, 6, 6, 3⟩], A := (-96547338398794157937900502680778097762123044652473052096453750628453929472491520000), i := 0, f := 0, σ := ⟨6, 6, 10, 3⟩ }
theorem ok_o265 : feChk2 cert2 o265 = true := by decide +kernel

noncomputable def o266 : FE := { u := ⟨6, 6, 10, 4⟩, cl := [⟨6, 6, 10, 4⟩, ⟨6, 10, 6, 4⟩, ⟨10, 6, 6, 4⟩], A := (-376148298131859064890428237754372784040468965681866454963407155050061642892469862400), i := 0, f := 0, σ := ⟨6, 6, 10, 4⟩ }
theorem ok_o266 : feChk2 cert2 o266 = true := by decide +kernel

noncomputable def o267 : FE := { u := ⟨6, 6, 11, 2⟩, cl := [⟨6, 6, 11, 2⟩, ⟨6, 11, 6, 2⟩, ⟨11, 6, 6, 2⟩], A := (-711337556828654873805532184465868995992618139281433940612123231933080996413440000000), i := 0, f := 0, σ := ⟨6, 6, 11, 2⟩ }
theorem ok_o267 : feChk2 cert2 o267 = true := by decide +kernel

noncomputable def o268 : FE := { u := ⟨6, 6, 11, 3⟩, cl := [⟨6, 6, 11, 3⟩, ⟨6, 11, 6, 3⟩, ⟨11, 6, 6, 3⟩], A := (-711339205833155678697005946658817045127166455119908595924240439676626510324695040000), i := 0, f := 0, σ := ⟨6, 6, 11, 3⟩ }
theorem ok_o268 : feChk2 cert2 o268 = true := by decide +kernel

noncomputable def o269 : FE := { u := ⟨6, 6, 12, 2⟩, cl := [⟨6, 6, 12, 2⟩, ⟨6, 12, 6, 2⟩, ⟨12, 6, 6, 2⟩], A := (-30938877535622864236974042289152006127806846684037919780899770012575920065431470080000), i := 0, f := 0, σ := ⟨6, 6, 12, 2⟩ }
theorem ok_o269 : feChk2 cert2 o269 = true := by decide +kernel

noncomputable def o270 : FE := { u := ⟨6, 7, 7, 1⟩, cl := [⟨6, 7, 7, 1⟩, ⟨7, 6, 7, 1⟩, ⟨7, 7, 6, 1⟩], A := (-22987108785704548412726289979574735176373578331908227994532407123166158186172599322542080000), i := 0, f := 0, σ := ⟨6, 7, 7, 1⟩ }
theorem ok_o270 : feChk2 cert2 o270 = true := by decide +kernel

noncomputable def o271 : FE := { u := ⟨6, 7, 7, 2⟩, cl := [⟨6, 7, 7, 2⟩, ⟨7, 6, 7, 2⟩, ⟨7, 7, 6, 2⟩], A := (-524074716915725505862143370708308208281955386664541878428978127568963377299456000000), i := 0, f := 0, σ := ⟨6, 7, 7, 2⟩ }
theorem ok_o271 : feChk2 cert2 o271 = true := by decide +kernel

noncomputable def E33 : List FE := [o264, o265, o266, o267, o268, o269, o270, o271]

theorem ok_E33 : E33.all (feChk2 cert2) = true := by
  simp only [E33, List.all_cons, List.all_nil, ok_o264, ok_o265, ok_o266, ok_o267, ok_o268, ok_o269, ok_o270, ok_o271, Bool.and_true]

end TripleSum.A28
