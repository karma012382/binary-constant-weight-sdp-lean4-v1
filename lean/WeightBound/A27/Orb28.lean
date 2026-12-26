import WeightBound.A27.Rows
/-! Orbit values, chunk 28 (A27). -/
namespace TripleSum.A27
open TripleSum
set_option maxRecDepth 100000

noncomputable def o224 : FE := { u := ⟨6, 6, 11, 0⟩, cl := [⟨6, 6, 11, 0⟩, ⟨6, 11, 6, 0⟩, ⟨11, 6, 6, 0⟩], A := (-36908311694231893295808949391751905280000), i := 0, f := 0, σ := ⟨6, 6, 11, 0⟩ }
theorem ok_o224 : feChk cert o224 = true := by decide +kernel

noncomputable def o225 : FE := { u := ⟨6, 6, 11, 1⟩, cl := [⟨6, 6, 11, 1⟩, ⟨6, 11, 6, 1⟩, ⟨11, 6, 6, 1⟩], A := (-14024002692453013504372398529739489280000), i := 0, f := 0, σ := ⟨6, 6, 11, 1⟩ }
theorem ok_o225 : feChk cert o225 = true := by decide +kernel

noncomputable def o226 : FE := { u := ⟨6, 6, 12, 0⟩, cl := [⟨6, 6, 12, 0⟩, ⟨6, 12, 6, 0⟩, ⟨12, 6, 6, 0⟩], A := (-19722574543658495820318485271398685081600000), i := 0, f := 0, σ := ⟨6, 6, 12, 0⟩ }
theorem ok_o226 : feChk cert o226 = true := by decide +kernel

noncomputable def o227 : FE := { u := ⟨6, 7, 7, 0⟩, cl := [⟨6, 7, 7, 0⟩, ⟨7, 6, 7, 0⟩, ⟨7, 7, 6, 0⟩], A := (-142914924638163954733610469973271093119549440000), i := 0, f := 0, σ := ⟨6, 7, 7, 0⟩ }
theorem ok_o227 : feChk cert o227 = true := by decide +kernel

noncomputable def o228 : FE := { u := ⟨6, 7, 7, 1⟩, cl := [⟨6, 7, 7, 1⟩, ⟨7, 6, 7, 1⟩, ⟨7, 7, 6, 1⟩], A := (-1020143905066883896323539877974192947200), i := 0, f := 0, σ := ⟨6, 7, 7, 1⟩ }
theorem ok_o228 : feChk cert o228 = true := by decide +kernel

noncomputable def o229 : FE := { u := ⟨6, 7, 7, 2⟩, cl := [⟨6, 7, 7, 2⟩, ⟨7, 6, 7, 2⟩, ⟨7, 7, 6, 2⟩], A := (-483246009360121402117098805504927334400), i := 0, f := 0, σ := ⟨6, 7, 7, 2⟩ }
theorem ok_o229 : feChk cert o229 = true := by decide +kernel

noncomputable def o230 : FE := { u := ⟨6, 7, 7, 3⟩, cl := [⟨6, 7, 7, 3⟩, ⟨7, 6, 7, 3⟩, ⟨7, 7, 6, 3⟩], A := (-435113177206525292207252849739536793600), i := 0, f := 0, σ := ⟨6, 7, 7, 3⟩ }
theorem ok_o230 : feChk cert o230 = true := by decide +kernel

noncomputable def o231 : FE := { u := ⟨6, 7, 7, 4⟩, cl := [⟨6, 7, 7, 4⟩, ⟨7, 6, 7, 4⟩, ⟨7, 7, 6, 4⟩], A := (-2939683328515775539594909201131896832000), i := 0, f := 0, σ := ⟨6, 7, 7, 4⟩ }
theorem ok_o231 : feChk cert o231 = true := by decide +kernel

noncomputable def E28 : List FE := [o224, o225, o226, o227, o228, o229, o230, o231]

theorem ok_E28 : E28.all (feChk cert) = true := by
  simp only [E28, List.all_cons, List.all_nil, ok_o224, ok_o225, ok_o226, ok_o227, ok_o228, ok_o229, ok_o230, ok_o231, Bool.and_true]

end TripleSum.A27
