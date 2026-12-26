import WeightBound.A22.Rows
/-! Orbit values, chunk 7 (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

noncomputable def o56 : FE := { u := ⟨3, 8, 9, 0⟩, cl := [⟨3, 8, 9, 0⟩, ⟨3, 9, 8, 0⟩, ⟨8, 3, 9, 0⟩, ⟨8, 9, 3, 0⟩, ⟨9, 3, 8, 0⟩, ⟨9, 8, 3, 0⟩], A := (-698049199708804219255596324411995343613366251250262644918362675609600), i := 0, f := 0, σ := ⟨3, 8, 9, 0⟩ }
theorem ok_o56 : feChk2 cert2 o56 = true := by decide +kernel

noncomputable def o57 : FE := { u := ⟨3, 9, 9, 0⟩, cl := [⟨3, 9, 9, 0⟩, ⟨9, 3, 9, 0⟩, ⟨9, 9, 3, 0⟩], A := (-6765983834678278313348345517506553581045588870490983371764152244633600), i := 0, f := 0, σ := ⟨3, 9, 9, 0⟩ }
theorem ok_o57 : feChk2 cert2 o57 = true := by decide +kernel

noncomputable def o58 : FE := { u := ⟨4, 4, 4, 1⟩, cl := [⟨4, 4, 4, 1⟩], A := (-95198075318750627405500061222610184866848815871334774982761622194037456896000), i := 0, f := 0, σ := ⟨4, 4, 4, 1⟩ }
theorem ok_o58 : feChk2 cert2 o58 = true := by decide +kernel

noncomputable def o59 : FE := { u := ⟨4, 4, 4, 2⟩, cl := [⟨4, 4, 4, 2⟩], A := (-19042903022806037940750028410147234984398765436999330751144337080320), i := 0, f := 0, σ := ⟨4, 4, 4, 2⟩ }
theorem ok_o59 : feChk2 cert2 o59 = true := by decide +kernel

noncomputable def o60 : FE := { u := ⟨4, 4, 4, 3⟩, cl := [⟨4, 4, 4, 3⟩], A := (-2942532259610597536067132003209613856271004970868217383511025254400), i := 0, f := 0, σ := ⟨4, 4, 4, 3⟩ }
theorem ok_o60 : feChk2 cert2 o60 = true := by decide +kernel

noncomputable def o61 : FE := { u := ⟨4, 4, 4, 4⟩, cl := [⟨4, 4, 4, 4⟩], A := (-5252440852170024492834057325140194238050911412466936878904083742720), i := 0, f := 0, σ := ⟨4, 4, 4, 4⟩ }
theorem ok_o61 : feChk2 cert2 o61 = true := by decide +kernel

noncomputable def o62 : FE := { u := ⟨4, 4, 4, 5⟩, cl := [⟨4, 4, 4, 5⟩], A := (-326822767431144629796551579482427858318323012589203744226561281228800), i := 0, f := 0, σ := ⟨4, 4, 4, 5⟩ }
theorem ok_o62 : feChk2 cert2 o62 = true := by decide +kernel

noncomputable def o63 : FE := { u := ⟨4, 4, 5, 1⟩, cl := [⟨4, 4, 5, 1⟩, ⟨4, 5, 4, 1⟩, ⟨5, 4, 4, 1⟩], A := (-38958835087903591395738906375372792228168203431757380318476351560620053626880), i := 0, f := 0, σ := ⟨4, 4, 5, 1⟩ }
theorem ok_o63 : feChk2 cert2 o63 = true := by decide +kernel

noncomputable def E7 : List FE := [o56, o57, o58, o59, o60, o61, o62, o63]

theorem ok_E7 : E7.all (feChk2 cert2) = true := by
  simp only [E7, List.all_cons, List.all_nil, ok_o56, ok_o57, ok_o58, ok_o59, ok_o60, ok_o61, ok_o62, ok_o63, Bool.and_true]

end TripleSum.A22
