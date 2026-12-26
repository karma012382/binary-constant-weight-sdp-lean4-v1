import WeightBound.A22.Rows
/-! Finite checks of blocks, tables and rows (A22). -/
namespace TripleSum.A22
open TripleSum
set_option maxRecDepth 100000

theorem ok_bg_0_0 : baseOK 9 bg_0_0 = true := by decide +kernel

theorem ok_bg_0_1 : baseOK 9 bg_0_1 = true := by decide +kernel

theorem ok_bg_0_2 : baseOK 9 bg_0_2 = true := by decide +kernel

theorem ok_bg_0_3 : baseOK 9 bg_0_3 = true := by decide +kernel

theorem ok_bg_0_4 : baseOK 9 bg_0_4 = true := by decide +kernel

theorem ok_bg_0_5 : baseOK 9 bg_0_5 = true := by decide +kernel

theorem ok_bg_0_6 : baseOK 9 bg_0_6 = true := by decide +kernel

theorem ok_bg_1_0 : baseOK 9 bg_1_0 = true := by decide +kernel

theorem ok_bg_1_1 : baseOK 9 bg_1_1 = true := by decide +kernel

theorem ok_bg_1_2 : baseOK 9 bg_1_2 = true := by decide +kernel

theorem ok_bg_1_3 : baseOK 9 bg_1_3 = true := by decide +kernel

theorem ok_bg_1_4 : baseOK 9 bg_1_4 = true := by decide +kernel

theorem ok_bg_1_5 : baseOK 9 bg_1_5 = true := by decide +kernel

theorem ok_bg_1_6 : baseOK 9 bg_1_6 = true := by decide +kernel

theorem ok_bg_2_0 : baseOK 9 bg_2_0 = true := by decide +kernel

theorem ok_bg_2_1 : baseOK 9 bg_2_1 = true := by decide +kernel

theorem ok_bg_2_2 : baseOK 9 bg_2_2 = true := by decide +kernel

theorem ok_bg_2_3 : baseOK 9 bg_2_3 = true := by decide +kernel

theorem ok_bg_2_4 : baseOK 9 bg_2_4 = true := by decide +kernel

theorem ok_bg_2_5 : baseOK 9 bg_2_5 = true := by decide +kernel

theorem ok_bg_2_6 : baseOK 9 bg_2_6 = true := by decide +kernel

theorem ok_bg_3_0 : baseOK 9 bg_3_0 = true := by decide +kernel

theorem ok_bg_3_1 : baseOK 9 bg_3_1 = true := by decide +kernel

theorem ok_bg_3_2 : baseOK 9 bg_3_2 = true := by decide +kernel

theorem ok_bg_3_3 : baseOK 9 bg_3_3 = true := by decide +kernel

theorem ok_bg_3_4 : baseOK 9 bg_3_4 = true := by decide +kernel

theorem ok_bg_3_5 : baseOK 9 bg_3_5 = true := by decide +kernel

theorem ok_bg_3_6 : baseOK 9 bg_3_6 = true := by decide +kernel

theorem ok_bg_4_0 : baseOK 9 bg_4_0 = true := by decide +kernel

theorem ok_bg_4_1 : baseOK 9 bg_4_1 = true := by decide +kernel

theorem ok_bg_4_2 : baseOK 9 bg_4_2 = true := by decide +kernel

theorem ok_bg_4_3 : baseOK 9 bg_4_3 = true := by decide +kernel

theorem ok_bg_4_4 : baseOK 9 bg_4_4 = true := by decide +kernel

theorem ok_bg_4_5 : baseOK 9 bg_4_5 = true := by decide +kernel

theorem ok_hg_6 : holeOK 22 9 3 hg_6 = true := by decide +kernel

theorem ok_hg_8 : holeOK 22 9 3 hg_8 = true := by decide +kernel

theorem ok_hg_10 : holeOK 22 9 3 hg_10 = true := by decide +kernel

theorem ok_hg_12 : holeOK 22 9 3 hg_12 = true := by decide +kernel

theorem ok_rows_3 : (rows_3).all (rowOK 22 9 3 3) = true := by decide +kernel

theorem ok_rows_4 : (rows_4).all (rowOK 22 9 3 4) = true := by decide +kernel

theorem ok_rows_5 : (rows_5).all (rowOK 22 9 3 5) = true := by decide +kernel

theorem ok_rows_6 : (rows_6).all (rowOK 22 9 3 6) = true := by decide +kernel

theorem ok_rows_7 : (rows_7).all (rowOK 22 9 3 7) = true := by decide +kernel

theorem ok_rows_8 : (rows_8).all (rowOK 22 9 3 8) = true := by decide +kernel

theorem ok_rows_9 : (rows_9).all (rowOK 22 9 3 9) = true := by decide +kernel

theorem ok_rows0 : rows0.all (row0OK 22 9 3) = true := by decide +kernel

theorem ok_bases : List.all [bg_0_0, bg_0_1, bg_0_2, bg_0_3, bg_0_4, bg_0_5, bg_0_6, bg_1_0, bg_1_1, bg_1_2, bg_1_3, bg_1_4, bg_1_5, bg_1_6, bg_2_0, bg_2_1, bg_2_2, bg_2_3, bg_2_4, bg_2_5, bg_2_6, bg_3_0, bg_3_1, bg_3_2, bg_3_3, bg_3_4, bg_3_5, bg_3_6, bg_4_0, bg_4_1, bg_4_2, bg_4_3, bg_4_4, bg_4_5] (baseOK 9) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ok_bg_0_0, ok_bg_0_1, ok_bg_0_2, ok_bg_0_3, ok_bg_0_4, ok_bg_0_5, ok_bg_0_6, ok_bg_1_0, ok_bg_1_1, ok_bg_1_2, ok_bg_1_3, ok_bg_1_4, ok_bg_1_5, ok_bg_1_6, ok_bg_2_0, ok_bg_2_1, ok_bg_2_2, ok_bg_2_3, ok_bg_2_4, ok_bg_2_5, ok_bg_2_6, ok_bg_3_0, ok_bg_3_1, ok_bg_3_2, ok_bg_3_3, ok_bg_3_4, ok_bg_3_5, ok_bg_3_6, ok_bg_4_0, ok_bg_4_1, ok_bg_4_2, ok_bg_4_3, ok_bg_4_4, ok_bg_4_5]

theorem ok_holes : List.all [hg_6, hg_8, hg_10, hg_12] (holeOK 22 9 3) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ok_hg_6, ok_hg_8, ok_hg_10, ok_hg_12]

theorem ok_rowsAll : rowsOK 22 9 3 [(3, rows_3), (4, rows_4), (5, rows_5), (6, rows_6), (7, rows_7), (8, rows_8), (9, rows_9)] = true := by
  simp only [rowsOK, List.all_cons, List.all_nil, Bool.and_true, ok_rows_3, ok_rows_4, ok_rows_5, ok_rows_6, ok_rows_7, ok_rows_8, ok_rows_9]

theorem static_ok : staticOK cert = true := by
  show (decide (3 ≤ 9) && List.all [bg_0_0, bg_0_1, bg_0_2, bg_0_3, bg_0_4, bg_0_5, bg_0_6, bg_1_0, bg_1_1, bg_1_2, bg_1_3, bg_1_4, bg_1_5, bg_1_6, bg_2_0, bg_2_1, bg_2_2, bg_2_3, bg_2_4, bg_2_5, bg_2_6, bg_3_0, bg_3_1, bg_3_2, bg_3_3, bg_3_4, bg_3_5, bg_3_6, bg_4_0, bg_4_1, bg_4_2, bg_4_3, bg_4_4, bg_4_5] (baseOK 9) && List.all [hg_6, hg_8, hg_10, hg_12] (holeOK 22 9 3)
    && rowsOK 22 9 3 [(3, rows_3), (4, rows_4), (5, rows_5), (6, rows_6), (7, rows_7), (8, rows_8), (9, rows_9)] && List.all rows0 (row0OK 22 9 3)) = true
  rw [ok_bases, ok_holes, ok_rowsAll, ok_rows0]
  all_goals rfl

theorem ok_hr0 : histOK 22 9 3 3669 hr0 = true := by decide +kernel

theorem ok_hr1 : histOK 22 9 3 3669 hr1 = true := by decide +kernel

theorem ok_hr2 : histOK 22 9 3 3669 hr2 = true := by decide +kernel

theorem ok_hr3 : histOK 22 9 3 3669 hr3 = true := by decide +kernel

theorem ok_hr4 : histOK 22 9 3 3669 hr4 = true := by decide +kernel

theorem ok_hr5 : histOK 22 9 3 3669 hr5 = true := by decide +kernel

theorem ok_hr6 : histOK 22 9 3 3669 hr6 = true := by decide +kernel

theorem ok_hr7 : histOK 22 9 3 3669 hr7 = true := by decide +kernel

theorem ok_rowsX_0 : (rowsX_0).all (xOK 22 9 3 0) = true := by decide +kernel

theorem ok_rowsX_3 : (rowsX_3).all (xOK 22 9 3 3) = true := by decide +kernel

theorem ok_rowsX_4 : (rowsX_4).all (xOK 22 9 3 4) = true := by decide +kernel

theorem ok_rowsX_5 : (rowsX_5).all (xOK 22 9 3 5) = true := by decide +kernel

theorem ok_rowsX_6 : (rowsX_6).all (xOK 22 9 3 6) = true := by decide +kernel

theorem ok_rowsX_7 : (rowsX_7).all (xOK 22 9 3 7) = true := by decide +kernel

theorem ok_rowsX_8 : (rowsX_8).all (xOK 22 9 3 8) = true := by decide +kernel

theorem ok_rowsX_9 : (rowsX_9).all (xOK 22 9 3 9) = true := by decide +kernel

theorem ok_hists : List.all [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7] (histOK 22 9 3 3669) = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, ok_hr0, ok_hr1, ok_hr2, ok_hr3, ok_hr4, ok_hr5, ok_hr6, ok_hr7]

theorem ok_rowsXs : rowsXOK 22 9 3 [(0, rowsX_0), (3, rowsX_3), (4, rowsX_4), (5, rowsX_5), (6, rowsX_6), (7, rowsX_7), (8, rowsX_8), (9, rowsX_9)] = true := by
  simp only [rowsXOK, List.all_cons, List.all_nil, Bool.and_true, ok_rowsX_0, ok_rowsX_3, ok_rowsX_4, ok_rowsX_5, ok_rowsX_6, ok_rowsX_7, ok_rowsX_8, ok_rowsX_9]

theorem static_ok2 : staticOK2 cert2 = true := by
  show (staticOK cert && List.all [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7] (histOK 22 9 3 3669)
    && rowsXOK 22 9 3 [(0, rowsX_0), (3, rowsX_3), (4, rowsX_4), (5, rowsX_5), (6, rowsX_6), (7, rowsX_7), (8, rowsX_8), (9, rowsX_9)]) = true
  rw [static_ok, ok_hists, ok_rowsXs]
  rfl

end TripleSum.A22
