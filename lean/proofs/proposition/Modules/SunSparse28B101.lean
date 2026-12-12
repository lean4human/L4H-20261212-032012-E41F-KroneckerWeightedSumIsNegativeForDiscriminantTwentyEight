import SunSparse28B53
import SunData28
import SunSupported

namespace SunSum

theorem step28_101 :
    table28 30896 = groupedStep chi28 28 table28 30896 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 30896 175
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30896 175) 128 = (35 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 30896 175) (i + 128)) 47 = (12 : ℤ) := by
    decide +kernel
  have sum175 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30896 175) 175 = (47 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30896 175) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 30896 175) (i + 128)) 47 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 30896 175) 128 47
      _ = _ := by rw [part0, part128]; decide
  rw [sum175]
  decide +kernel

theorem step28_103 :
    table28 30296 = groupedStep chi28 28 table28 30296 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 30296 174
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30296 174) 128 = (69 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 30296 174) (i + 128)) 46 = (-15 : ℤ) := by
    decide +kernel
  have sum174 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30296 174) 174 = (54 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 30296 174) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 30296 174) (i + 128)) 46 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 30296 174) 128 46
      _ = _ := by rw [part0, part128]; decide
  rw [sum174]
  decide +kernel

theorem step28_107 :
    table28 29163 = groupedStep chi28 28 table28 29163 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 29163 170
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 29163 170) 128 = (81 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 29163 170) (i + 128)) 42 = (0 : ℤ) := by
    decide +kernel
  have sum170 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 29163 170) 170 = (81 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 29163 170) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 29163 170) (i + 128)) 42 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 29163 170) 128 42
      _ = _ := by rw [part0, part128]; decide
  rw [sum170]
  decide +kernel

theorem step28_109 :
    table28 28628 = groupedStep chi28 28 table28 28628 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 28628 169
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28628 169) 128 = (43 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 28628 169) (i + 128)) 41 = (26 : ℤ) := by
    decide +kernel
  have sum169 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28628 169) 169 = (69 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28628 169) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 28628 169) (i + 128)) 41 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 28628 169) 128 41
      _ = _ := by rw [part0, part128]; decide
  rw [sum169]
  decide +kernel

theorem step28_111 :
    table28 28112 = groupedStep chi28 28 table28 28112 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 28112 167
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28112 167) 128 = (30 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 28112 167) (i + 128)) 39 = (28 : ℤ) := by
    decide +kernel
  have sum167 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28112 167) 167 = (58 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 28112 167) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 28112 167) (i + 128)) 39 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 28112 167) 128 39
      _ = _ := by rw [part0, part128]; decide
  rw [sum167]
  decide +kernel

theorem step28_113 :
    table28 27615 = groupedStep chi28 28 table28 27615 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 27615 166
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27615 166) 128 = (40 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 27615 166) (i + 128)) 38 = (33 : ℤ) := by
    decide +kernel
  have sum166 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27615 166) 166 = (73 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27615 166) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 27615 166) (i + 128)) 38 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 27615 166) 128 38
      _ = _ := by rw [part0, part128]; decide
  rw [sum166]
  decide +kernel

theorem step28_115 :
    table28 27134 = groupedStep chi28 28 table28 27134 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 27134 164
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27134 164) 128 = (76 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 27134 164) (i + 128)) 36 = (-3 : ℤ) := by
    decide +kernel
  have sum164 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27134 164) 164 = (73 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 27134 164) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 27134 164) (i + 128)) 36 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 27134 164) 128 36
      _ = _ := by rw [part0, part128]; decide
  rw [sum164]
  decide +kernel

theorem step28_117 :
    table28 26671 = groupedStep chi28 28 table28 26671 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 26671 163
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 26671 163) 128 = (80 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 26671 163) (i + 128)) 35 = (-25 : ℤ) := by
    decide +kernel
  have sum163 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 26671 163) 163 = (55 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 26671 163) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 26671 163) (i + 128)) 35 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 26671 163) 128 35
      _ = _ := by rw [part0, part128]; decide
  rw [sum163]
  decide +kernel

theorem step28_121 :
    table28 25789 = groupedStep chi28 28 table28 25789 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 25789 160
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25789 160) 128 = (106 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 25789 160) (i + 128)) 32 = (-29 : ℤ) := by
    decide +kernel
  have sum160 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25789 160) 160 = (77 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25789 160) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 25789 160) (i + 128)) 32 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 25789 160) 128 32
      _ = _ := by rw [part0, part128]; decide
  rw [sum160]
  decide +kernel

theorem step28_123 :
    table28 25370 = groupedStep chi28 28 table28 25370 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 25370 159
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25370 159) 128 = (66 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 25370 159) (i + 128)) 31 = (-7 : ℤ) := by
    decide +kernel
  have sum159 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25370 159) 159 = (59 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 25370 159) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 25370 159) (i + 128)) 31 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 25370 159) 128 31
      _ = _ := by rw [part0, part128]; decide
  rw [sum159]
  decide +kernel

theorem step28_125 :
    table28 24964 = groupedStep chi28 28 table28 24964 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 24964 158
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24964 158) 128 = (85 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24964 158) (i + 128)) 30 = (14 : ℤ) := by
    decide +kernel
  have sum158 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24964 158) 158 = (99 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24964 158) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24964 158) (i + 128)) 30 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 24964 158) 128 30
      _ = _ := by rw [part0, part128]; decide
  rw [sum158]
  decide +kernel

theorem step28_127 :
    table28 24570 = groupedStep chi28 28 table28 24570 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 24570 156
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24570 156) 128 = (100 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24570 156) (i + 128)) 28 = (12 : ℤ) := by
    decide +kernel
  have sum156 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24570 156) 156 = (112 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24570 156) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24570 156) (i + 128)) 28 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 24570 156) 128 28
      _ = _ := by rw [part0, part128]; decide
  rw [sum156]
  decide +kernel

theorem step28_129 :
    table28 24190 = groupedStep chi28 28 table28 24190 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 24190 155
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24190 155) 128 = (115 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24190 155) (i + 128)) 27 = (14 : ℤ) := by
    decide +kernel
  have sum155 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24190 155) 155 = (129 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 24190 155) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 24190 155) (i + 128)) 27 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 24190 155) 128 27
      _ = _ := by rw [part0, part128]; decide
  rw [sum155]
  decide +kernel

theorem step28_131 :
    table28 23820 = groupedStep chi28 28 table28 23820 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 23820 154
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23820 154) 128 = (115 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 23820 154) (i + 128)) 26 = (16 : ℤ) := by
    decide +kernel
  have sum154 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23820 154) 154 = (131 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23820 154) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 23820 154) (i + 128)) 26 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 23820 154) 128 26
      _ = _ := by rw [part0, part128]; decide
  rw [sum154]
  decide +kernel

theorem step28_135 :
    table28 23114 = groupedStep chi28 28 table28 23114 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 23114 152
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23114 152) 128 = (140 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 23114 152) (i + 128)) 24 = (-10 : ℤ) := by
    decide +kernel
  have sum152 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23114 152) 152 = (130 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 23114 152) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 23114 152) (i + 128)) 24 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 23114 152) 128 24
      _ = _ := by rw [part0, part128]; decide
  rw [sum152]
  decide +kernel

theorem step28_137 :
    table28 22777 = groupedStep chi28 28 table28 22777 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 22777 150
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22777 150) 128 = (146 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22777 150) (i + 128)) 22 = (-22 : ℤ) := by
    decide +kernel
  have sum150 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22777 150) 150 = (124 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22777 150) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22777 150) (i + 128)) 22 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 22777 150) 128 22
      _ = _ := by rw [part0, part128]; decide
  rw [sum150]
  decide +kernel

theorem step28_139 :
    table28 22449 = groupedStep chi28 28 table28 22449 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 22449 149
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22449 149) 128 = (137 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22449 149) (i + 128)) 21 = (-14 : ℤ) := by
    decide +kernel
  have sum149 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22449 149) 149 = (123 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22449 149) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22449 149) (i + 128)) 21 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 22449 149) 128 21
      _ = _ := by rw [part0, part128]; decide
  rw [sum149]
  decide +kernel

theorem step28_141 :
    table28 22131 = groupedStep chi28 28 table28 22131 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 22131 148
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22131 148) 128 = (146 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22131 148) (i + 128)) 20 = (-29 : ℤ) := by
    decide +kernel
  have sum148 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22131 148) 148 = (117 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 22131 148) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 22131 148) (i + 128)) 20 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 22131 148) 128 20
      _ = _ := by rw [part0, part128]; decide
  rw [sum148]
  decide +kernel

theorem step28_143 :
    table28 21821 = groupedStep chi28 28 table28 21821 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 21821 147
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21821 147) 128 = (134 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 21821 147) (i + 128)) 19 = (-18 : ℤ) := by
    decide +kernel
  have sum147 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21821 147) 147 = (116 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21821 147) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 21821 147) (i + 128)) 19 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 21821 147) 128 19
      _ = _ := by rw [part0, part128]; decide
  rw [sum147]
  decide +kernel

theorem step28_145 :
    table28 21520 = groupedStep chi28 28 table28 21520 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 21520 146
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21520 146) 128 = (111 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 21520 146) (i + 128)) 18 = (4 : ℤ) := by
    decide +kernel
  have sum146 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21520 146) 146 = (115 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 21520 146) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 21520 146) (i + 128)) 18 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 21520 146) 128 18
      _ = _ := by rw [part0, part128]; decide
  rw [sum146]
  decide +kernel

theorem rows28B101 (i : ℕ) (hlo : 101 ≤ i) (hhi : i ≤ 148)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_101
  · exact (hs (by decide +kernel)).elim
  · exact step28_103
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_107
  · exact (hs (by decide +kernel)).elim
  · exact step28_109
  · exact (hs (by decide +kernel)).elim
  · exact step28_111
  · exact (hs (by decide +kernel)).elim
  · exact step28_113
  · exact (hs (by decide +kernel)).elim
  · exact step28_115
  · exact (hs (by decide +kernel)).elim
  · exact step28_117
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_121
  · exact (hs (by decide +kernel)).elim
  · exact step28_123
  · exact (hs (by decide +kernel)).elim
  · exact step28_125
  · exact (hs (by decide +kernel)).elim
  · exact step28_127
  · exact (hs (by decide +kernel)).elim
  · exact step28_129
  · exact (hs (by decide +kernel)).elim
  · exact step28_131
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_135
  · exact (hs (by decide +kernel)).elim
  · exact step28_137
  · exact (hs (by decide +kernel)).elim
  · exact step28_139
  · exact (hs (by decide +kernel)).elim
  · exact step28_141
  · exact (hs (by decide +kernel)).elim
  · exact step28_143
  · exact (hs (by decide +kernel)).elim
  · exact step28_145
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim

theorem prefixRows28Through148 (i : ℕ) (hi : 0 < i) (hend : i ≤ 148)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  by_cases hprev : i ≤ 100
  · exact prefixRows28Through100 i hi hprev hs
  exact rows28B101 i (by omega) hend hs

end SunSum
