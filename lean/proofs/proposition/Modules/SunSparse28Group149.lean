import SunSparse28B101
import SunData28
import SunSupported

namespace SunSum

theorem step28_149 :
    table28 20943 = groupedStep chi28 28 table28 20943 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 20943 144
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20943 144) 128 = (96 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20943 144) (i + 128)) 16 = (12 : ℤ) := by
    decide +kernel
  have sum144 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20943 144) 144 = (108 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20943 144) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20943 144) (i + 128)) 16 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 20943 144) 128 16
      _ = _ := by rw [part0, part128]; decide
  rw [sum144]
  decide +kernel

theorem step28_151 :
    table28 20665 = groupedStep chi28 28 table28 20665 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 20665 143
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20665 143) 128 = (79 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20665 143) (i + 128)) 15 = (12 : ℤ) := by
    decide +kernel
  have sum143 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20665 143) 143 = (91 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20665 143) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20665 143) (i + 128)) 15 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 20665 143) 128 15
      _ = _ := by rw [part0, part128]; decide
  rw [sum143]
  decide +kernel

theorem step28_153 :
    table28 20395 = groupedStep chi28 28 table28 20395 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 20395 142
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20395 142) 128 = (74 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20395 142) (i + 128)) 14 = (21 : ℤ) := by
    decide +kernel
  have sum142 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20395 142) 142 = (95 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20395 142) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20395 142) (i + 128)) 14 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 20395 142) 128 14
      _ = _ := by rw [part0, part128]; decide
  rw [sum142]
  decide +kernel

theorem step28_155 :
    table28 20132 = groupedStep chi28 28 table28 20132 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 20132 141
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20132 141) 128 = (88 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20132 141) (i + 128)) 13 = (10 : ℤ) := by
    decide +kernel
  have sum141 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20132 141) 141 = (98 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 20132 141) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 20132 141) (i + 128)) 13 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 20132 141) 128 13
      _ = _ := by rw [part0, part128]; decide
  rw [sum141]
  decide +kernel

theorem step28_157 :
    table28 19875 = groupedStep chi28 28 table28 19875 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 19875 140
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19875 140) 128 = (101 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19875 140) (i + 128)) 12 = (1 : ℤ) := by
    decide +kernel
  have sum140 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19875 140) 140 = (102 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19875 140) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19875 140) (i + 128)) 12 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 19875 140) 128 12
      _ = _ := by rw [part0, part128]; decide
  rw [sum140]
  decide +kernel

theorem step28_159 :
    table28 19625 = groupedStep chi28 28 table28 19625 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 19625 140
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19625 140) 128 = (115 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19625 140) (i + 128)) 12 = (-10 : ℤ) := by
    decide +kernel
  have sum140 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19625 140) 140 = (105 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19625 140) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19625 140) (i + 128)) 12 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 19625 140) 128 12
      _ = _ := by rw [part0, part128]; decide
  rw [sum140]
  decide +kernel

theorem step28_163 :
    table28 19144 = groupedStep chi28 28 table28 19144 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 19144 138
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19144 138) 128 = (131 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19144 138) (i + 128)) 10 = (-14 : ℤ) := by
    decide +kernel
  have sum138 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19144 138) 138 = (117 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 19144 138) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 19144 138) (i + 128)) 10 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 19144 138) 128 10
      _ = _ := by rw [part0, part128]; decide
  rw [sum138]
  decide +kernel

theorem step28_165 :
    table28 18912 = groupedStep chi28 28 table28 18912 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 18912 137
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18912 137) 128 = (123 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18912 137) (i + 128)) 9 = (-18 : ℤ) := by
    decide +kernel
  have sum137 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18912 137) 137 = (105 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18912 137) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18912 137) (i + 128)) 9 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 18912 137) 128 9
      _ = _ := by rw [part0, part128]; decide
  rw [sum137]
  decide +kernel

theorem step28_167 :
    table28 18685 = groupedStep chi28 28 table28 18685 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 18685 136
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18685 136) 128 = (121 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18685 136) (i + 128)) 8 = (-31 : ℤ) := by
    decide +kernel
  have sum136 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18685 136) 136 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18685 136) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18685 136) (i + 128)) 8 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 18685 136) 128 8
      _ = _ := by rw [part0, part128]; decide
  rw [sum136]
  decide +kernel

theorem step28_169 :
    table28 18464 = groupedStep chi28 28 table28 18464 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 18464 135
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18464 135) 128 = (118 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18464 135) (i + 128)) 7 = (-31 : ℤ) := by
    decide +kernel
  have sum135 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18464 135) 135 = (87 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18464 135) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18464 135) (i + 128)) 7 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 18464 135) 128 7
      _ = _ := by rw [part0, part128]; decide
  rw [sum135]
  decide +kernel

theorem step28_171 :
    table28 18248 = groupedStep chi28 28 table28 18248 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 18248 135
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18248 135) 128 = (113 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18248 135) (i + 128)) 7 = (-20 : ℤ) := by
    decide +kernel
  have sum135 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18248 135) 135 = (93 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18248 135) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18248 135) (i + 128)) 7 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 18248 135) 128 7
      _ = _ := by rw [part0, part128]; decide
  rw [sum135]
  decide +kernel

theorem step28_173 :
    table28 18037 = groupedStep chi28 28 table28 18037 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 18037 134
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18037 134) 128 = (98 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18037 134) (i + 128)) 6 = (-11 : ℤ) := by
    decide +kernel
  have sum134 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18037 134) 134 = (87 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 18037 134) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 18037 134) (i + 128)) 6 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 18037 134) 128 6
      _ = _ := by rw [part0, part128]; decide
  rw [sum134]
  decide +kernel

theorem step28_177 :
    table28 17630 = groupedStep chi28 28 table28 17630 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 17630 132
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17630 132) 128 = (85 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17630 132) (i + 128)) 4 = (13 : ℤ) := by
    decide +kernel
  have sum132 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17630 132) 132 = (98 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17630 132) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17630 132) (i + 128)) 4 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 17630 132) 128 4
      _ = _ := by rw [part0, part128]; decide
  rw [sum132]
  decide +kernel

theorem step28_179 :
    table28 17433 = groupedStep chi28 28 table28 17433 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 17433 132
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17433 132) 128 = (73 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17433 132) (i + 128)) 4 = (13 : ℤ) := by
    decide +kernel
  have sum132 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17433 132) 132 = (86 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17433 132) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17433 132) (i + 128)) 4 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 17433 132) 128 4
      _ = _ := by rw [part0, part128]; decide
  rw [sum132]
  decide +kernel

theorem step28_181 :
    table28 17240 = groupedStep chi28 28 table28 17240 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 17240 131
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17240 131) 128 = (87 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17240 131) (i + 128)) 3 = (2 : ℤ) := by
    decide +kernel
  have sum131 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17240 131) 131 = (89 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17240 131) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17240 131) (i + 128)) 3 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 17240 131) 128 3
      _ = _ := by rw [part0, part128]; decide
  rw [sum131]
  decide +kernel

theorem step28_183 :
    table28 17051 = groupedStep chi28 28 table28 17051 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 17051 130
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17051 130) 128 = (100 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17051 130) (i + 128)) 2 = (0 : ℤ) := by
    decide +kernel
  have sum130 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17051 130) 130 = (100 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 17051 130) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 17051 130) (i + 128)) 2 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 17051 130) 128 2
      _ = _ := by rw [part0, part128]; decide
  rw [sum130]
  decide +kernel

theorem step28_185 :
    table28 16867 = groupedStep chi28 28 table28 16867 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 16867 129
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16867 129) 128 = (90 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 16867 129) (i + 128)) 1 = (13 : ℤ) := by
    decide +kernel
  have sum129 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16867 129) 129 = (103 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16867 129) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 16867 129) (i + 128)) 1 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 16867 129) 128 1
      _ = _ := by rw [part0, part128]; decide
  rw [sum129]
  decide +kernel

theorem step28_187 :
    table28 16687 = groupedStep chi28 28 table28 16687 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 16687 129
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16687 129) 128 = (77 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 16687 129) (i + 128)) 1 = (13 : ℤ) := by
    decide +kernel
  have sum129 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16687 129) 129 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16687 129) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 16687 129) (i + 128)) 1 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 16687 129) 128 1
      _ = _ := by rw [part0, part128]; decide
  rw [sum129]
  decide +kernel

theorem step28_191 :
    table28 16337 = groupedStep chi28 28 table28 16337 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 16337 127
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16337 127) 127 = (114 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_193 :
    table28 16168 = groupedStep chi28 28 table28 16168 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 16168 127
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16168 127) 127 = (121 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_195 :
    table28 16002 = groupedStep chi28 28 table28 16002 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 16002 126
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 16002 126) 126 = (124 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows28B149 (i : ℕ) (hlo : 149 ≤ i) (hhi : i ≤ 196)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_149
  · exact (hs (by decide +kernel)).elim
  · exact step28_151
  · exact (hs (by decide +kernel)).elim
  · exact step28_153
  · exact (hs (by decide +kernel)).elim
  · exact step28_155
  · exact (hs (by decide +kernel)).elim
  · exact step28_157
  · exact (hs (by decide +kernel)).elim
  · exact step28_159
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_163
  · exact (hs (by decide +kernel)).elim
  · exact step28_165
  · exact (hs (by decide +kernel)).elim
  · exact step28_167
  · exact (hs (by decide +kernel)).elim
  · exact step28_169
  · exact (hs (by decide +kernel)).elim
  · exact step28_171
  · exact (hs (by decide +kernel)).elim
  · exact step28_173
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_177
  · exact (hs (by decide +kernel)).elim
  · exact step28_179
  · exact (hs (by decide +kernel)).elim
  · exact step28_181
  · exact (hs (by decide +kernel)).elim
  · exact step28_183
  · exact (hs (by decide +kernel)).elim
  · exact step28_185
  · exact (hs (by decide +kernel)).elim
  · exact step28_187
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_191
  · exact (hs (by decide +kernel)).elim
  · exact step28_193
  · exact (hs (by decide +kernel)).elim
  · exact step28_195
  · exact (hs (by decide +kernel)).elim


theorem step28_197 :
    table28 15840 = groupedStep chi28 28 table28 15840 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 15840 125
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 15840 125) 125 = (127 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_199 :
    table28 15680 = groupedStep chi28 28 table28 15680 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 15680 125
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 15680 125) 125 = (130 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_201 :
    table28 15524 = groupedStep chi28 28 table28 15524 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 15524 124
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 15524 124) 124 = (121 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_205 :
    table28 15222 = groupedStep chi28 28 table28 15222 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 15222 123
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 15222 123) 123 = (122 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_207 :
    table28 15074 = groupedStep chi28 28 table28 15074 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 15074 122
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 15074 122) 122 = (116 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_209 :
    table28 14930 = groupedStep chi28 28 table28 14930 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14930 122
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14930 122) 122 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_211 :
    table28 14789 = groupedStep chi28 28 table28 14789 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14789 121
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14789 121) 121 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_213 :
    table28 14650 = groupedStep chi28 28 table28 14650 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14650 121
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14650 121) 121 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_215 :
    table28 14514 = groupedStep chi28 28 table28 14514 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14514 120
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14514 120) 120 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_219 :
    table28 14248 = groupedStep chi28 28 table28 14248 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14248 119
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14248 119) 119 = (82 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_221 :
    table28 14119 = groupedStep chi28 28 table28 14119 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 14119 118
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 14119 118) 118 = (83 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_223 :
    table28 13993 = groupedStep chi28 28 table28 13993 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13993 118
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13993 118) 118 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_225 :
    table28 13868 = groupedStep chi28 28 table28 13868 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13868 117
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13868 117) 117 = (85 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_227 :
    table28 13746 = groupedStep chi28 28 table28 13746 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13746 117
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13746 117) 117 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_229 :
    table28 13626 = groupedStep chi28 28 table28 13626 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13626 116
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13626 116) 116 = (86 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_233 :
    table28 13392 = groupedStep chi28 28 table28 13392 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13392 115
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13392 115) 115 = (93 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_235 :
    table28 13278 = groupedStep chi28 28 table28 13278 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13278 115
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13278 115) 115 = (103 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_237 :
    table28 13166 = groupedStep chi28 28 table28 13166 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13166 114
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13166 114) 114 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_239 :
    table28 13056 = groupedStep chi28 28 table28 13056 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 13056 114
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 13056 114) 114 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_241 :
    table28 12948 = groupedStep chi28 28 table28 12948 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12948 113
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12948 113) 113 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_243 :
    table28 12841 = groupedStep chi28 28 table28 12841 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12841 113
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12841 113) 113 = (96 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows28B197 (i : ℕ) (hlo : 197 ≤ i) (hhi : i ≤ 244)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_197
  · exact (hs (by decide +kernel)).elim
  · exact step28_199
  · exact (hs (by decide +kernel)).elim
  · exact step28_201
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_205
  · exact (hs (by decide +kernel)).elim
  · exact step28_207
  · exact (hs (by decide +kernel)).elim
  · exact step28_209
  · exact (hs (by decide +kernel)).elim
  · exact step28_211
  · exact (hs (by decide +kernel)).elim
  · exact step28_213
  · exact (hs (by decide +kernel)).elim
  · exact step28_215
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_219
  · exact (hs (by decide +kernel)).elim
  · exact step28_221
  · exact (hs (by decide +kernel)).elim
  · exact step28_223
  · exact (hs (by decide +kernel)).elim
  · exact step28_225
  · exact (hs (by decide +kernel)).elim
  · exact step28_227
  · exact (hs (by decide +kernel)).elim
  · exact step28_229
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_233
  · exact (hs (by decide +kernel)).elim
  · exact step28_235
  · exact (hs (by decide +kernel)).elim
  · exact step28_237
  · exact (hs (by decide +kernel)).elim
  · exact step28_239
  · exact (hs (by decide +kernel)).elim
  · exact step28_241
  · exact (hs (by decide +kernel)).elim
  · exact step28_243
  · exact (hs (by decide +kernel)).elim


theorem step28_247 :
    table28 12633 = groupedStep chi28 28 table28 12633 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12633 112
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12633 112) 112 = (103 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_249 :
    table28 12532 = groupedStep chi28 28 table28 12532 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12532 111
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12532 111) 111 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_251 :
    table28 12432 = groupedStep chi28 28 table28 12432 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12432 111
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12432 111) 111 = (106 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_253 :
    table28 12334 = groupedStep chi28 28 table28 12334 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12334 111
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12334 111) 111 = (114 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_255 :
    table28 12237 = groupedStep chi28 28 table28 12237 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12237 110
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12237 110) 110 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_257 :
    table28 12142 = groupedStep chi28 28 table28 12142 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 12142 110
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 12142 110) 110 = (104 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_261 :
    table28 11955 = groupedStep chi28 28 table28 11955 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11955 109
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11955 109) 109 = (108 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_263 :
    table28 11865 = groupedStep chi28 28 table28 11865 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11865 108
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11865 108) 108 = (113 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_265 :
    table28 11775 = groupedStep chi28 28 table28 11775 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11775 108
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11775 108) 108 = (101 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_267 :
    table28 11687 = groupedStep chi28 28 table28 11687 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11687 108
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11687 108) 108 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_269 :
    table28 11600 = groupedStep chi28 28 table28 11600 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11600 107
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11600 107) 107 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_271 :
    table28 11514 = groupedStep chi28 28 table28 11514 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11514 107
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11514 107) 107 = (87 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_275 :
    table28 11347 = groupedStep chi28 28 table28 11347 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11347 106
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11347 106) 106 = (93 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_277 :
    table28 11265 = groupedStep chi28 28 table28 11265 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11265 106
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11265 106) 106 = (94 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_279 :
    table28 11184 = groupedStep chi28 28 table28 11184 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11184 105
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11184 105) 105 = (91 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_281 :
    table28 11105 = groupedStep chi28 28 table28 11105 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11105 105
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11105 105) 105 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_283 :
    table28 11026 = groupedStep chi28 28 table28 11026 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 11026 105
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 11026 105) 105 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_285 :
    table28 10949 = groupedStep chi28 28 table28 10949 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10949 104
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10949 104) 104 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_289 :
    table28 10797 = groupedStep chi28 28 table28 10797 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10797 103
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10797 103) 103 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_291 :
    table28 10723 = groupedStep chi28 28 table28 10723 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10723 103
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10723 103) 103 = (96 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows28B245 (i : ℕ) (hlo : 245 ≤ i) (hhi : i ≤ 292)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_247
  · exact (hs (by decide +kernel)).elim
  · exact step28_249
  · exact (hs (by decide +kernel)).elim
  · exact step28_251
  · exact (hs (by decide +kernel)).elim
  · exact step28_253
  · exact (hs (by decide +kernel)).elim
  · exact step28_255
  · exact (hs (by decide +kernel)).elim
  · exact step28_257
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_261
  · exact (hs (by decide +kernel)).elim
  · exact step28_263
  · exact (hs (by decide +kernel)).elim
  · exact step28_265
  · exact (hs (by decide +kernel)).elim
  · exact step28_267
  · exact (hs (by decide +kernel)).elim
  · exact step28_269
  · exact (hs (by decide +kernel)).elim
  · exact step28_271
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_275
  · exact (hs (by decide +kernel)).elim
  · exact step28_277
  · exact (hs (by decide +kernel)).elim
  · exact step28_279
  · exact (hs (by decide +kernel)).elim
  · exact step28_281
  · exact (hs (by decide +kernel)).elim
  · exact step28_283
  · exact (hs (by decide +kernel)).elim
  · exact step28_285
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_289
  · exact (hs (by decide +kernel)).elim
  · exact step28_291
  · exact (hs (by decide +kernel)).elim


theorem step28_293 :
    table28 10650 = groupedStep chi28 28 table28 10650 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10650 103
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10650 103) 103 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_295 :
    table28 10578 = groupedStep chi28 28 table28 10578 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10578 102
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10578 102) 102 = (83 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_297 :
    table28 10506 = groupedStep chi28 28 table28 10506 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10506 102
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10506 102) 102 = (87 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_299 :
    table28 10436 = groupedStep chi28 28 table28 10436 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10436 102
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10436 102) 102 = (85 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_303 :
    table28 10298 = groupedStep chi28 28 table28 10298 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10298 101
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10298 101) 101 = (85 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_305 :
    table28 10231 = groupedStep chi28 28 table28 10231 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10231 101
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10231 101) 101 = (79 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_307 :
    table28 10164 = groupedStep chi28 28 table28 10164 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10164 100
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10164 100) 100 = (72 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_309 :
    table28 10098 = groupedStep chi28 28 table28 10098 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10098 100
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10098 100) 100 = (76 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_311 :
    table28 10033 = groupedStep chi28 28 table28 10033 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 10033 100
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 10033 100) 100 = (74 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_313 :
    table28 9969 = groupedStep chi28 28 table28 9969 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9969 99
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9969 99) 99 = (67 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_317 :
    table28 9843 = groupedStep chi28 28 table28 9843 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9843 99
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9843 99) 99 = (57 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_319 :
    table28 9782 = groupedStep chi28 28 table28 9782 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9782 98
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9782 98) 98 = (46 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_321 :
    table28 9721 = groupedStep chi28 28 table28 9721 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9721 98
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9721 98) 98 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_323 :
    table28 9661 = groupedStep chi28 28 table28 9661 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9661 98
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9661 98) 98 = (55 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_325 :
    table28 9601 = groupedStep chi28 28 table28 9601 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9601 97
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9601 97) 97 = (55 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_327 :
    table28 9542 = groupedStep chi28 28 table28 9542 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9542 97
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9542 97) 97 = (67 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_331 :
    table28 9427 = groupedStep chi28 28 table28 9427 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9427 97
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9427 97) 97 = (73 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_333 :
    table28 9370 = groupedStep chi28 28 table28 9370 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9370 96
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9370 96) 96 = (70 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_335 :
    table28 9314 = groupedStep chi28 28 table28 9314 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9314 96
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9314 96) 96 = (74 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_337 :
    table28 9259 = groupedStep chi28 28 table28 9259 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9259 96
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9259 96) 96 = (69 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step28_339 :
    table28 9205 = groupedStep chi28 28 table28 9205 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 9205 95
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 9205 95) 95 = (69 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows28B293 (i : ℕ) (hlo : 293 ≤ i) (hhi : i ≤ 340)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_293
  · exact (hs (by decide +kernel)).elim
  · exact step28_295
  · exact (hs (by decide +kernel)).elim
  · exact step28_297
  · exact (hs (by decide +kernel)).elim
  · exact step28_299
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_303
  · exact (hs (by decide +kernel)).elim
  · exact step28_305
  · exact (hs (by decide +kernel)).elim
  · exact step28_307
  · exact (hs (by decide +kernel)).elim
  · exact step28_309
  · exact (hs (by decide +kernel)).elim
  · exact step28_311
  · exact (hs (by decide +kernel)).elim
  · exact step28_313
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_317
  · exact (hs (by decide +kernel)).elim
  · exact step28_319
  · exact (hs (by decide +kernel)).elim
  · exact step28_321
  · exact (hs (by decide +kernel)).elim
  · exact step28_323
  · exact (hs (by decide +kernel)).elim
  · exact step28_325
  · exact (hs (by decide +kernel)).elim
  · exact step28_327
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_331
  · exact (hs (by decide +kernel)).elim
  · exact step28_333
  · exact (hs (by decide +kernel)).elim
  · exact step28_335
  · exact (hs (by decide +kernel)).elim
  · exact step28_337
  · exact (hs (by decide +kernel)).elim
  · exact step28_339
  · exact (hs (by decide +kernel)).elim

theorem prefixRows28Through340 (i : ℕ) (hi : 0 < i) (hend : i ≤ 340)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  by_cases hprev : i ≤ 148
  · exact prefixRows28Through148 i hi hprev hs
  by_cases h196 : i ≤ 196
  · exact rows28B149 i (by omega) h196 hs
  by_cases h244 : i ≤ 244
  · exact rows28B197 i (by omega) h244 hs
  by_cases h292 : i ≤ 292
  · exact rows28B245 i (by omega) h292 hs
  exact rows28B293 i (by omega) hend hs

end SunSum
