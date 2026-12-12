import SunSparse28B5
import SunData28
import SunSupported

namespace SunSum

theorem step28_53 :
    table28 58877 = groupedStep chi28 28 table28 58877 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 58877 242
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 58877 242) 128 = (15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 58877 242) (i + 128)) 114 = (20 : ℤ) := by
    decide +kernel
  have sum242 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 58877 242) 242 = (35 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 58877 242) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 58877 242) (i + 128)) 114 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 58877 242) 128 114
      _ = _ := by rw [part0, part128]; decide
  rw [sum242]
  decide +kernel

theorem step28_55 :
    table28 56736 = groupedStep chi28 28 table28 56736 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 56736 238
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 56736 238) 128 = (-57 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 56736 238) (i + 128)) 110 = (56 : ℤ) := by
    decide +kernel
  have sum238 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 56736 238) 238 = (-1 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 56736 238) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 56736 238) (i + 128)) 110 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 56736 238) 128 110
      _ = _ := by rw [part0, part128]; decide
  rw [sum238]
  decide +kernel

theorem step28_57 :
    table28 54745 = groupedStep chi28 28 table28 54745 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 54745 233
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 54745 233) 128 = (-24 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 54745 233) (i + 128)) 105 = (25 : ℤ) := by
    decide +kernel
  have sum233 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 54745 233) 233 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 54745 233) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 54745 233) (i + 128)) 105 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 54745 233) 128 105
      _ = _ := by rw [part0, part128]; decide
  rw [sum233]
  decide +kernel

theorem step28_59 :
    table28 52890 = groupedStep chi28 28 table28 52890 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 52890 229
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 52890 229) 128 = (-92 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 52890 229) (i + 128)) 101 = (63 : ℤ) := by
    decide +kernel
  have sum229 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 52890 229) 229 = (-29 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 52890 229) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 52890 229) (i + 128)) 101 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 52890 229) 128 101
      _ = _ := by rw [part0, part128]; decide
  rw [sum229]
  decide +kernel

theorem step28_61 :
    table28 51155 = groupedStep chi28 28 table28 51155 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 51155 226
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 51155 226) 128 = (-21 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 51155 226) (i + 128)) 98 = (11 : ℤ) := by
    decide +kernel
  have sum226 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 51155 226) 226 = (-10 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 51155 226) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 51155 226) (i + 128)) 98 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 51155 226) 128 98
      _ = _ := by rw [part0, part128]; decide
  rw [sum226]
  decide +kernel

theorem step28_65 :
    table28 48007 = groupedStep chi28 28 table28 48007 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 48007 219
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 48007 219) 128 = (-21 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 48007 219) (i + 128)) 91 = (28 : ℤ) := by
    decide +kernel
  have sum219 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 48007 219) 219 = (7 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 48007 219) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 48007 219) (i + 128)) 91 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 48007 219) 128 91
      _ = _ := by rw [part0, part128]; decide
  rw [sum219]
  decide +kernel

theorem step28_67 :
    table28 46574 = groupedStep chi28 28 table28 46574 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 46574 215
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 46574 215) 128 = (-24 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 46574 215) (i + 128)) 87 = (60 : ℤ) := by
    decide +kernel
  have sum215 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 46574 215) 215 = (36 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 46574 215) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 46574 215) (i + 128)) 87 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 46574 215) 128 87
      _ = _ := by rw [part0, part128]; decide
  rw [sum215]
  decide +kernel

theorem step28_69 :
    table28 45224 = groupedStep chi28 28 table28 45224 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 45224 212
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 45224 212) 128 = (-15 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 45224 212) (i + 128)) 84 = (33 : ℤ) := by
    decide +kernel
  have sum212 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 45224 212) 212 = (18 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 45224 212) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 45224 212) (i + 128)) 84 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 45224 212) 128 84
      _ = _ := by rw [part0, part128]; decide
  rw [sum212]
  decide +kernel

theorem step28_71 :
    table28 43950 = groupedStep chi28 28 table28 43950 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 43950 209
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 43950 209) 128 = (45 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 43950 209) (i + 128)) 81 = (5 : ℤ) := by
    decide +kernel
  have sum209 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 43950 209) 209 = (50 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 43950 209) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 43950 209) (i + 128)) 81 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 43950 209) 128 81
      _ = _ := by rw [part0, part128]; decide
  rw [sum209]
  decide +kernel

theorem step28_73 :
    table28 42746 = groupedStep chi28 28 table28 42746 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 42746 206
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 42746 206) 128 = (9 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 42746 206) (i + 128)) 78 = (55 : ℤ) := by
    decide +kernel
  have sum206 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 42746 206) 206 = (64 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 42746 206) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 42746 206) (i + 128)) 78 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 42746 206) 128 78
      _ = _ := by rw [part0, part128]; decide
  rw [sum206]
  decide +kernel

theorem step28_75 :
    table28 41606 = groupedStep chi28 28 table28 41606 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 41606 203
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 41606 203) 128 = (14 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 41606 203) (i + 128)) 75 = (23 : ℤ) := by
    decide +kernel
  have sum203 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 41606 203) 203 = (37 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 41606 203) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 41606 203) (i + 128)) 75 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 41606 203) 128 75
      _ = _ := by rw [part0, part128]; decide
  rw [sum203]
  decide +kernel

theorem step28_79 :
    table28 39500 = groupedStep chi28 28 table28 39500 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 39500 198
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 39500 198) 128 = (-9 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 39500 198) (i + 128)) 70 = (50 : ℤ) := by
    decide +kernel
  have sum198 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 39500 198) 198 = (41 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 39500 198) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 39500 198) (i + 128)) 70 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 39500 198) 128 70
      _ = _ := by rw [part0, part128]; decide
  rw [sum198]
  decide +kernel

theorem step28_81 :
    table28 38524 = groupedStep chi28 28 table28 38524 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 38524 196
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 38524 196) 128 = (-1 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 38524 196) (i + 128)) 68 = (49 : ℤ) := by
    decide +kernel
  have sum196 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 38524 196) 196 = (48 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 38524 196) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 38524 196) (i + 128)) 68 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 38524 196) 128 68
      _ = _ := by rw [part0, part128]; decide
  rw [sum196]
  decide +kernel

theorem step28_83 :
    table28 37596 = groupedStep chi28 28 table28 37596 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 37596 193
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 37596 193) 128 = (19 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 37596 193) (i + 128)) 65 = (6 : ℤ) := by
    decide +kernel
  have sum193 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 37596 193) 193 = (25 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 37596 193) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 37596 193) (i + 128)) 65 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 37596 193) 128 65
      _ = _ := by rw [part0, part128]; decide
  rw [sum193]
  decide +kernel

theorem step28_85 :
    table28 36711 = groupedStep chi28 28 table28 36711 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 36711 191
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 36711 191) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 36711 191) (i + 128)) 63 = (-23 : ℤ) := by
    decide +kernel
  have sum191 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 36711 191) 191 = (0 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 36711 191) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 36711 191) (i + 128)) 63 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 36711 191) 128 63
      _ = _ := by rw [part0, part128]; decide
  rw [sum191]
  decide +kernel

theorem step28_87 :
    table28 35867 = groupedStep chi28 28 table28 35867 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 35867 189
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35867 189) 128 = (-20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 35867 189) (i + 128)) 61 = (18 : ℤ) := by
    decide +kernel
  have sum189 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35867 189) 189 = (-2 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35867 189) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 35867 189) (i + 128)) 61 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 35867 189) 128 61
      _ = _ := by rw [part0, part128]; decide
  rw [sum189]
  decide +kernel

theorem step28_89 :
    table28 35061 = groupedStep chi28 28 table28 35061 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 35061 187
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35061 187) 128 = (-13 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 35061 187) (i + 128)) 59 = (44 : ℤ) := by
    decide +kernel
  have sum187 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35061 187) 187 = (31 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 35061 187) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 35061 187) (i + 128)) 59 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 35061 187) 128 59
      _ = _ := by rw [part0, part128]; decide
  rw [sum187]
  decide +kernel

theorem step28_93 :
    table28 33553 = groupedStep chi28 28 table28 33553 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 33553 183
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 33553 183) 128 = (20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 33553 183) (i + 128)) 55 = (14 : ℤ) := by
    decide +kernel
  have sum183 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 33553 183) 183 = (34 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 33553 183) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 33553 183) (i + 128)) 55 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 33553 183) 128 55
      _ = _ := by rw [part0, part128]; decide
  rw [sum183]
  decide +kernel

theorem step28_95 :
    table28 32847 = groupedStep chi28 28 table28 32847 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 32847 181
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32847 181) 128 = (34 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 32847 181) (i + 128)) 53 = (0 : ℤ) := by
    decide +kernel
  have sum181 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32847 181) 181 = (34 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32847 181) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 32847 181) (i + 128)) 53 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 32847 181) 128 53
      _ = _ := by rw [part0, part128]; decide
  rw [sum181]
  decide +kernel

theorem step28_97 :
    table28 32170 = groupedStep chi28 28 table28 32170 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 32170 179
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32170 179) 128 = (7 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 32170 179) (i + 128)) 51 = (10 : ℤ) := by
    decide +kernel
  have sum179 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32170 179) 179 = (17 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 32170 179) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 32170 179) (i + 128)) 51 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 32170 179) 128 51
      _ = _ := by rw [part0, part128]; decide
  rw [sum179]
  decide +kernel

theorem step28_99 :
    table28 31520 = groupedStep chi28 28 table28 31520 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 31520 177
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 31520 177) 128 = (23 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 31520 177) (i + 128)) 49 = (12 : ℤ) := by
    decide +kernel
  have sum177 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 31520 177) 177 = (35 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 31520 177) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 31520 177) (i + 128)) 49 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 31520 177) 128 49
      _ = _ := by rw [part0, part128]; decide
  rw [sum177]
  decide +kernel

theorem rows28B53 (i : ℕ) (hlo : 53 ≤ i) (hhi : i ≤ 100)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_53
  · exact (hs (by decide +kernel)).elim
  · exact step28_55
  · exact (hs (by decide +kernel)).elim
  · exact step28_57
  · exact (hs (by decide +kernel)).elim
  · exact step28_59
  · exact (hs (by decide +kernel)).elim
  · exact step28_61
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_65
  · exact (hs (by decide +kernel)).elim
  · exact step28_67
  · exact (hs (by decide +kernel)).elim
  · exact step28_69
  · exact (hs (by decide +kernel)).elim
  · exact step28_71
  · exact (hs (by decide +kernel)).elim
  · exact step28_73
  · exact (hs (by decide +kernel)).elim
  · exact step28_75
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_79
  · exact (hs (by decide +kernel)).elim
  · exact step28_81
  · exact (hs (by decide +kernel)).elim
  · exact step28_83
  · exact (hs (by decide +kernel)).elim
  · exact step28_85
  · exact (hs (by decide +kernel)).elim
  · exact step28_87
  · exact (hs (by decide +kernel)).elim
  · exact step28_89
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_93
  · exact (hs (by decide +kernel)).elim
  · exact step28_95
  · exact (hs (by decide +kernel)).elim
  · exact step28_97
  · exact (hs (by decide +kernel)).elim
  · exact step28_99
  · exact (hs (by decide +kernel)).elim

theorem prefixRows28Through100 (i : ℕ) (hi : 0 < i) (hend : i ≤ 100)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  by_cases hprev : i ≤ 52
  · exact prefixRows28Through52 i hi hprev hs
  exact rows28B53 i (by omega) hend hs

end SunSum
