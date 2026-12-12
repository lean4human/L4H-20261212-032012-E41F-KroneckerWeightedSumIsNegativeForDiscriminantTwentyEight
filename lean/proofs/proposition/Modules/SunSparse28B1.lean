import SunSmall28
import SunData28
import SunSupported

namespace SunSum

theorem step28_1 :
    table28 3120515 = groupedStep chi28 28 table28 3120515 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 3120515 1766
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 128 = (-550 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 128)) 128 = (-386 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 256)) 128 = (327 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 384)) 128 = (-51 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 512)) 128 = (138 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 640)) 128 = (50 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 768)) 128 = (58 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 896)) 128 = (32 : ℤ) := by
    decide +kernel
  have part1024 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1024)) 128 = (-44 : ℤ) := by
    decide +kernel
  have part1152 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1152)) 128 = (201 : ℤ) := by
    decide +kernel
  have part1280 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1280)) 128 = (43 : ℤ) := by
    decide +kernel
  have part1408 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1408)) 128 = (140 : ℤ) := by
    decide +kernel
  have part1536 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1536)) 128 = (-88 : ℤ) := by
    decide +kernel
  have part1664 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1664)) 102 = (130 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 256 = (-936 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 384 = (-609 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 512 = (-660 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 640 = (-522 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 512 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 768 = (-472 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 640 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 896 = (-414 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 768 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1024 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1024 = (-382 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 896 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 896)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 896 128
      _ = _ := by rw [sum896, part896]; decide
  have sum1152 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1152 = (-426 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1024 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1024)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1024 128
      _ = _ := by rw [sum1024, part1024]; decide
  have sum1280 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1280 = (-225 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1152 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1152)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1152 128
      _ = _ := by rw [sum1152, part1152]; decide
  have sum1408 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1408 = (-182 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1280 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1280)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1280 128
      _ = _ := by rw [sum1280, part1280]; decide
  have sum1536 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1536 = (-42 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1408 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1408)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1408 128
      _ = _ := by rw [sum1408, part1408]; decide
  have sum1664 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1664 = (-130 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1536 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1536)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1536 128
      _ = _ := by rw [sum1536, part1536]; decide
  have sum1766 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1766 = (0 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1664 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) (i + 1664)) 102 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 3120515 1766) 1664 102
      _ = _ := by rw [sum1664, part1664]; decide
  rw [sum1766]
  decide +kernel

theorem step28_3 :
    table28 1040171 = groupedStep chi28 28 table28 1040171 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 1040171 1019
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 128 = (793 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 128)) 128 = (5 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 256)) 128 = (149 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 384)) 128 = (-41 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 512)) 128 = (126 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 640)) 128 = (-26 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 768)) 128 = (102 : ℤ) := by
    decide +kernel
  have part896 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 896)) 123 = (28 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 256 = (798 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 384 = (947 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 512 = (906 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 640 = (1032 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 512 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 768 = (1006 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 640 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum896 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 896 = (1108 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 768 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 768)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 768 128
      _ = _ := by rw [sum768, part768]; decide
  have sum1019 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 1019 = (1136 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 896 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) (i + 896)) 123 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 1040171 1019) 896 123
      _ = _ := by rw [sum896, part896]; decide
  rw [sum1019]
  decide +kernel

theorem rows28B1 (i : ℕ) (hlo : 1 ≤ i) (hhi : i ≤ 4)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_1
  · exact (hs (by decide +kernel)).elim
  · exact step28_3
  · exact (hs (by decide +kernel)).elim

theorem prefixRows28Through4 (i : ℕ) (hi : 0 < i) (hend : i ≤ 4)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  exact rows28B1 i hi hend hs

end SunSum
