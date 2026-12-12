import SunSparse28B1
import SunData28
import SunSupported

namespace SunSum

theorem step28_5 :
    table28 624103 = groupedStep chi28 28 table28 624103 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 624103 790
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 128 = (-197 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 128)) 128 = (-64 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 256)) 128 = (116 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 384)) 128 = (-6 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 512)) 128 = (152 : ℤ) := by
    decide +kernel
  have part640 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 640)) 128 = (13 : ℤ) := by
    decide +kernel
  have part768 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 768)) 22 = (13 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 256 = (-261 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 384 = (-145 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 512 = (-151 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum640 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 640 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 512 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 512)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 512 128
      _ = _ := by rw [sum512, part512]; decide
  have sum768 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 768 = (14 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 640 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 640)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 640 128
      _ = _ := by rw [sum640, part640]; decide
  have sum790 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 790 = (27 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 624103 790) 768 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 624103 790) (i + 768)) 22 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 624103 790) 768 22
      _ = _ := by rw [sum768, part768]; decide
  rw [sum790]
  decide +kernel

theorem step28_9 :
    table28 346723 = groupedStep chi28 28 table28 346723 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 346723 588
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 128 = (-101 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 128)) 128 = (-27 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 256)) 128 = (129 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 384)) 128 = (64 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 512)) 76 = (25 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 256 = (-128 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 346723 588) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 384 = (1 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 346723 588) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 512 = (65 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 346723 588) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum588 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 588 = (90 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 346723 588) 512 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 346723 588) (i + 512)) 76 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 346723 588) 512 76
      _ = _ := by rw [sum512, part512]; decide
  rw [sum588]
  decide +kernel

theorem step28_11 :
    table28 283683 = groupedStep chi28 28 table28 283683 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 283683 532
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 128 = (-97 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 128)) 128 = (-62 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 256)) 128 = (156 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 384)) 128 = (64 : ℤ) := by
    decide +kernel
  have part512 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 512)) 20 = (12 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 256 = (-159 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 283683 532) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 384 = (-3 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 283683 532) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum512 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 512 = (61 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 384)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 283683 532) 384 128
      _ = _ := by rw [sum384, part384]; decide
  have sum532 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 532 = (73 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 283683 532) 512 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 283683 532) (i + 512)) 20 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 283683 532) 512 20
      _ = _ := by rw [sum512, part512]; decide
  rw [sum532]
  decide +kernel

theorem step28_13 :
    table28 240039 = groupedStep chi28 28 table28 240039 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 240039 489
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 128 = (-2 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 128)) 128 = (-52 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 256)) 128 = (92 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 384)) 105 = (40 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 256 = (-54 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 240039 489) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 384 = (38 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 240039 489) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum489 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 489 = (78 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 240039 489) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 240039 489) (i + 384)) 105 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 240039 489) 384 105
      _ = _ := by rw [sum384, part384]; decide
  rw [sum489]
  decide +kernel

theorem step28_15 :
    table28 208034 = groupedStep chi28 28 table28 208034 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 208034 456
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 128 = (225 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 128)) 128 = (24 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 256)) 128 = (102 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 384)) 72 = (20 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 256 = (249 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 208034 456) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 384 = (351 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 208034 456) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum456 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 456 = (371 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 208034 456) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 208034 456) (i + 384)) 72 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 208034 456) 384 72
      _ = _ := by rw [sum384, part384]; decide
  rw [sum456]
  decide +kernel

theorem step28_17 :
    table28 183559 = groupedStep chi28 28 table28 183559 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 183559 428
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 128 = (267 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 128)) 128 = (40 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 256)) 128 = (59 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 384)) 44 = (15 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 256 = (307 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 183559 428) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 384 = (366 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 183559 428) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum428 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 428 = (381 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 183559 428) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 183559 428) (i + 384)) 44 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 183559 428) 384 44
      _ = _ := by rw [sum384, part384]; decide
  rw [sum428]
  decide +kernel

theorem step28_19 :
    table28 164237 = groupedStep chi28 28 table28 164237 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 164237 405
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 128 = (247 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 128)) 128 = (1 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 256)) 128 = (118 : ℤ) := by
    decide +kernel
  have part384 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 384)) 21 = (-2 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 256 = (248 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 164237 405) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum384 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 384 = (366 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 256)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 164237 405) 256 128
      _ = _ := by rw [sum256, part256]; decide
  have sum405 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 405 = (364 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 164237 405) 384 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 164237 405) (i + 384)) 21 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 164237 405) 384 21
      _ = _ := by rw [sum384, part384]; decide
  rw [sum405]
  decide +kernel

theorem step28_23 :
    table28 135674 = groupedStep chi28 28 table28 135674 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 135674 368
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 135674 368) 128 = (256 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 135674 368) (i + 128)) 128 = (-16 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 135674 368) (i + 256)) 112 = (102 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 135674 368) 256 = (240 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 135674 368) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 135674 368) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 135674 368) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum368 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 135674 368) 368 = (342 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 135674 368) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 135674 368) (i + 256)) 112 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 135674 368) 256 112
      _ = _ := by rw [sum256, part256]; decide
  rw [sum368]
  decide +kernel

theorem step28_25 :
    table28 124820 = groupedStep chi28 28 table28 124820 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 124820 353
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 124820 353) 128 = (222 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 124820 353) (i + 128)) 128 = (44 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 124820 353) (i + 256)) 97 = (34 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 124820 353) 256 = (266 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 124820 353) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 124820 353) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 124820 353) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum353 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 124820 353) 353 = (300 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 124820 353) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 124820 353) (i + 256)) 97 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 124820 353) 256 97
      _ = _ := by rw [sum256, part256]; decide
  rw [sum353]
  decide +kernel

theorem step28_27 :
    table28 115574 = groupedStep chi28 28 table28 115574 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 115574 339
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 115574 339) 128 = (231 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 115574 339) (i + 128)) 128 = (35 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 115574 339) (i + 256)) 83 = (30 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 115574 339) 256 = (266 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 115574 339) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 115574 339) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 115574 339) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum339 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 115574 339) 339 = (296 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 115574 339) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 115574 339) (i + 256)) 83 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 115574 339) 256 83
      _ = _ := by rw [sum256, part256]; decide
  rw [sum339]
  decide +kernel

theorem step28_29 :
    table28 107603 = groupedStep chi28 28 table28 107603 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 107603 328
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 107603 328) 128 = (238 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 107603 328) (i + 128)) 128 = (62 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 107603 328) (i + 256)) 72 = (62 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 107603 328) 256 = (300 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 107603 328) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 107603 328) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 107603 328) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum328 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 107603 328) 328 = (362 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 107603 328) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 107603 328) (i + 256)) 72 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 107603 328) 256 72
      _ = _ := by rw [sum256, part256]; decide
  rw [sum328]
  decide +kernel

theorem step28_31 :
    table28 100661 = groupedStep chi28 28 table28 100661 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 100661 317
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 100661 317) 128 = (226 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 100661 317) (i + 128)) 128 = (37 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 100661 317) (i + 256)) 61 = (32 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 100661 317) 256 = (263 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 100661 317) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 100661 317) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 100661 317) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum317 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 100661 317) 317 = (295 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 100661 317) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 100661 317) (i + 256)) 61 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 100661 317) 256 61
      _ = _ := by rw [sum256, part256]; decide
  rw [sum317]
  decide +kernel

theorem step28_33 :
    table28 94561 = groupedStep chi28 28 table28 94561 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 94561 307
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 94561 307) 128 = (245 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 94561 307) (i + 128)) 128 = (78 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 94561 307) (i + 256)) 51 = (14 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 94561 307) 256 = (323 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 94561 307) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 94561 307) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 94561 307) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum307 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 94561 307) 307 = (337 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 94561 307) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 94561 307) (i + 256)) 51 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 94561 307) 256 51
      _ = _ := by rw [sum256, part256]; decide
  rw [sum307]
  decide +kernel

theorem step28_37 :
    table28 84338 = groupedStep chi28 28 table28 84338 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 84338 290
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 84338 290) 128 = (196 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 84338 290) (i + 128)) 128 = (1 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 84338 290) (i + 256)) 34 = (34 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 84338 290) 256 = (197 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 84338 290) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 84338 290) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 84338 290) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum290 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 84338 290) 290 = (231 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 84338 290) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 84338 290) (i + 256)) 34 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 84338 290) 256 34
      _ = _ := by rw [sum256, part256]; decide
  rw [sum290]
  decide +kernel

theorem step28_39 :
    table28 80013 = groupedStep chi28 28 table28 80013 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 80013 282
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 80013 282) 128 = (193 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 80013 282) (i + 128)) 128 = (41 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 80013 282) (i + 256)) 26 = (4 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 80013 282) 256 = (234 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 80013 282) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 80013 282) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 80013 282) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum282 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 80013 282) 282 = (238 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 80013 282) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 80013 282) (i + 256)) 26 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 80013 282) 256 26
      _ = _ := by rw [sum256, part256]; decide
  rw [sum282]
  decide +kernel

theorem step28_41 :
    table28 76110 = groupedStep chi28 28 table28 76110 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 76110 275
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 76110 275) 128 = (207 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 76110 275) (i + 128)) 128 = (10 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 76110 275) (i + 256)) 19 = (26 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 76110 275) 256 = (217 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 76110 275) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 76110 275) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 76110 275) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum275 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 76110 275) 275 = (243 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 76110 275) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 76110 275) (i + 256)) 19 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 76110 275) 256 19
      _ = _ := by rw [sum256, part256]; decide
  rw [sum275]
  decide +kernel

theorem step28_43 :
    table28 72570 = groupedStep chi28 28 table28 72570 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 72570 269
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 72570 269) 128 = (75 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 72570 269) (i + 128)) 128 = (48 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 72570 269) (i + 256)) 13 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 72570 269) 256 = (123 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 72570 269) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 72570 269) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 72570 269) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum269 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 72570 269) 269 = (133 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 72570 269) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 72570 269) (i + 256)) 13 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 72570 269) 256 13
      _ = _ := by rw [sum256, part256]; decide
  rw [sum269]
  decide +kernel

theorem step28_45 :
    table28 69344 = groupedStep chi28 28 table28 69344 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 69344 263
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 69344 263) 128 = (29 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 69344 263) (i + 128)) 128 = (-4 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 69344 263) (i + 256)) 7 = (38 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 69344 263) 256 = (25 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 69344 263) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 69344 263) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 69344 263) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum263 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 69344 263) 263 = (63 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 69344 263) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 69344 263) (i + 256)) 7 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 69344 263) 256 7
      _ = _ := by rw [sum256, part256]; decide
  rw [sum263]
  decide +kernel

theorem step28_47 :
    table28 66393 = groupedStep chi28 28 table28 66393 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 66393 257
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 66393 257) 128 = (20 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 66393 257) (i + 128)) 128 = (33 : ℤ) := by
    decide +kernel
  have part256 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 66393 257) (i + 256)) 1 = (10 : ℤ) := by
    decide +kernel
  have sum256 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 66393 257) 256 = (53 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 66393 257) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 66393 257) (i + 128)) 128 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 66393 257) 128 128
      _ = _ := by rw [part0, part128]; decide
  have sum257 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 66393 257) 257 = (63 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 66393 257) 256 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 66393 257) (i + 256)) 1 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 66393 257) 256 1
      _ = _ := by rw [sum256, part256]; decide
  rw [sum257]
  decide +kernel

theorem step28_51 :
    table28 61186 = groupedStep chi28 28 table28 61186 := by
  apply groupedStep_eq_of_sparse chi28 charPrefix28 table28 61186 247
    (by decide) charPrefix28_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 61186 247) 128 = (-7 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 61186 247) (i + 128)) 119 = (48 : ℤ) := by
    decide +kernel
  have sum247 : rangeTotal (contributionSparse chi28 charPrefix28 28 table28 61186 247) 247 = (41 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi28 charPrefix28 28 table28 61186 247) 128 +
          rangeTotal (fun i => (contributionSparse chi28 charPrefix28 28 table28 61186 247) (i + 128)) 119 :=
        rangeTotal_add (contributionSparse chi28 charPrefix28 28 table28 61186 247) 128 119
      _ = _ := by rw [part0, part128]; decide
  rw [sum247]
  decide +kernel

theorem rows28B5 (i : ℕ) (hlo : 5 ≤ i) (hhi : i ≤ 52)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  interval_cases i
  · exact step28_5
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_9
  · exact (hs (by decide +kernel)).elim
  · exact step28_11
  · exact (hs (by decide +kernel)).elim
  · exact step28_13
  · exact (hs (by decide +kernel)).elim
  · exact step28_15
  · exact (hs (by decide +kernel)).elim
  · exact step28_17
  · exact (hs (by decide +kernel)).elim
  · exact step28_19
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_23
  · exact (hs (by decide +kernel)).elim
  · exact step28_25
  · exact (hs (by decide +kernel)).elim
  · exact step28_27
  · exact (hs (by decide +kernel)).elim
  · exact step28_29
  · exact (hs (by decide +kernel)).elim
  · exact step28_31
  · exact (hs (by decide +kernel)).elim
  · exact step28_33
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_37
  · exact (hs (by decide +kernel)).elim
  · exact step28_39
  · exact (hs (by decide +kernel)).elim
  · exact step28_41
  · exact (hs (by decide +kernel)).elim
  · exact step28_43
  · exact (hs (by decide +kernel)).elim
  · exact step28_45
  · exact (hs (by decide +kernel)).elim
  · exact step28_47
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact (hs (by decide +kernel)).elim
  · exact step28_51
  · exact (hs (by decide +kernel)).elim

theorem prefixRows28Through52 (i : ℕ) (hi : 0 < i) (hend : i ≤ 52)
    (hs : chi28 i ≠ 0) :
    table28 (3120515 / i) = groupedStep chi28 28 table28 (3120515 / i) := by
  by_cases hprev : i ≤ 4
  · exact prefixRows28Through4 i hi hprev hs
  exact rows28B5 i (by omega) hend hs

end SunSum
