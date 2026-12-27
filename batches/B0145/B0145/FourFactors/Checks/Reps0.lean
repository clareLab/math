module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem repRange7_0 :
    allRange 0 128 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_1 :
    allRange 128 256 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_2 :
    allRange 256 384 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_3 :
    allRange 384 512 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_4 :
    allRange 512 640 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_5 :
    allRange 640 768 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_6 :
    allRange 768 896 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_7 :
    allRange 896 1024 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_8 :
    allRange 1024 1152 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_9 :
    allRange 1152 1280 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_10 :
    allRange 1280 1408 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_11 :
    allRange 1408 1536 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_12 :
    allRange 1536 1664 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_13 :
    allRange 1664 1792 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_14 :
    allRange 1792 1920 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_15 :
    allRange 1920 2048 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_16 :
    allRange 2048 2176 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_17 :
    allRange 2176 2304 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_18 :
    allRange 2304 2432 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_19 :
    allRange 2432 2560 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_20 :
    allRange 2560 2688 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_21 :
    allRange 2688 2816 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_22 :
    allRange 2816 2944 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_23 :
    allRange 2944 3072 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_24 :
    allRange 3072 3200 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_25 :
    allRange 3200 3328 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_26 :
    allRange 3328 3456 (fun r => repValid 7 r) = true := by
  decide +kernel

theorem repRange7_27 :
    allRange 3456 3584 (fun r => repValid 7 r) = true := by
  decide +kernel

end B0145.FourFactors
