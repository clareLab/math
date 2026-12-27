module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange1_0 :
    allRange 0 1 (fun x => coverValid 1 x) = true := by
  decide +kernel

theorem coverRange2_0 :
    allRange 0 2 (fun x => coverValid 2 x) = true := by
  decide +kernel

theorem coverRange3_0 :
    allRange 0 5 (fun x => coverValid 3 x) = true := by
  decide +kernel

theorem coverRange4_0 :
    allRange 0 18 (fun x => coverValid 4 x) = true := by
  decide +kernel

theorem coverRange5_0 :
    allRange 0 73 (fun x => coverValid 5 x) = true := by
  decide +kernel

theorem repRange0_0 :
    allRange 0 1 (fun r => repValid 0 r) = true := by
  decide +kernel

theorem repRange1_0 :
    allRange 0 2 (fun r => repValid 1 r) = true := by
  decide +kernel

theorem repRange2_0 :
    allRange 0 5 (fun r => repValid 2 r) = true := by
  decide +kernel

theorem repRange3_0 :
    allRange 0 18 (fun r => repValid 3 r) = true := by
  decide +kernel

theorem repRange4_0 :
    allRange 0 73 (fun r => repValid 4 r) = true := by
  decide +kernel

theorem repRange5_0 :
    allRange 0 128 (fun r => repValid 5 r) = true := by
  decide +kernel

theorem repRange5_1 :
    allRange 128 256 (fun r => repValid 5 r) = true := by
  decide +kernel

theorem repRange5_2 :
    allRange 256 311 (fun r => repValid 5 r) = true := by
  decide +kernel

theorem repRange6_0 :
    allRange 0 128 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_1 :
    allRange 128 256 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_2 :
    allRange 256 384 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_3 :
    allRange 384 512 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_4 :
    allRange 512 640 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_5 :
    allRange 640 768 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_6 :
    allRange 768 896 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_7 :
    allRange 896 1024 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_8 :
    allRange 1024 1152 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_9 :
    allRange 1152 1280 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_10 :
    allRange 1280 1408 (fun r => repValid 6 r) = true := by
  decide +kernel

theorem repRange6_11 :
    allRange 1408 1447 (fun r => repValid 6 r) = true := by
  decide +kernel

end B0145.FourFactors
