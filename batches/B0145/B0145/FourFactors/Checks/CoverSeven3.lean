module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange7_15 :
    allRange 960 1024 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_16 :
    allRange 1024 1088 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_17 :
    allRange 1088 1152 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_18 :
    allRange 1152 1216 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_19 :
    allRange 1216 1280 (fun x => coverValid 7 x) = true := by
  decide +kernel

end B0145.FourFactors
