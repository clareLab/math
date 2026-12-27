module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange7_20 :
    allRange 1280 1344 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_21 :
    allRange 1344 1408 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_22 :
    allRange 1408 1447 (fun x => coverValid 7 x) = true := by
  decide +kernel

end B0145.FourFactors
