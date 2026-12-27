module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange7_10 :
    allRange 640 704 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_11 :
    allRange 704 768 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_12 :
    allRange 768 832 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_13 :
    allRange 832 896 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_14 :
    allRange 896 960 (fun x => coverValid 7 x) = true := by
  decide +kernel

end B0145.FourFactors
