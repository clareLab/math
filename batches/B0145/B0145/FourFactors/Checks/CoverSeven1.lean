module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange7_5 :
    allRange 320 384 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_6 :
    allRange 384 448 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_7 :
    allRange 448 512 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_8 :
    allRange 512 576 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_9 :
    allRange 576 640 (fun x => coverValid 7 x) = true := by
  decide +kernel

end B0145.FourFactors
