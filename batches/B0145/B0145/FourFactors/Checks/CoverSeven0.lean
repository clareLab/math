module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange7_0 :
    allRange 0 64 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_1 :
    allRange 64 128 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_2 :
    allRange 128 192 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_3 :
    allRange 192 256 (fun x => coverValid 7 x) = true := by
  decide +kernel

theorem coverRange7_4 :
    allRange 256 320 (fun x => coverValid 7 x) = true := by
  decide +kernel

end B0145.FourFactors
