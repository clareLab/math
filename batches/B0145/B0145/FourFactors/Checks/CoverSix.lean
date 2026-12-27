module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem coverRange6_0 :
    allRange 0 64 (fun x => coverValid 6 x) = true := by
  decide +kernel

theorem coverRange6_1 :
    allRange 64 128 (fun x => coverValid 6 x) = true := by
  decide +kernel

theorem coverRange6_2 :
    allRange 128 192 (fun x => coverValid 6 x) = true := by
  decide +kernel

theorem coverRange6_3 :
    allRange 192 256 (fun x => coverValid 6 x) = true := by
  decide +kernel

theorem coverRange6_4 :
    allRange 256 311 (fun x => coverValid 6 x) = true := by
  decide +kernel

end B0145.FourFactors
