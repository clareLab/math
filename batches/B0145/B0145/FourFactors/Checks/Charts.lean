module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem chartRange_0 :
    allRange 0 128 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_1 :
    allRange 128 256 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_2 :
    allRange 256 384 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_3 :
    allRange 384 512 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_4 :
    allRange 512 640 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_5 :
    allRange 640 768 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_6 :
    allRange 768 896 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_7 :
    allRange 896 1024 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_8 :
    allRange 1024 1152 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_9 :
    allRange 1152 1280 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_10 :
    allRange 1280 1408 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

theorem chartRange_11 :
    allRange 1408 1447 (fun r => chartValid (cochainWord 6 r) 6 r) = true := by
  decide +kernel

end B0145.FourFactors
