module

public import B0145.FourFactors.Certificate

@[expose] public section

namespace B0145.FourFactors

theorem sevenRange_0 :
    allRange 0 128 sevenValid = true := by
  decide +kernel

theorem sevenRange_1 :
    allRange 128 256 sevenValid = true := by
  decide +kernel

theorem sevenRange_2 :
    allRange 256 384 sevenValid = true := by
  decide +kernel

theorem sevenRange_3 :
    allRange 384 512 sevenValid = true := by
  decide +kernel

theorem sevenRange_4 :
    allRange 512 640 sevenValid = true := by
  decide +kernel

theorem sevenRange_5 :
    allRange 640 768 sevenValid = true := by
  decide +kernel

theorem sevenRange_6 :
    allRange 768 896 sevenValid = true := by
  decide +kernel

theorem sevenRange_7 :
    allRange 896 1024 sevenValid = true := by
  decide +kernel

theorem sevenRange_8 :
    allRange 1024 1152 sevenValid = true := by
  decide +kernel

theorem sevenRange_9 :
    allRange 1152 1280 sevenValid = true := by
  decide +kernel

theorem sevenRange_10 :
    allRange 1280 1408 sevenValid = true := by
  decide +kernel

theorem sevenRange_11 :
    allRange 1408 1536 sevenValid = true := by
  decide +kernel

theorem sevenRange_12 :
    allRange 1536 1664 sevenValid = true := by
  decide +kernel

theorem sevenRange_13 :
    allRange 1664 1792 sevenValid = true := by
  decide +kernel

end B0145.FourFactors
