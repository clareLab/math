module

public import B0145.FourFactors.Certificate.Representatives
public import B0145.FourFactors.Certificate.Cochains
public import B0145.FourFactors.Certificate.Cover1_0
public import B0145.FourFactors.Certificate.Cover2_0
public import B0145.FourFactors.Certificate.Cover3_0
public import B0145.FourFactors.Certificate.Cover4_0
public import B0145.FourFactors.Certificate.Cover5_0
public import B0145.FourFactors.Certificate.Cover6_0
public import B0145.FourFactors.Certificate.Cover6_1
public import B0145.FourFactors.Certificate.Cover7_0
public import B0145.FourFactors.Certificate.Cover7_1
public import B0145.FourFactors.Certificate.Cover7_2
public import B0145.FourFactors.Certificate.Cover7_3
public import B0145.FourFactors.Certificate.Cover7_4
public import B0145.FourFactors.Certificate.Cover7_5

@[expose] public section

namespace B0145.FourFactors

def representativeTable : ℕ → List ℕ
  | 1 => [orbitRepresentatives1_0]
  | 2 => [orbitRepresentatives2_0]
  | 3 => [orbitRepresentatives3_0]
  | 4 => [orbitRepresentatives4_0]
  | 5 => [orbitRepresentatives5_0, orbitRepresentatives5_1]
  | 6 => [orbitRepresentatives6_0, orbitRepresentatives6_1, orbitRepresentatives6_2,
    orbitRepresentatives6_3, orbitRepresentatives6_4, orbitRepresentatives6_5]
  | 7 => [orbitRepresentatives7_0, orbitRepresentatives7_1, orbitRepresentatives7_2,
    orbitRepresentatives7_3, orbitRepresentatives7_4, orbitRepresentatives7_5,
    orbitRepresentatives7_6, orbitRepresentatives7_7, orbitRepresentatives7_8,
    orbitRepresentatives7_9, orbitRepresentatives7_10, orbitRepresentatives7_11,
    orbitRepresentatives7_12, orbitRepresentatives7_13, orbitRepresentatives7_14,
    orbitRepresentatives7_15, orbitRepresentatives7_16, orbitRepresentatives7_17,
    orbitRepresentatives7_18, orbitRepresentatives7_19, orbitRepresentatives7_20,
    orbitRepresentatives7_21, orbitRepresentatives7_22, orbitRepresentatives7_23,
    orbitRepresentatives7_24, orbitRepresentatives7_25, orbitRepresentatives7_26,
    orbitRepresentatives7_27]
  | _ => []

def coverTable : ℕ → List ℕ
  | 1 => [coverEntries1_0]
  | 2 => [coverEntries2_0]
  | 3 => [coverEntries3_0]
  | 4 => [coverEntries4_0]
  | 5 => [coverEntries5_0, coverEntries5_1]
  | 6 => [coverEntries6_0, coverEntries6_1, coverEntries6_2, coverEntries6_3, coverEntries6_4]
  | 7 => [coverEntries7_0, coverEntries7_1, coverEntries7_2, coverEntries7_3, coverEntries7_4,
    coverEntries7_5, coverEntries7_6, coverEntries7_7, coverEntries7_8, coverEntries7_9,
    coverEntries7_10, coverEntries7_11, coverEntries7_12, coverEntries7_13, coverEntries7_14,
    coverEntries7_15, coverEntries7_16, coverEntries7_17, coverEntries7_18, coverEntries7_19,
    coverEntries7_20, coverEntries7_21, coverEntries7_22]
  | _ => []

def cochainTable : ℕ → List ℕ
  | 6 => [cochains6_0, cochains6_1, cochains6_2, cochains6_3, cochains6_4, cochains6_5]
  | 7 => [cochains7_0, cochains7_1, cochains7_2, cochains7_3, cochains7_4, cochains7_5,
    cochains7_6, cochains7_7, cochains7_8, cochains7_9, cochains7_10, cochains7_11,
    cochains7_12, cochains7_13, cochains7_14, cochains7_15, cochains7_16, cochains7_17,
    cochains7_18, cochains7_19, cochains7_20, cochains7_21, cochains7_22, cochains7_23,
    cochains7_24, cochains7_25, cochains7_26, cochains7_27]
  | _ => []

end B0145.FourFactors
