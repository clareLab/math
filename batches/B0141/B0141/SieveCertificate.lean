module

public import B0141.SieveTable

@[expose] public section

namespace B0141

def lowerDeficit (j : ℕ) : ℕ :=
  if 51*j < 3329 then 10^10
  else if 16*(2*j+42) < 4379 - j then 3*10^13
  else deficitBound (gridFloor (1000*(4379-j) - 1) (1000*(2*j+42)))

def lowerRatio (j : ℕ) : ℕ := 10^12 * lowerDeficit j / (10^18 - lowerDeficit j) + 1

def lowerMass (j : ℕ) : ℕ := 160000 * 10^6 * (2*j+41) / ((j+20)^2 * (j+21)^2) + 2

def upperRatio (j : ℕ) : ℕ := 10^24 / (10^18 - deficitBound (498 - j)) + 1

def upperWeight (j : ℕ) : ℕ := 2 * 10^6 * (430 - j) / (50 * (50+j)) + 1

theorem lowerRatio_spec :
    ∀ j < 380, 10^12 * lowerDeficit j < lowerRatio j * (10^18 - lowerDeficit j) := by
  decide +kernel

theorem lower_certificate :
    ((List.range 380).map fun j => lowerRatio j * lowerMass j).sum ≤ 8 * 10^15 := by
  decide +kernel

theorem upperRatio_spec :
    ∀ j < 430, 10^24 < upperRatio j * (10^18 - deficitBound (498 - j)) := by
  decide +kernel

theorem upper_certificate :
    ((List.range 430).map fun j => upperWeight j * upperRatio j).sum ≤ 31 * 10^12 := by
  decide +kernel

end B0141
