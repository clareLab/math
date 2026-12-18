module

public import B0017.SortedTriples

@[expose] public section

namespace B0017.Threshold
open B0017.Statements
open Finset
noncomputable section

def mask (m : Fin 128) (i : Label) := m.val.testBit i.val

scoped instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem covers (t : Label → Bool) : ∃ m, mask m = t := by
  let pack (u : Label → Bool) := ∑ i, (u i).toNat * 2^i.val
  have eq : ∀ m : Fin 128, pack (mask m) = m.val := by
    unfold pack
    decide +kernel
  have inj : Function.Injective mask := by
    intro x y he
    exact Fin.ext ((eq x).symm.trans ((congrArg pack he).trans (eq y)))
  have bij : Function.Bijective mask := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Label]⟩
  exact bij.2 t

def words : Fin 127 → ℕ :=
  ![
    38865492, 18192882, 25681601, 18152065, 27383854, 18173618, 30639610,
    18168816, 20747399, 29688723, 31463062, 18168725, 14173454, 23938321,
    19093103, 12387110, 25674398, 18144862, 14135192, 18135258, 25669540,
    18140004, 30605996, 18135202, 20730592, 12377513, 14135045, 12370310,
    25669442, 12375105, 19076296, 12370303, 26512347, 6629666, 33093488,
    6622463, 26526697, 6677630, 26521895, 6639214, 33100544, 6629519,
    33110148, 6639123, 26526599, 6643918, 26504990, 6622309, 33086285,
    6615260, 26488337, 6605705, 19904739, 6610402, 19899937, 6605649,
    26495393, 6615113, 26488190, 6605509, 19904641, 6612705, 13311495,
    6605502, 32310762, 35453671, 33917031, 23916866, 25703154, 18207232,
    38051497, 35463219, 38865345, 12394320, 14168659, 12403924, 37232658,
    18173520, 30622705, 29681513, 14144796, 35439265, 25664794, 29664909,
    38022685, 35434407, 19076394, 12370450, 14965791, 23909516, 38017792,
    18135111, 14139840, 23907108, 36370699, 35429507, 39689035, 6663280,
    26505144, 6622512, 26560311, 6644016, 33110239, 6622456, 26512200,
    6631920, 26521804, 6672737, 33114943, 6629512, 19916646, 6689537,
    39674629, 6620111, 33076730, 6605656, 33081427, 6620055, 39665018,
    6605600, 33086138, 6612712, 19899846, 6605537, 39672074, 6610304,
    26488183]

def unpack (n : ℕ) : Triple (ZMod 7) :=
  ((n%7 : ℕ), (n/7%7 : ℕ), (n/49%7 : ℕ))

def columns (m : Fin 127) : Label → Triple (ZMod 7) :=
  let z := words m
  ![(1, 0, 0), (0, 1, 0), unpack z, (0, 0, 1), unpack (z/343), unpack (z/117649), (1, 1, 1)]

def fullColumns : Label → Triple (ZMod 2) :=
  ![(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (1, 1, 1)]

theorem full_model : Model (mask 127) fullColumns := by decide +kernel

set_option maxHeartbeats 800000 in
theorem partial_models : ∀ m : Fin 127, Sorted (mask m.castSucc) (columns m) := by
  decide +kernel

theorem models (t : Label → Bool) :
    (∃ v : Label → Triple (ZMod 2), Model t v) ∨ (∃ v : Label → Triple (ZMod 7), Model t v) := by
  obtain ⟨m, rfl⟩ := covers t
  by_cases h : m.val < 127
  · exact Or.inr ⟨_, (partial_models ⟨m.val, h⟩).checked⟩
  · rw [show m = 127 by omega]
    exact Or.inl ⟨_, full_model⟩

end
end B0017.Threshold
