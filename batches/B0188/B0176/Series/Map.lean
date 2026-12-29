module

public import B0176.Series.Basic

@[expose] public section

noncomputable section

namespace B0176

namespace Series

universe u v w

variable {B : Type u} {C' : Type v} {X : Type w}

theorem coeff_map (f : B → C') (g : Series B X) (w : List X) :
    (map f g).coeff w = f (g.coeff w) := rfl

variable [Ring B] [Ring C']

def mapRingHom (f : B →+* C') : Series B X →+* Series C' X where
  toFun := map f
  map_one' := by
    ext w
    rw [coeff_map, coeff_one, coeff_one]
    split_ifs <;> simp
  map_mul' g h := by
    ext w
    simp only [coeff_map, coeff_mul, map_sum, map_mul]
  map_zero' := by
    ext w
    simp [coeff_map]
  map_add' g h := by
    ext w
    simp [coeff_map]

theorem mapRingHom_apply (f : B →+* C') (g : Series B X) : mapRingHom f g = map f g := rfl

theorem map_C (f : B →+* C') (b : B) : map f (C b : Series B X) = C (f b) := by
  ext w
  rw [coeff_map, coeff_C, coeff_C]
  split_ifs <;> simp

def restrictRingHom (J : Finset X) : Series B X →+* Series B J where
  toFun := restrict J
  map_one' := by
    ext w
    show (1 : Series B X).coeff (w.map Subtype.val) = (1 : Series B J).coeff w
    rw [coeff_one, coeff_one, List.length_map]
  map_mul' g h := by
    ext w
    show (g * h).coeff (w.map Subtype.val) = (restrict J g * restrict J h).coeff w
    rw [coeff_mul, coeff_mul, List.length_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.map_take, ← List.map_drop]
    rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictRingHom_apply (J : Finset X) (g : Series B X) :
    restrictRingHom J g = restrict J g := rfl

end Series

end B0176
