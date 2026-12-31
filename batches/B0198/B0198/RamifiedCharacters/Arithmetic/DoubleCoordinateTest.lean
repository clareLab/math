module

public import B0198.RamifiedCharacters.Algebra.DoubleCoordinates
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaFactorization

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative
open scoped Pointwise

theorem double_coordinate_test : Statements.DoubleCoordinateTest := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy V _ h4 a E hd
  refine ⟨fun h => ⟨h x, h y⟩, ?_⟩
  rintro ⟨ex, ey⟩
  have zero (f : D → V) (fx : f x = 0) (fy : f y = 0)
      (hf : ∀ g h, f (g * h) = f g + f h) (g : D) : f g = 0 := by
    let ρ : D →* Multiplicative V :=
      { toFun := fun t => ofAdd (f t)
        map_one' := by
          have h := hf 1 1
          rw [one_mul, left_eq_add] at h
          rw [h]; rfl
        map_mul' := fun t s => congrArg ofAdd (hf t s) }
    have ann (w : Multiplicative V) : w ^ (2 ^ 2 : ℕ) = 1 := by
      rw [show (2 ^ 2 : ℕ) = 2 * 2 from rfl, pow_mul]
      rw [sq, sq]
      exact congrArg ofAdd (h4 w.toAdd)
    have c := decomposition_automatic_continuity F L p P odd prime lies 2 ann ρ
    obtain ⟨i, j, h⟩ := (decomposition_image F L p P odd prime lies x y hx mx hy
      2 ann ρ c).2 g
    rw [show ρ x = 1 from congrArg ofAdd fx, show ρ y = 1 from congrArg ofAdd fy,
      one_pow, one_pow, one_mul] at h
    exact congrArg toAdd h
  let d := fun g => doubleCoordinates (E g)
  have he (g h : D) := double_coordinates_diff a E g h (hd g h)
  have fst (g : D) : (d g).1 = 0 := by
    refine zero (fun t => (d t).1) (congrArg Prod.fst ex) (congrArg Prod.fst ey) ?_ g
    intro t s
    rw [show d (t * s) = _ from he t s, double_coordinates_action h4]
    rfl
  have add (g h : D) : d (g * h) = d g + d h := by
    rw [show d (g * h) = _ from he g h, double_coordinates_action h4]
    dsimp only
    simp [show (doubleCoordinates (E h)).1 = 0 from fst h, d]
    exact Prod.ext (fst h).symm rfl
  intro g
  refine Prod.ext (fst g) (Prod.ext ?_ ?_)
  · exact zero (fun t => (d t).2.1) (by rw [show d x = 0 from ex]; rfl)
      (by rw [show d y = 0 from ey]; rfl)
      (by intro t s; rw [add]; rfl) g
  exact zero (fun t => (d t).2.2) (by rw [show d x = 0 from ex]; rfl)
    (by rw [show d y = 0 from ey]; rfl)
    (by intro t s; rw [add]; rfl) g

end B0198.RamifiedCharacters
