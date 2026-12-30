module

public import B0193.Arithmetic.SmallDiscriminantKernel
public import B0193.Arithmetic.SinglePrimeLayers
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

public section

open NumberField

namespace B0193

theorem gaussian_towers : Statements.GaussianTowers := by
  intro p d hp K Ω _ _ _ _ _ _ G
  have hK : Module.finrank ℚ K = 2 := by
    rw [IsCyclotomicExtension.Rat.finrank 4 K]
    decide
  have hD : (discr K).natAbs ≤ 2 ^ Module.finrank ℚ K := by
    have he := IsCyclotomicExtension.Rat.discr_prime_pow_succ 2 1 K
    rw [he, hK]
    decide
  have hb := small_discriminant_kernel p K Ω (le_of_eq hK.symm) hD
  refine ⟨hb, ?_⟩
  intro π cπ sπ P _ hP
  exact ⟨((single_prime_ramification p d K Ω π cπ sπ P hP).mp hb).1,
    single_prime_layers p d K Ω π cπ sπ P hP hb⟩

end B0193
