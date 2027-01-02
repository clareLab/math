module

public import B0189.Bounds
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

@[expose] public section

noncomputable section

namespace B0189

open Statements Module
open scoped ComplexOrder

theorem exists_isStarProjection_of_isIdempotentElem {A : Type} [CStarAlgebra A] {e : A}
    (he : IsIdempotentElem e) : ∃ p : A, IsStarProjection p ∧ p * e = e ∧ e * p = p := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  have hse : star e * star e = star e := by rw [← star_mul, he.eq]
  have hz : IsUnit (1 + star (e - star e) * (e - star e)) :=
    (isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg _)).isUnit
  have hz' : 1 + star (e - star e) * (e - star e) = 1 + star e * e + e * star e - e - star e := by
    simp only [star_sub, star_star, sub_mul, mul_sub, he.eq, hse]
    abel
  rw [hz'] at hz
  obtain ⟨u, hu⟩ := hz
  have h1 : e * ↑u = e * star e * e := by
    rw [hu]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, he.eq]
    abel
  have h2 : ↑u * e = e * star e * e := by
    rw [hu]
    simp only [add_mul, sub_mul, one_mul, mul_assoc, he.eq]
    abel
  have h3 : star e * ↑u = star e * e * star e := by
    rw [hu]
    simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hse]
    abel
  have h4 : ↑u * star e = star e * e * star e := by
    rw [hu]
    simp only [add_mul, sub_mul, one_mul, mul_assoc, hse]
    abel
  have hc1 : Commute e ↑u := h1.trans h2.symm
  have hc2 : Commute (e * star e) ↑u := by
    change e * star e * ↑u = ↑u * (e * star e)
    rw [mul_assoc, h3, ← mul_assoc (↑u : A) e (star e), h2]
    simp only [mul_assoc]
  have hc1' : Commute e ↑u⁻¹ := hc1.units_inv_right
  have hc2' : Commute (e * star e) ↑u⁻¹ := hc2.units_inv_right
  have hsu : star (↑u : A) = ↑u := by
    rw [hu]
    simp [star_sub, star_add, star_mul, add_sub_assoc]
    abel
  have hsv : star (↑u⁻¹ : A) = ↑u⁻¹ := by
    calc star (↑u⁻¹ : A) = star (↑u⁻¹ : A) * (↑u * ↑u⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = star (↑u * ↑u⁻¹ : A) * ↑u⁻¹ := by
          rw [star_mul, hsu, mul_assoc]
      _ = ↑u⁻¹ := by rw [Units.mul_inv, star_one, one_mul]
  refine ⟨e * star e * ↑u⁻¹, ?_, ?_, ?_⟩
  · have hpe : e * star e * ↑u⁻¹ * e = e := by
      rw [mul_assoc, ← hc1'.eq, ← mul_assoc, ← h1, mul_assoc, Units.mul_inv, mul_one]
    have hep : e * (e * star e * ↑u⁻¹) = e * star e * ↑u⁻¹ := by
      rw [← mul_assoc, ← mul_assoc, he.eq]
    refine ⟨?_, ?_⟩
    · change e * star e * ↑u⁻¹ * (e * star e * ↑u⁻¹) = e * star e * ↑u⁻¹
      calc e * star e * ↑u⁻¹ * (e * star e * ↑u⁻¹)
          = e * star e * ↑u⁻¹ * (e * (e * star e * ↑u⁻¹)) := by rw [hep]
        _ = e * star e * ↑u⁻¹ * e * (e * star e * ↑u⁻¹) := (mul_assoc _ _ _).symm
        _ = e * star e * ↑u⁻¹ := by rw [hpe, hep]
    · change star (e * star e * ↑u⁻¹) = e * star e * ↑u⁻¹
      rw [star_mul, hsv, star_mul, star_star, ← hc2'.eq]
  · rw [mul_assoc, ← hc1'.eq, ← mul_assoc, ← h1, mul_assoc, Units.mul_inv, mul_one]
  · rw [← mul_assoc, ← mul_assoc, he.eq]

@[reducible] def matrixAlgebra (A : Type) [CStarAlgebra A] (m : ℕ) :
    CStarAlgebra (CStarMatrix (Fin m) (Fin m) A) :=
  letI := CStarAlgebra.spectralOrder A
  letI := CStarAlgebra.spectralOrderedRing A
  inferInstance

attribute [local instance] matrixAlgebra

def matrixTracialState {A : Type} [CStarAlgebra A] (τ : TracialState A) (m : ℕ) (hm : 0 < m) :
    TracialState (CStarMatrix (Fin m) (Fin m) A) where
  toLinearMap :=
    { toFun := fun X => (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, τ.toLinearMap (X i i)
      map_add' := fun X Y => by
        simp [CStarMatrix.add_apply, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c X => by
        simp [CStarMatrix.smul_apply, Finset.mul_sum, mul_left_comm] }
  map_one := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [CStarMatrix.one_apply_eq, τ.map_one]
    field_simp
  nonneg := fun X => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine mul_nonneg (Complex.zero_le_real.2 (by positivity)) (Finset.sum_nonneg fun i _ => ?_)
    rw [CStarMatrix.mul_apply, map_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [CStarMatrix.star_apply]
    exact τ.nonneg _
  map_mul_comm := fun X Y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, CStarMatrix.mul_apply, map_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => τ.map_mul_comm _ _

theorem matrixTracialState_apply {A : Type} [CStarAlgebra A] (τ : TracialState A) (m : ℕ)
    (hm : 0 < m) (X : CStarMatrix (Fin m) (Fin m) A) :
    (matrixTracialState τ m hm).toLinearMap X =
      (((m : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, τ.toLinearMap (X i i) := rfl

def tracialValues (G : Graph) : Set ℝ :=
  {c | 0 < c ∧ ∃ (A : Type) (_ : CStarAlgebra A) (τ : TracialState A) (P : Fin G.n → A),
    (∀ v, IsStarProjection (P v) ∧ τ.toLinearMap (P v) = ((c⁻¹ : ℝ) : ℂ)) ∧
    ∀ v w, ¬ G.rel v w → P v * P w = 0}

theorem complementTracialRank_eq (G : Graph) :
    complementTracialRank G = sInf (tracialValues G) := rfl

theorem tracialValues_bddBelow (G : Graph) : BddBelow (tracialValues G) :=
  ⟨0, fun _ hc => hc.1.le⟩

def averageState (N : ℕ) (hN : 0 < N) : TracialState (Fin N → ℂ) where
  toLinearMap :=
    { toFun := fun f => (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f => by simp [Finset.mul_sum, mul_left_comm] }
  map_one := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp
    field_simp
  nonneg := fun f => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    exact mul_nonneg (Complex.zero_le_real.2 (by positivity))
      (Finset.sum_nonneg fun i _ => star_mul_self_nonneg (f i))
  map_mul_comm := fun f g => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, mul_comm]

theorem mem_tracialValues_of_map {G : Graph} {N : ℕ} (hN : 0 < N) (f : Fin G.n → Fin N)
    (hf : ∀ v w, ¬ G.rel v w → f v ≠ f w) : (N : ℝ) ∈ tracialValues G := by
  classical
  refine ⟨by exact_mod_cast hN, Fin N → ℂ, inferInstance, averageState N hN,
    fun v => (Pi.single (f v) (1 : ℂ) : Fin N → ℂ), fun v => ⟨?_, ?_⟩, fun v w h => ?_⟩
  · refine ⟨?_, ?_⟩
    · change (Pi.single (f v) (1 : ℂ) : Fin N → ℂ) * Pi.single (f v) (1 : ℂ) =
        Pi.single (f v) (1 : ℂ)
      rw [← Pi.single_mul, one_mul]
    · change star (Pi.single (f v) (1 : ℂ) : Fin N → ℂ) = Pi.single (f v) (1 : ℂ)
      ext i
      by_cases hi : i = f v <;> simp [hi]
  · simp [averageState, Pi.single_apply]
  · ext i
    by_cases hi : i = f v
    · subst hi
      simp [Ne.symm (hf v w h)]
    · simp [Pi.single_apply, hi]

theorem tracialValues_nonempty (G : Graph) : (tracialValues G).Nonempty :=
  ⟨_, mem_tracialValues_of_map (Nat.succ_pos G.n) Fin.castSucc fun v w h hvw => h (by
      rw [← Fin.castSucc_injective _ hvw]
      exact G.refl v)⟩

end B0189

end
