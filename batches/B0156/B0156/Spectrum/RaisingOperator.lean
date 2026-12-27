module

public import B0156.Comparison.ExchangeEnergy
public import B0156.Spectrum.EigenvalueCount

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

def raisingOperator : (Config n → ℂ) →ₗ[ℂ] (Config n → ℂ) where
  toFun ψ X := ∑ i ∈ X, ψ (X.erase i)
  map_add' ψ φ := by
    ext X
    simp [sum_add_distrib]
  map_smul' c ψ := by
    ext X
    simp [mul_sum]

def loweringOperator : (Config n → ℂ) →ₗ[ℂ] (Config n → ℂ) where
  toFun ψ X := ∑ i ∈ Xᶜ, ψ (insert i X)
  map_add' ψ φ := by
    ext X
    simp [sum_add_distrib]
  map_smul' c ψ := by
    ext X
    simp [mul_sum]

lemma raisingOperator_apply (ψ : Config n → ℂ) (X : Config n) :
    raisingOperator ψ X = ∑ i ∈ X, ψ (X.erase i) := rfl

lemma loweringOperator_apply (ψ : Config n → ℂ) (X : Config n) :
    loweringOperator ψ X = ∑ i ∈ Xᶜ, ψ (insert i X) := rfl

lemma sum_compl_eq_sum_ite {M : Type*} [AddCommMonoid M] (X : Config n) (f : Fin n → M) :
    ∑ i ∈ Xᶜ, f i = ∑ i, if i ∉ X then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp

lemma sum_mem_eq_sum_ite {M : Type*} [AddCommMonoid M] (X : Config n) (f : Fin n → M) :
    ∑ i ∈ X, f i = ∑ i, if i ∈ X then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp

lemma sum_insert_eq_sum_erase {M : Type*} [AddCommMonoid M] (i : Fin n)
    (g : Config n → Config n → M) :
    ∑ X ∈ univ.filter (fun X : Config n => i ∉ X), g (insert i X) X =
      ∑ Y ∈ univ.filter (fun Y : Config n => i ∈ Y), g Y (Y.erase i) := by
  refine sum_nbij' (insert i) (fun Y => Y.erase i) ?_ ?_ ?_ ?_ ?_
  · intro X _
    simp
  · intro Y _
    simp
  · intro X hX
    exact erase_insert (mem_filter.mp hX).2
  · intro Y hY
    exact insert_erase (mem_filter.mp hY).2
  · intro X hX
    rw [erase_insert (mem_filter.mp hX).2]

lemma star_loweringOperator_dotProduct (φ ψ : Config n → ℂ) :
    star (loweringOperator φ) ⬝ᵥ ψ = star φ ⬝ᵥ raisingOperator ψ := by
  have h1 : star (loweringOperator φ) ⬝ᵥ ψ =
      ∑ i, ∑ X ∈ univ.filter (fun X : Config n => i ∉ X), star (φ (insert i X)) * ψ X := by
    have e : ∀ X : Config n, star (loweringOperator φ X) * ψ X =
        ∑ i, if i ∉ X then star (φ (insert i X)) * ψ X else 0 := fun X => by
      rw [loweringOperator_apply, star_sum, sum_mul, sum_compl_eq_sum_ite]
    simp only [dotProduct, Pi.star_apply]
    rw [sum_congr rfl fun X _ => e X, sum_comm]
    exact sum_congr rfl fun i _ => (sum_filter _ _).symm
  have h2 : star φ ⬝ᵥ raisingOperator ψ =
      ∑ i, ∑ Y ∈ univ.filter (fun Y : Config n => i ∈ Y), star (φ Y) * ψ (Y.erase i) := by
    have e : ∀ Y : Config n, star (φ Y) * raisingOperator ψ Y =
        ∑ i, if i ∈ Y then star (φ Y) * ψ (Y.erase i) else 0 := fun Y => by
      rw [raisingOperator_apply, mul_sum, sum_mem_eq_sum_ite]
    simp only [dotProduct, Pi.star_apply]
    rw [sum_congr rfl fun Y _ => e Y, sum_comm]
    exact sum_congr rfl fun i _ => (sum_filter _ _).symm
  rw [h1, h2]
  exact sum_congr rfl fun i _ => sum_insert_eq_sum_erase i (fun Y X => star (φ Y) * ψ X)

lemma star_dotProduct_swap {ι : Type*} [Fintype ι] (x y : ι → ℂ) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma star_raisingOperator_dotProduct (φ ψ : Config n → ℂ) :
    star (raisingOperator φ) ⬝ᵥ ψ = star φ ⬝ᵥ loweringOperator ψ := by
  rw [← star_dotProduct_swap ψ, ← star_loweringOperator_dotProduct, star_dotProduct_swap]

lemma loweringOperator_raisingOperator_apply (φ : Config n → ℂ) (X : Config n) :
    loweringOperator (raisingOperator φ) X + (X.card : ℂ) * φ X =
      raisingOperator (loweringOperator φ) X + (Xᶜ.card : ℂ) * φ X := by
  set T := ∑ i ∈ Xᶜ, ∑ j ∈ X, φ (insert i (X.erase j))
  have h1 : loweringOperator (raisingOperator φ) X = (Xᶜ.card : ℂ) * φ X + T := by
    rw [loweringOperator_apply]
    have : ∀ i ∈ Xᶜ, raisingOperator φ (insert i X) =
        φ X + ∑ j ∈ X, φ (insert i (X.erase j)) := by
      intro i hi
      have hiX : i ∉ X := mem_compl.mp hi
      rw [raisingOperator_apply, sum_insert hiX, erase_insert hiX]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun h => hiX (by rw [h]; exact hj)
      rw [erase_insert_of_ne hij]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h2 : raisingOperator (loweringOperator φ) X = (X.card : ℂ) * φ X + T := by
    rw [raisingOperator_apply]
    have : ∀ j ∈ X, loweringOperator φ (X.erase j) =
        φ X + ∑ i ∈ Xᶜ, φ (insert i (X.erase j)) := by
      intro j hj
      rw [loweringOperator_apply, compl_erase, sum_insert (fun h => (mem_compl.mp h) hj),
        insert_erase hj]
    rw [sum_congr rfl this, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  rw [h1, h2]
  ring

noncomputable def sqNorm {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)

lemma sqNorm_nonneg {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : 0 ≤ sqNorm ψ :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma re_star_dotProduct_eq_sqNorm {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ ψ).re = sqNorm ψ := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self, sqNorm]

lemma eq_zero_of_sqNorm_eq_zero {ι : Type*} [Fintype ι] {ψ : ι → ℂ} (h : sqNorm ψ = 0) :
    ψ = 0 := by
  ext x
  have h1 := (sum_eq_zero_iff_of_nonneg fun x _ => Complex.normSq_nonneg (ψ x)).mp h x
    (mem_univ x)
  simpa using h1

lemma sqNorm_sub_eq_of_dotProduct {ι : Type*} [Fintype ι] {ψ : ι → ℂ}
    (h : (star ψ ⬝ᵥ ψ).re ≤ 0) : ψ = 0 := by
  rw [re_star_dotProduct_eq_sqNorm] at h
  exact eq_zero_of_sqNorm_eq_zero (le_antisymm h (sqNorm_nonneg ψ))

lemma re_star_dotProduct_le {ι : Type*} [Fintype ι] (ψ χ : ι → ℂ)
    (h : 0 ≤ (star ψ ⬝ᵥ χ).re) : (star ψ ⬝ᵥ χ).re ^ 2 ≤ sqNorm ψ * sqNorm χ := by
  have h1 : (star ψ ⬝ᵥ χ).re ≤ ∑ x, ‖ψ x‖ * ‖χ x‖ := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine sum_le_sum fun x _ => ?_
    calc (star (ψ x) * χ x).re ≤ ‖star (ψ x) * χ x‖ := Complex.re_le_norm _
      _ = ‖ψ x‖ * ‖χ x‖ := by rw [norm_mul, norm_star]
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun x => ‖ψ x‖) (fun x => ‖χ x‖)
  have h3 : ∀ φ : ι → ℂ, ∑ x, ‖φ x‖ ^ 2 = sqNorm φ := fun φ =>
    sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq (φ x)).symm
  rw [h3, h3] at h2
  exact (pow_le_pow_left₀ h h1 2).trans h2

lemma sqNorm_raisingOperator (φ : Config n → ℂ) :
    sqNorm (raisingOperator φ) + ∑ X, (X.card : ℝ) * Complex.normSq (φ X) =
      sqNorm (loweringOperator φ) + ∑ X, (Xᶜ.card : ℝ) * Complex.normSq (φ X) := by
  have h1 : sqNorm (raisingOperator φ) = (star φ ⬝ᵥ loweringOperator (raisingOperator φ)).re := by
    rw [← star_raisingOperator_dotProduct, re_star_dotProduct_eq_sqNorm]
  have h2 : sqNorm (loweringOperator φ) = (star φ ⬝ᵥ raisingOperator (loweringOperator φ)).re := by
    rw [← star_loweringOperator_dotProduct, re_star_dotProduct_eq_sqNorm]
  have h3 : ∀ c : Config n → ℕ, (star φ ⬝ᵥ fun X => (c X : ℂ) * φ X).re =
      ∑ X, (c X : ℝ) * Complex.normSq (φ X) := fun c => by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_left_comm, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, re_star_mul_self]
  have key : loweringOperator (raisingOperator φ) + (fun X => (X.card : ℂ) * φ X) =
      raisingOperator (loweringOperator φ) + (fun X => (Xᶜ.card : ℂ) * φ X) := by
    ext X
    exact loweringOperator_raisingOperator_apply φ X
  have := congrArg (fun χ => (star φ ⬝ᵥ χ).re) key
  simp only [dotProduct_add, Complex.add_re] at this
  rw [h1, h2, ← h3 (fun X => X.card), ← h3 (fun X => Xᶜ.card)]
  exact this

lemma sum_ite_not_mem_and (U : Config n) (i : Fin n) (c : ℝ) :
    ∑ j, (if i ∉ U ∧ j ∉ U then c else 0) = if i ∉ U then c * (Uᶜ.card : ℝ) else 0 := by
  by_cases hiU : i ∈ U
  · simp [hiU]
  · simp only [hiU, not_false_eq_true, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (univ.filter fun j => j ∉ U) = Uᶜ := by
      ext j
      simp
    rw [this]
    ring

lemma sum_ite_mem_card (X : Config n) (c : ℝ) :
    ∑ i, (if i ∈ X then c else 0) = (X.card : ℝ) * c := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (univ.filter fun i => i ∈ X) = X := by
    ext i
    simp
  rw [this]

lemma sum_exchangeEnergy_one (ψ : Config n → ℂ) :
    ∑ i, ∑ j, exchangeEnergy (fun _ => 1) ψ i j =
      2 * ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (ψ X) -
        2 * sqNorm (loweringOperator ψ) := by
  have hpt : ∀ i j U, (if i ∉ U ∧ j ∉ U then
      Complex.normSq (ψ (insert i U) - ψ (insert j U)) else 0) =
      (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert i U)) else 0) +
        (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert j U)) else 0) -
        2 * (if i ∉ U ∧ j ∉ U then
          (ψ (insert i U) * (starRingEnd ℂ) (ψ (insert j U))).re else 0) := fun i j U => by
    split_ifs
    · rw [Complex.normSq_sub]
    · ring
  have hA : ∑ i, ∑ j, ∑ U, (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert i U)) else 0) =
      ∑ X, (X.card : ℝ) * (Xᶜ.card + 1) * Complex.normSq (ψ X) := by
    have e1 : ∀ i, ∑ j, ∑ U, (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert i U)) else 0) =
        ∑ U ∈ univ.filter (fun U : Config n => i ∉ U),
          Complex.normSq (ψ (insert i U)) * (Uᶜ.card : ℝ) := fun i => by
      rw [sum_comm, sum_filter]
      exact sum_congr rfl fun U _ => sum_ite_not_mem_and U i _
    have e2 : ∀ i, ∑ U ∈ univ.filter (fun U : Config n => i ∉ U),
        Complex.normSq (ψ (insert i U)) * (Uᶜ.card : ℝ) =
        ∑ Y ∈ univ.filter (fun Y : Config n => i ∈ Y),
          ((Yᶜ.card : ℝ) + 1) * Complex.normSq (ψ Y) := fun i => by
      rw [sum_insert_eq_sum_erase i (fun Y X => Complex.normSq (ψ Y) * (Xᶜ.card : ℝ))]
      refine sum_congr rfl fun Y hY => ?_
      have hiY : i ∈ Y := (mem_filter.mp hY).2
      rw [compl_erase, card_insert_of_notMem (fun h => (mem_compl.mp h) hiY)]
      push_cast
      ring
    simp_rw [e1, e2, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun X _ => ?_
    rw [sum_ite_mem_card]
    ring
  have hB : ∑ i, ∑ j, ∑ U, (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert j U)) else 0) =
      ∑ i, ∑ j, ∑ U, (if i ∉ U ∧ j ∉ U then Complex.normSq (ψ (insert i U)) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun U _ => ?_
    by_cases h1 : i ∈ U <;> by_cases h2 : j ∈ U <;> simp [h1, h2]
  have e : ∀ U, Complex.normSq (loweringOperator ψ U) = ∑ i, ∑ j, (if i ∉ U ∧ j ∉ U then
      (ψ (insert i U) * (starRingEnd ℂ) (ψ (insert j U))).re else 0) := by
    intro U
    rw [loweringOperator_apply, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
      map_sum, sum_mul_sum, Complex.re_sum, sum_compl_eq_sum_ite]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ U
    · simp [hi]
    · simp only [hi, not_false_eq_true, true_and, ite_true]
      rw [Complex.re_sum, sum_compl_eq_sum_ite]
  have hR : ∑ i, ∑ j, ∑ U, (if i ∉ U ∧ j ∉ U then
      (ψ (insert i U) * (starRingEnd ℂ) (ψ (insert j U))).re else 0) =
      sqNorm (loweringOperator ψ) := by
    calc _ = ∑ i, ∑ U, ∑ j, (if i ∉ U ∧ j ∉ U then
            (ψ (insert i U) * (starRingEnd ℂ) (ψ (insert j U))).re else 0) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ U, ∑ i, ∑ j, (if i ∉ U ∧ j ∉ U then
            (ψ (insert i U) * (starRingEnd ℂ) (ψ (insert j U))).re else 0) := sum_comm
      _ = _ := by
          unfold sqNorm
          exact sum_congr rfl fun U _ => (e U).symm
  simp only [exchangeEnergy, Complex.ofReal_one, one_mul]
  simp_rw [hpt]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hB, hA, hR]
  ring

end B0156
