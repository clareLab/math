module

public import B0034.Basic.Rank
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements

variable {K : Type*} [Field K] {n : ℕ}

theorem isMonomial_of_perm (σ : Equiv.Perm (Fin n)) (w : Fin n → K) (hw : ∀ i, w i ≠ 0)
    (P : Matrix (Fin n) (Fin n) K) (hP : ∀ i j, P i j = if j = σ i then w i else 0) :
    IsMonomial P := by
  constructor
  · intro i
    refine ⟨σ i, ?_, fun j hj => ?_⟩
    · show P i (σ i) ≠ 0
      rw [hP, ite_eq_left rfl]
      exact hw i
    · change P i j ≠ 0 at hj
      by_contra hne
      rw [hP, ite_eq_right hne] at hj
      exact hj rfl
  · intro j
    refine ⟨σ.symm j, ?_, fun i hi => ?_⟩
    · show P (σ.symm j) j ≠ 0
      rw [hP, ite_eq_left (σ.apply_symm_apply j).symm]
      exact hw _
    · change P i j ≠ 0 at hi
      by_contra hne
      have h : ¬ j = σ i := fun h => hne (by rw [h, Equiv.symm_apply_apply])
      rw [hP, ite_eq_right h] at hi
      exact hi rfl

theorem exists_perm_of_isMonomial {P : Matrix (Fin n) (Fin n) K} (hP : IsMonomial P) :
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin n → K), (∀ i, w i ≠ 0) ∧
      ∀ i j, P i j = if j = σ i then w i else 0 := by
  choose f hf using fun i => (hP.1 i).exists
  have hinj : Function.Injective f := by
    intro i i' h
    exact (hP.2 (f i)).unique (hf i) (by rw [h]; exact hf i')
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun i => P i (f i),
    fun i => hf i, fun i j => ?_⟩
  rw [Equiv.ofBijective_apply]
  by_cases hj : j = f i
  · rw [ite_eq_left hj, hj]
  · rw [ite_eq_right hj]
    by_contra hne
    exact hj ((hP.1 i).unique hne (hf i))

theorem isMonomial_iff (P : Matrix (Fin n) (Fin n) K) : IsMonomial P ↔
    ∃ (σ : Equiv.Perm (Fin n)) (w : Fin n → K), (∀ i, w i ≠ 0) ∧
      ∀ i j, P i j = if j = σ i then w i else 0 :=
  ⟨exists_perm_of_isMonomial, fun ⟨σ, w, hw, hP⟩ => isMonomial_of_perm σ w hw P hP⟩

theorem eq_diagonal_submatrix_of_perm (σ : Equiv.Perm (Fin n)) (w : Fin n → K)
    (P : Matrix (Fin n) (Fin n) K) (hP : ∀ i j, P i j = if j = σ i then w i else 0) :
    P = (Matrix.diagonal w).submatrix id σ.symm := by
  ext i j
  rw [hP, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  by_cases h : j = σ i
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.symm_apply_apply])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', Equiv.apply_symm_apply])]

theorem isUnit_of_isMonomial {P : Matrix (Fin n) (Fin n) K} (hP : IsMonomial P) : IsUnit P := by
  obtain ⟨σ, w, hw, hPw⟩ := exists_perm_of_isMonomial hP
  rw [eq_diagonal_submatrix_of_perm σ w P hPw, Matrix.isUnit_iff_isUnit_det, Matrix.det_permute',
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ => hw i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [h]

theorem rank_of_isMonomial {P : Matrix (Fin n) (Fin n) K} (hP : IsMonomial P) : P.rank = n := by
  rw [Matrix.rank_of_isUnit P (isUnit_of_isMonomial hP), Fintype.card_fin]

theorem isMonomial_diagonal_submatrix (w : Fin n → K) (hw : ∀ i, w i ≠ 0)
    (σ : Equiv.Perm (Fin n)) : IsMonomial ((Matrix.diagonal w).submatrix id σ.symm) := by
  refine isMonomial_of_perm σ w hw _ fun i j => ?_
  rw [Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  by_cases h : j = σ i
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.symm_apply_apply])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', Equiv.apply_symm_apply])]

theorem orderIsoOfFin_symm_orderEmbOfFin {s : Finset (Fin n)} {r : ℕ} (h : s.card = r)
    (a : Fin r) : (s.orderIsoOfFin h).symm ⟨s.orderEmbOfFin h a, s.orderEmbOfFin_mem h a⟩ = a := by
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (coe_orderIsoOfFin_apply s h a).symm

theorem exists_isMonomial_extend {r : ℕ} (R S : Finset (Fin n)) (hR : R.card = r)
    (hS : S.card = r) (P₀ : Matrix (Fin r) (Fin r) K) (h₀ : IsMonomial P₀) :
    ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
      P.submatrix (R.orderEmbOfFin hR) (S.orderEmbOfFin hS) = P₀ := by
  classical
  obtain ⟨σ₀, w₀, hw₀, hP₀⟩ := exists_perm_of_isMonomial h₀
  obtain ⟨α, hα⟩ : ∃ α : {x // x ∈ R} ≃ {x // x ∈ S}, ∀ a,
      (α ⟨R.orderEmbOfFin hR a, R.orderEmbOfFin_mem hR a⟩ : Fin n) =
        S.orderEmbOfFin hS (σ₀ a) :=
    ⟨((R.orderIsoOfFin hR).toEquiv.symm.trans σ₀).trans (S.orderIsoOfFin hS).toEquiv, fun a => by
      show ((S.orderIsoOfFin hS) (σ₀ ((R.orderIsoOfFin hR).symm
        ⟨R.orderEmbOfFin hR a, R.orderEmbOfFin_mem hR a⟩)) : Fin n) = _
      rw [orderIsoOfFin_symm_orderEmbOfFin, coe_orderIsoOfFin_apply]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n),
      ∀ a, σ (R.orderEmbOfFin hR a) = S.orderEmbOfFin hS (σ₀ a) :=
    ⟨α.extendSubtype, fun a => by
      rw [Equiv.extendSubtype_apply_of_mem α _ (R.orderEmbOfFin_mem hR a)]
      exact hα a⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K, ∀ i, w i =
      if h : i ∈ R then w₀ ((R.orderIsoOfFin hR).symm ⟨i, h⟩) else 1 :=
    ⟨fun i => if h : i ∈ R then w₀ ((R.orderIsoOfFin hR).symm ⟨i, h⟩) else 1, fun _ => rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := fun i => by
    rw [hw i]
    by_cases h : i ∈ R
    · rw [dite_eq_left h]
      exact hw₀ _
    · rw [dite_eq_right h]
      exact one_ne_zero
  have hwR : ∀ a, w (R.orderEmbOfFin hR a) = w₀ a := fun a => by
    rw [hw, dite_eq_left (R.orderEmbOfFin_mem hR a), orderIsoOfFin_symm_orderEmbOfFin]
  refine ⟨Matrix.of fun i j => if j = σ i then w i else 0,
    isMonomial_of_perm σ w hw0 _ fun _ _ => rfl, ?_⟩
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  rw [hP₀, hσ, hwR]
  by_cases hb : b = σ₀ a
  · rw [ite_eq_left hb, ite_eq_left (by rw [hb])]
  · rw [ite_eq_right hb, ite_eq_right fun h => hb ((S.orderEmbOfFin hS).injective h)]

end B0034
