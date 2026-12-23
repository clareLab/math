module

public import B0077.Measurement.Schmidt

@[expose] public section

namespace B0077

open Matrix
open scoped ComplexOrder

section Composite

variable {k r : ℕ}

def compositeMatrix (C : Fin k → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix ((Fin k × Fin 2) ⊕ Fin r) ((Fin k × Fin 2) ⊕ Fin r) ℂ
  | Sum.inl p, Sum.inl q => if p.1 = q.1 then C p.1 p.2 q.2 else 0
  | Sum.inr i, Sum.inr j => if i = j then 1 else 0
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr _, Sum.inl _ => 0

theorem compositeMatrix_mul_conjTranspose (C : Fin k → Matrix (Fin 2) (Fin 2) ℂ)
    (hC : ∀ g, C g * (C g)ᴴ = 1) :
    compositeMatrix (r := r) C * (compositeMatrix C)ᴴ = 1 := by
  ext (⟨g, a⟩ | i) (⟨g', b⟩ | j)
  · by_cases hg : g = g'
    · subst hg
      have h := congrFun (congrFun (hC g) a) b
      simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at h
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, compositeMatrix,
        Matrix.one_apply, Fin.sum_univ_two] using h
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, compositeMatrix,
        hg, Ne.symm hg]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, compositeMatrix]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, compositeMatrix]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, compositeMatrix, Matrix.one_apply]

abbrev outcomeIndex (d : ℕ) := (Fin (d / 2) × Fin 2) ⊕ Fin (d % 2)

def outcomeEquiv (d : ℕ) : outcomeIndex d ≃ Fin d :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (Nat.div_add_mod' d 2))

theorem outcomeEquiv_inl (d : ℕ) (g : Fin (d / 2)) (a : Fin 2) :
    ((outcomeEquiv d (Sum.inl (g, a)) : Fin d) : ℕ) = 2 * g + a := by
  simp [outcomeEquiv]
  ring

theorem outcomeEquiv_inr (d : ℕ) (i : Fin (d % 2)) :
    ((outcomeEquiv d (Sum.inr i) : Fin d) : ℕ) = d / 2 * 2 + i := by
  simp [outcomeEquiv]

end Composite

section Schmidt

variable {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)

noncomputable def sortedPosition : outcomeIndex (D 0) ≃ Fin (D 0) :=
  (outcomeEquiv (D 0)).trans (sortPerm (posSemidef_siteMarginal ψ).1 (Equiv.refl _))

noncomputable def sortedEigenvalue (j : ℕ) : ℝ :=
  if h : j < D 0 then (posSemidef_siteMarginal ψ).1.eigenvalues
    (sortPerm (posSemidef_siteMarginal ψ).1 (Equiv.refl _) ⟨j, h⟩) else 0

theorem sortedEigenvalue_nonneg (j : ℕ) : 0 ≤ sortedEigenvalue ψ j := by
  unfold sortedEigenvalue
  split_ifs
  · exact (posSemidef_siteMarginal ψ).eigenvalues_nonneg _
  · exact le_rfl

theorem antitone_sortedEigenvalue : Antitone (sortedEigenvalue ψ) := by
  intro i j hij
  unfold sortedEigenvalue
  by_cases hj : j < D 0
  · have hi : i < D 0 := lt_of_le_of_lt hij hj
    simp only [hj, hi, ↓reduceDIte]
    exact antitone_eigenvalues_sortPerm (posSemidef_siteMarginal ψ).1 (Equiv.refl _)
      (Fin.mk_le_mk.mpr hij)
  · simp only [hj, ↓reduceDIte]
    split_ifs
    · exact (posSemidef_siteMarginal ψ).eigenvalues_nonneg _
    · exact le_rfl

theorem eigenvalues_sortedPosition (c : outcomeIndex (D 0)) :
    (posSemidef_siteMarginal ψ).1.eigenvalues (sortedPosition ψ c) =
      sortedEigenvalue ψ (outcomeEquiv (D 0) c) := by
  simp [sortedEigenvalue, sortedPosition]

theorem sum_sortedEigenvalue (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ j ∈ Finset.range (D 0), sortedEigenvalue ψ j = 1 := by
  have h := re_trace_eq_sum_eigenvalues (posSemidef_siteMarginal ψ).1
  rw [trace_siteMarginal, hψ, Complex.one_re] at h
  calc ∑ j ∈ Finset.range (D 0), sortedEigenvalue ψ j
      = ∑ j : Fin (D 0), sortedEigenvalue ψ j := Finset.sum_range _
    _ = ∑ j : Fin (D 0), (posSemidef_siteMarginal ψ).1.eigenvalues
        (sortPerm (posSemidef_siteMarginal ψ).1 (Equiv.refl _) j) :=
        Finset.sum_congr rfl fun j _ => by simp [sortedEigenvalue]
    _ = 1 := (Equiv.sum_comp (sortPerm (posSemidef_siteMarginal ψ).1 (Equiv.refl _)) _).trans h.symm

noncomputable def schmidtVector (c : outcomeIndex (D 0)) :
    (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  measurementVector ψ
    (fun x => ((posSemidef_siteMarginal ψ).1.eigenvectorUnitary : Matrix _ _ ℂ) x
      (sortedPosition ψ c))

theorem star_schmidtVector_dotProduct (c c' : outcomeIndex (D 0)) :
    star (schmidtVector ψ c') ⬝ᵥ schmidtVector ψ c =
      if c = c' then (sortedEigenvalue ψ (outcomeEquiv (D 0) c) : ℂ) else 0 := by
  rw [schmidtVector, schmidtVector, star_measurementVector_dotProduct,
    star_dotProduct_mulVec_eigenvectorUnitary]
  by_cases h : c = c'
  · subst h
    simp [eigenvalues_sortedPosition]
  · simp [h, (sortedPosition ψ).injective.ne h]

noncomputable def compositeBasis (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (D 0)) (Fin (D 0)) ℂ :=
  ((posSemidef_siteMarginal ψ).1.eigenvectorUnitary : Matrix _ _ ℂ).submatrix id
      (sortedPosition ψ) *
    (compositeMatrix C).submatrix id (outcomeEquiv (D 0)).symm

theorem compositeBasis_mul_conjTranspose (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (hC : ∀ g, C g * (C g)ᴴ = 1) :
    compositeBasis ψ C * (compositeBasis ψ C)ᴴ = 1 := by
  rw [compositeBasis, conjTranspose_mul, conjTranspose_submatrix, conjTranspose_submatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((compositeMatrix C).submatrix _ _),
    submatrix_mul_equiv, compositeMatrix_mul_conjTranspose C hC, submatrix_id_id,
    Matrix.one_mul, submatrix_mul_equiv, submatrix_id_id]
  exact Matrix.mem_unitaryGroup_iff.mp (posSemidef_siteMarginal ψ).1.eigenvectorUnitary.2

theorem postMeasurementVector_compositeBasis (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (c : outcomeIndex (D 0)) :
    postMeasurementVector ψ (compositeBasis ψ C) (outcomeEquiv (D 0) c) =
      ∑ c', star (compositeMatrix C c' c) • schmidtVector ψ c' := by
  rw [postMeasurementVector_eq]
  have h : (fun x => compositeBasis ψ C x (outcomeEquiv (D 0) c)) = fun x =>
      ∑ c', ((posSemidef_siteMarginal ψ).1.eigenvectorUnitary : Matrix _ _ ℂ) x
        (sortedPosition ψ c') * compositeMatrix C c' c := by
    ext x
    simp [compositeBasis, Matrix.mul_apply]
  rw [h, measurementVector_sum]
  rfl

theorem postMeasurementVector_inl (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (g : Fin (D 0 / 2)) (a : Fin 2) :
    postMeasurementVector ψ (compositeBasis ψ C) (outcomeEquiv (D 0) (Sum.inl (g, a))) =
      star (C g 0 a) • schmidtVector ψ (Sum.inl (g, 0)) +
        star (C g 1 a) • schmidtVector ψ (Sum.inl (g, 1)) := by
  rw [postMeasurementVector_compositeBasis]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, compositeMatrix, Fin.sum_univ_two,
    apply_ite (starRingEnd ℂ), ite_smul]

theorem postMeasurementVector_inr (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin (D 0 % 2)) :
    postMeasurementVector ψ (compositeBasis ψ C) (outcomeEquiv (D 0) (Sum.inr i)) =
      schmidtVector ψ (Sum.inr i) := by
  rw [postMeasurementVector_compositeBasis]
  simp [Fintype.sum_sum_type, compositeMatrix]

theorem sum_star_siteSlice_dotProduct :
    ∑ x, star (siteSlice ψ x) ⬝ᵥ siteSlice ψ x = star ψ ⬝ᵥ ψ := by
  rw [dotProduct, ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_star_postMeasurementVector_dotProduct (hψ : star ψ ⬝ᵥ ψ = 1)
    (B : Matrix (Fin (D 0)) (Fin (D 0)) ℂ) (hB : B * Bᴴ = 1) :
    ∑ z, (star (postMeasurementVector ψ B z) ⬝ᵥ postMeasurementVector ψ B z).re = 1 := by
  have h := congrArg trace (sum_reducedState_postMeasurementVector ψ B hB ∅)
  simp only [trace_sum, trace_reducedState] at h
  rw [← Complex.re_sum, h, sum_star_siteSlice_dotProduct, hψ, Complex.one_re]

end Schmidt

section Concavity

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem sum_mul_vonNeumannEntropy_le {Z : Type*} [Fintype Z] (Q : Z → Matrix n n ℂ)
    (hQ : ∀ z, (Q z).PosSemidef) (P : Z → ℝ) (htr : ∀ z, (Q z).trace = P z) :
    ∑ z, P z * vonNeumannEntropy ((((P z)⁻¹ : ℝ) : ℂ) • Q z) ≤
      (∑ z, P z) * vonNeumannEntropy ((((∑ z, P z)⁻¹ : ℝ) : ℂ) • ∑ z, Q z) := by
  classical
  have hP : ∀ z, 0 ≤ P z := fun z => by
    have h := congrArg Complex.re (htr z)
    rw [Complex.ofReal_re, re_trace_eq_sum_eigenvalues (hQ z).1] at h
    rw [← h]
    exact Finset.sum_nonneg fun k _ => (hQ z).eigenvalues_nonneg k
  have hQ0 : ∀ z, P z = 0 → Q z = 0 := fun z h =>
    (hQ z).trace_eq_zero_iff.mp (by rw [htr z, h, Complex.ofReal_zero])
  set T := ∑ z, P z
  by_cases hT : T = 0
  · have h0 : ∀ z, P z = 0 := fun z =>
      (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hP z).mp hT z (Finset.mem_univ z)
    rw [hT, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun z _ => by rw [h0 z, zero_mul])
  have hTpos : 0 < T := lt_of_le_of_ne (Finset.sum_nonneg fun z _ => hP z) (Ne.symm hT)
  have hsub : ∀ f : Z → ℝ, (∀ z, P z = 0 → f z = 0) →
      ∑ z, f z = ∑ z : {z // P z ≠ 0}, f z := fun f hf => by
    have h2 : ∑ z : {z // ¬P z ≠ 0}, f z = 0 :=
      Finset.sum_eq_zero fun z _ => hf z (not_not.mp z.2)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z => P z ≠ 0) f, h2, add_zero]
  have hsubQ : ∑ z, Q z = ∑ z : {z // P z ≠ 0}, Q z := by
    have h2 : ∑ z : {z // ¬P z ≠ 0}, Q z = 0 :=
      Finset.sum_eq_zero fun z _ => hQ0 z (not_not.mp z.2)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun z => P z ≠ 0) Q, h2, add_zero]
  have hρ : ∀ z : {z // P z ≠ 0}, ((((P z)⁻¹ : ℝ) : ℂ) • Q z).PosSemidef := fun z =>
    (hQ z).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (hP z)))
  have hρtr : ∀ z : {z // P z ≠ 0}, ((((P z)⁻¹ : ℝ) : ℂ) • Q z).trace = 1 := fun z => by
    rw [trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ z.2,
      Complex.ofReal_one]
  have hp : ∑ z : {z // P z ≠ 0}, P z / T = 1 := by
    rw [← Finset.sum_div, ← hsub P fun z h => h, div_self hT]
  have hσ : (((T⁻¹ : ℝ) : ℂ) • ∑ z, Q z).IsHermitian :=
    ((posSemidef_sum _ fun z _ => hQ z).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr hTpos.le))).1
  have hbar : ∑ z : {z // P z ≠ 0}, ((P z / T : ℝ) : ℂ) • ((((P z)⁻¹ : ℝ) : ℂ) • Q z) =
      ((T⁻¹ : ℝ) : ℂ) • ∑ z, Q z := by
    rw [hsubQ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp [z.2]
  have h := sum_mul_hellingerDistance_sq_le_mul_vonNeumannEntropy _ hρ hρtr
    (fun z => P z / T) (fun z => div_nonneg (hP z) hTpos.le) hp hσ hbar
  have h0 : 0 ≤ ∑ z : {z // P z ≠ 0}, P z / T * hellingerDistance (hρ z).1 hσ ^ 2 :=
    Finset.sum_nonneg fun z _ => mul_nonneg (div_nonneg (hP z) hTpos.le) (sq_nonneg _)
  have hl := Real.log_pos one_lt_two
  have key : ∑ z : {z // P z ≠ 0}, P z / T *
      vonNeumannEntropy ((((P z)⁻¹ : ℝ) : ℂ) • Q z) ≤
        vonNeumannEntropy (((T⁻¹ : ℝ) : ℂ) • ∑ z, Q z) := by
    have h1 := (mul_nonneg_iff_of_pos_left hl).mp (h0.trans h)
    linarith
  rw [hsub (fun z => P z * vonNeumannEntropy ((((P z)⁻¹ : ℝ) : ℂ) • Q z))
    (fun z h => by rw [h, zero_mul])]
  calc ∑ z : {z // P z ≠ 0}, P z * vonNeumannEntropy ((((P z)⁻¹ : ℝ) : ℂ) • Q z)
      = T * ∑ z : {z // P z ≠ 0}, P z / T *
          vonNeumannEntropy ((((P z)⁻¹ : ℝ) : ℂ) • Q z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key hTpos.le

end Concavity

section Holevo

variable {m : ℕ} {D : Fin (m + 1) → ℕ} (ψ : (∀ i, Fin (D i)) → ℂ)
  (C : Fin (D 0 / 2) → Matrix (Fin 2) (Fin 2) ℂ)

noncomputable def outcomeVector (c : outcomeIndex (D 0)) : (∀ i : Fin m, Fin (D i.succ)) → ℂ :=
  postMeasurementVector ψ (compositeBasis ψ C) (outcomeEquiv (D 0) c)

noncomputable def outcomeWeight (c : outcomeIndex (D 0)) : ℝ :=
  (star (outcomeVector ψ C c) ⬝ᵥ outcomeVector ψ C c).re

noncomputable def groupHolevoQuantity (g : Fin (D 0 / 2)) (A : Finset (Fin m)) : ℝ :=
  (∑ a, outcomeWeight ψ C (Sum.inl (g, a))) * vonNeumannEntropy
      ((((∑ a, outcomeWeight ψ C (Sum.inl (g, a)))⁻¹ : ℝ) : ℂ) •
        ∑ a, reducedState (outcomeVector ψ C (Sum.inl (g, a))) A) -
    ∑ a, outcomeWeight ψ C (Sum.inl (g, a)) *
      vonNeumannEntropy (normalizedReducedState (outcomeVector ψ C (Sum.inl (g, a))) A)

theorem trace_reducedState_eq_re {ι : Type*} [Fintype ι] [DecidableEq ι] {D' : ι → ℕ}
    (y : (∀ i, Fin (D' i)) → ℂ) (A : Finset ι) :
    (reducedState y A).trace = (((star y ⬝ᵥ y).re : ℝ) : ℂ) := by
  rw [trace_reducedState]
  exact star_dotProduct_self_eq_re y

theorem groupHolevoQuantity_nonneg (g : Fin (D 0 / 2)) (A : Finset (Fin m)) :
    0 ≤ groupHolevoQuantity ψ C g A := by
  have h := sum_mul_vonNeumannEntropy_le
    (fun a => reducedState (outcomeVector ψ C (Sum.inl (g, a))) A)
    (fun a => posSemidef_reducedState _ A) (fun a => outcomeWeight ψ C (Sum.inl (g, a)))
    (fun a => trace_reducedState_eq_re _ A)
  unfold groupHolevoQuantity
  exact sub_nonneg.mpr h

theorem sum_groupHolevoQuantity_le (hψ : star ψ ⬝ᵥ ψ = 1) (hC : ∀ g, C g * (C g)ᴴ = 1)
    (A : Finset (Fin m)) :
    ∑ g, groupHolevoQuantity ψ C g A ≤
      vonNeumannEntropy (∑ z, reducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A) -
        ∑ z, (star (postMeasurementVector ψ (compositeBasis ψ C) z) ⬝ᵥ
          postMeasurementVector ψ (compositeBasis ψ C) z).re * vonNeumannEntropy
            (normalizedReducedState (postMeasurementVector ψ (compositeBasis ψ C) z) A) := by
  have hB := compositeBasis_mul_conjTranspose ψ C hC
  have h1 := sum_star_postMeasurementVector_dotProduct ψ hψ _ hB
  rw [← Equiv.sum_comp (outcomeEquiv (D 0)), Fintype.sum_sum_type, Fintype.sum_prod_type] at h1
  rw [← Equiv.sum_comp (outcomeEquiv (D 0)), ← Equiv.sum_comp (outcomeEquiv (D 0)),
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hc := sum_mul_vonNeumannEntropy_le (Z := Fin (D 0 / 2) ⊕ Fin (D 0 % 2))
    (Sum.elim (fun g => ∑ a, reducedState (outcomeVector ψ C (Sum.inl (g, a))) A)
      (fun i => reducedState (outcomeVector ψ C (Sum.inr i)) A))
    (by
      rintro (g | i)
      · exact posSemidef_sum _ fun a _ => posSemidef_reducedState _ A
      · exact posSemidef_reducedState (outcomeVector ψ C (Sum.inr i)) A)
    (Sum.elim (fun g => ∑ a, outcomeWeight ψ C (Sum.inl (g, a)))
      (fun i => outcomeWeight ψ C (Sum.inr i)))
    (by
      rintro (g | i)
      · simp only [Sum.elim_inl, trace_sum, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun a _ => trace_reducedState_eq_re _ A
      · exact trace_reducedState_eq_re (outcomeVector ψ C (Sum.inr i)) A)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at hc
  simp only [groupHolevoQuantity, outcomeWeight, outcomeVector, normalizedReducedState] at hc h1 ⊢
  rw [h1, inv_one, Complex.ofReal_one, one_smul, one_mul] at hc
  rw [Finset.sum_sub_distrib]
  linarith

end Holevo

end B0077
