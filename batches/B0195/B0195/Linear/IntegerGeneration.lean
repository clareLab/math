module

public import B0174.Gap.Generation
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

@[expose] public section

namespace B0195

open Matrix B0174
open scoped MatrixGroups

def elementarySubgroup (R : Type*) [CommRing R] : Subgroup SL(3, R) :=
  Subgroup.closure (Set.range fun x : Fin 3 × Fin 3 × R => elementarySL x.1 x.2.1 x.2.2)

theorem elementarySL_mem_elementarySubgroup {R : Type*} [CommRing R] (i j : Fin 3) (t : R) :
    elementarySL i j t ∈ elementarySubgroup R :=
  Subgroup.subset_closure ⟨(i, j, t), rfl⟩

theorem column_entry_eq_one_or_neg_one (g : SL(3, ℤ)) (r : Fin 3)
    (h : ∀ i, i ≠ r → g.1 i 0 = 0) : g.1 r 0 = 1 ∨ g.1 r 0 = -1 := by
  have hdet := g.2
  rw [Matrix.det_fin_three] at hdet
  fin_cases r
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at h1 h2 ⊢
    rw [h1, h2] at hdet
    exact Int.eq_one_or_neg_one_of_mul_eq_one (v := g.1 1 1 * g.1 2 2 - g.1 1 2 * g.1 2 1)
      (by linear_combination hdet)
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    simp only [Fin.mk_one, Fin.isValue] at h0 h2 ⊢
    rw [h0, h2] at hdet
    exact Int.eq_one_or_neg_one_of_mul_eq_one (v := g.1 0 2 * g.1 2 1 - g.1 0 1 * g.1 2 2)
      (by linear_combination hdet)
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp only [Fin.reduceFinMk, Fin.isValue] at h0 h1 ⊢
    rw [h0, h1] at hdet
    exact Int.eq_one_or_neg_one_of_mul_eq_one (v := g.1 0 1 * g.1 1 2 - g.1 0 2 * g.1 1 1)
      (by linear_combination hdet)

theorem exists_column_reduction_of_single (g : SL(3, ℤ)) (r : Fin 3)
    (h : ∀ i, i ≠ r → g.1 i 0 = 0) :
    ∃ e ∈ elementarySubgroup ℤ, (e * g).1 0 0 = 1 ∧ (e * g).1 1 0 = 0 ∧ (e * g).1 2 0 = 0 := by
  have hr := column_entry_eq_one_or_neg_one g r h
  fin_cases r
  · have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [Fin.zero_eta, Fin.isValue] at hr h1 h2
    rcases hr with hr | hr
    · exact ⟨1, Subgroup.one_mem _, by simpa using hr, by simpa using h1, by simpa using h2⟩
    · refine ⟨elementarySL 1 0 1 * elementarySL 0 1 (-2) * elementarySL 1 0 1,
        mul_mem (mul_mem (elementarySL_mem_elementarySubgroup _ _ _)
          (elementarySL_mem_elementarySubgroup _ _ _)) (elementarySL_mem_elementarySubgroup _ _ _),
        ?_, ?_, ?_⟩ <;>
      simp [mul_assoc, elementarySL_mul_apply, hr, h1, h2]
  · have h0 := h 0 (by decide)
    have h2 := h 2 (by decide)
    simp only [Fin.mk_one, Fin.isValue] at hr h0 h2
    refine ⟨elementarySL 1 0 (-g.1 1 0) * elementarySL 0 1 (g.1 1 0),
      mul_mem (elementarySL_mem_elementarySubgroup _ _ _)
        (elementarySL_mem_elementarySubgroup _ _ _), ?_, ?_, ?_⟩ <;>
    rcases hr with hr | hr <;> simp [mul_assoc, elementarySL_mul_apply, hr, h0, h2]
  · have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    simp only [Fin.reduceFinMk, Fin.isValue] at hr h0 h1
    refine ⟨elementarySL 2 0 (-g.1 2 0) * elementarySL 0 2 (g.1 2 0),
      mul_mem (elementarySL_mem_elementarySubgroup _ _ _)
        (elementarySL_mem_elementarySubgroup _ _ _), ?_, ?_, ?_⟩ <;>
    rcases hr with hr | hr <;> simp [mul_assoc, elementarySL_mul_apply, hr, h0, h1]

def columnSize (g : SL(3, ℤ)) : ℕ := ∑ i : Fin 3, (g.1 i 0).natAbs

theorem columnSize_step (g : SL(3, ℤ)) {r s : Fin 3} (hrs : r ≠ s) (hr : g.1 r 0 ≠ 0)
    (hle : (g.1 r 0).natAbs ≤ (g.1 s 0).natAbs) :
    columnSize (elementarySL s r (-(g.1 s 0 / g.1 r 0)) * g) < columnSize g := by
  have hsr : s ≠ r := hrs.symm
  have hrow : ∀ i, (elementarySL s r (-(g.1 s 0 / g.1 r 0)) * g).1 i 0 =
      if i = s then g.1 s 0 % g.1 r 0 else g.1 i 0 := by
    intro i
    rw [elementarySL_mul_apply hsr]
    split_ifs with hi
    · subst hi
      rw [Int.emod_def]
      ring
    · rfl
  have hlt : (g.1 s 0 % g.1 r 0).natAbs < (g.1 s 0).natAbs := by
    have h1 := Int.emod_nonneg (g.1 s 0) hr
    have h2 := Int.emod_lt (g.1 s 0) hr
    omega
  unfold columnSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have hsum : ∑ x ∈ Finset.univ.erase s,
      ((elementarySL s r (-(g.1 s 0 / g.1 r 0)) * g).1 x 0).natAbs =
      ∑ x ∈ Finset.univ.erase s, (g.1 x 0).natAbs := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hrow]
    simp [Finset.ne_of_mem_erase hx]
  rw [hsum, hrow]
  simp only [↓reduceIte]
  omega

theorem exists_column_reduction (n : ℕ) : ∀ g : SL(3, ℤ), columnSize g = n →
    ∃ e ∈ elementarySubgroup ℤ, (e * g).1 0 0 = 1 ∧ (e * g).1 1 0 = 0 ∧ (e * g).1 2 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g hg
    by_cases htwo : ∃ i j : Fin 3, i ≠ j ∧ g.1 i 0 ≠ 0 ∧ g.1 j 0 ≠ 0
    · obtain ⟨i, j, hij, hi, hj⟩ := htwo
      have key : ∀ r s : Fin 3, r ≠ s → g.1 r 0 ≠ 0 → (g.1 r 0).natAbs ≤ (g.1 s 0).natAbs →
          ∃ e ∈ elementarySubgroup ℤ, (e * g).1 0 0 = 1 ∧ (e * g).1 1 0 = 0 ∧
            (e * g).1 2 0 = 0 := by
        intro r s hrs hr hle
        obtain ⟨e, he, h⟩ := ih _ (hg ▸ columnSize_step g hrs hr hle) _ rfl
        refine ⟨e * elementarySL s r (-(g.1 s 0 / g.1 r 0)),
          mul_mem he (elementarySL_mem_elementarySubgroup _ _ _), ?_⟩
        rw [mul_assoc]
        exact h
      rcases le_total (g.1 i 0).natAbs (g.1 j 0).natAbs with hle | hle
      · exact key i j hij hi hle
      · exact key j i hij.symm hj hle
    · push Not at htwo
      obtain ⟨r, hr⟩ : ∃ r : Fin 3, g.1 r 0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hdet := g.2
        rw [Matrix.det_fin_three, hall 0, hall 1, hall 2] at hdet
        simp at hdet
      exact exists_column_reduction_of_single g r fun i hi => htwo r i (Ne.symm hi) hr

noncomputable def blockEmbedding : SL(2, ℤ) →* SL(3, ℤ) where
  toFun A := ⟨!![1, 0, 0; 0, A.1 0 0, A.1 0 1; 0, A.1 1 0, A.1 1 1], by
    have := A.2
    rw [Matrix.det_fin_two] at this
    simp [Matrix.det_fin_three, this]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply Subtype.ext
    show !![1, 0, 0; 0, (A * B).1 0 0, (A * B).1 0 1; 0, (A * B).1 1 0, (A * B).1 1 1] =
      !![1, 0, 0; 0, A.1 0 0, A.1 0 1; 0, A.1 1 0, A.1 1 1] *
        !![1, 0, 0; 0, B.1 0 0, B.1 0 1; 0, B.1 1 0, B.1 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.SpecialLinearGroup.coe_mul,
        Fin.sum_univ_two]

theorem blockEmbedding_apply (A : SL(2, ℤ)) :
    (blockEmbedding A).1 = !![1, 0, 0; 0, A.1 0 0, A.1 0 1; 0, A.1 1 0, A.1 1 1] :=
  rfl

theorem elementarySL_apply {i j : Fin 3} (hij : i ≠ j) (t : ℤ) (a b : Fin 3) :
    (elementarySL i j t).1 a b = if a = b then 1 else if a = i ∧ b = j then t else 0 := by
  simp only [coe_elementarySL hij, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply]
  by_cases h1 : a = b
  · subst h1
    have : ¬ (i = a ∧ j = a) := fun h => hij (h.1.trans h.2.symm)
    simp [this]
  · by_cases h2 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h1]
    · have : ¬ (i = a ∧ j = b) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      simp [h1, h2, this]

theorem blockEmbedding_T : blockEmbedding ModularGroup.T = elementarySL 1 2 1 := by
  apply Subtype.ext
  ext a b
  rw [blockEmbedding_apply, elementarySL_apply (by decide)]
  fin_cases a <;> fin_cases b <;> simp [ModularGroup.T]

theorem blockEmbedding_S : blockEmbedding ModularGroup.S =
    elementarySL 1 2 (-1) * (elementarySL 2 1 1 * elementarySL 1 2 (-1)) := by
  apply Subtype.ext
  ext a b
  rw [blockEmbedding_apply, elementarySL_mul_apply (by decide), elementarySL_mul_apply (by decide),
    elementarySL_mul_apply (by decide), elementarySL_apply (by decide),
    elementarySL_apply (by decide), elementarySL_apply (by decide)]
  fin_cases a <;> fin_cases b <;> simp [ModularGroup.S]

theorem blockEmbedding_mem (A : SL(2, ℤ)) : blockEmbedding A ∈ elementarySubgroup ℤ := by
  have hA : A ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top A
  have hle : (Subgroup.closure {ModularGroup.S, ModularGroup.T}).map blockEmbedding ≤
      elementarySubgroup ℤ := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · rw [blockEmbedding_S]
      exact mul_mem (elementarySL_mem_elementarySubgroup _ _ _)
        (mul_mem (elementarySL_mem_elementarySubgroup _ _ _)
          (elementarySL_mem_elementarySubgroup _ _ _))
    · rw [blockEmbedding_T]
      exact elementarySL_mem_elementarySubgroup _ _ _
  exact hle ⟨A, hA, rfl⟩

theorem mem_elementarySubgroup_of_column (g : SL(3, ℤ)) (h00 : g.1 0 0 = 1) (h10 : g.1 1 0 = 0)
    (h20 : g.1 2 0 = 0) : g ∈ elementarySubgroup ℤ := by
  set g' := g * elementarySL 0 1 (-g.1 0 1) * elementarySL 0 2 (-g.1 0 2) with hg'
  have hentry : ∀ a b, g'.1 a b = if b = 0 then g.1 a b else
      if b = 1 then g.1 a 1 - g.1 0 1 * g.1 a 0 else g.1 a 2 - g.1 0 2 * g.1 a 0 := by
    intro a b
    rw [hg', mul_elementarySL_apply (by decide), mul_elementarySL_apply (by decide),
      mul_elementarySL_apply (by decide)]
    fin_cases b <;> simp <;> ring
  have e00 : g'.1 0 0 = 1 := by rw [hentry]; simpa using h00
  have e10 : g'.1 1 0 = 0 := by rw [hentry]; simpa using h10
  have e20 : g'.1 2 0 = 0 := by rw [hentry]; simpa using h20
  have e01 : g'.1 0 1 = 0 := by rw [hentry]; simp [h00]
  have e02 : g'.1 0 2 = 0 := by rw [hentry]; simp [h00]
  have hdet : g'.1 1 1 * g'.1 2 2 - g'.1 1 2 * g'.1 2 1 = 1 := by
    have := g'.2
    rw [Matrix.det_fin_three, e00, e10, e20, e01, e02] at this
    linear_combination this
  let A : SL(2, ℤ) := ⟨!![g'.1 1 1, g'.1 1 2; g'.1 2 1, g'.1 2 2], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩
  have hgA : g' = blockEmbedding A := by
    apply Subtype.ext
    ext a b
    rw [blockEmbedding_apply]
    fin_cases a <;> fin_cases b <;> simp [A, e00, e10, e20, e01, e02]
  have hg'mem : g' ∈ elementarySubgroup ℤ := hgA ▸ blockEmbedding_mem A
  have : g = g' * (elementarySL 0 2 (-g.1 0 2))⁻¹ * (elementarySL 0 1 (-g.1 0 1))⁻¹ := by
    rw [hg']
    group
  rw [this]
  exact mul_mem (mul_mem hg'mem (inv_mem (elementarySL_mem_elementarySubgroup _ _ _)))
    (inv_mem (elementarySL_mem_elementarySubgroup _ _ _))

theorem elementarySubgroup_int_eq_top : elementarySubgroup ℤ = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨e, he, h00, h10, h20⟩ := exists_column_reduction _ g rfl
  have h := mem_elementarySubgroup_of_column (e * g) h00 h10 h20
  have : g = e⁻¹ * (e * g) := by group
  rw [this]
  exact mul_mem (inv_mem he) h

end B0195
