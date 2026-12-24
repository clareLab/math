module

public import B0034.Height.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

noncomputable def maxMinorAbs (v : FinitePlace K) (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  univ.sup' univ_nonempty fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)

noncomputable def finiteHeight (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  ∑ᶠ v : FinitePlace K, Real.log (maxMinorAbs v A)

theorem abv_minor_le_maxMinorAbs (v : FinitePlace K) (A : Matrix (Fin n) (Fin n) K)
    (I J : Finset (Fin n)) : v (minor A I J) ≤ maxMinorAbs v A :=
  le_sup' (fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) (mem_univ (I, J))

theorem one_le_maxMinorAbs (v : FinitePlace K) (A : Matrix (Fin n) (Fin n) K) :
    1 ≤ maxMinorAbs v A := by
  have h := abv_minor_le_maxMinorAbs v A ∅ ∅
  rwa [minor_empty, map_one] at h

theorem abv_det_submatrix_le (v : FinitePlace K) (A : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (f g : Fin k ↪o Fin n) : v (A.submatrix f g).det ≤ maxMinorAbs v A := by
  have h1 : (univ.map f.toEmbedding).card = k := by simp
  have h2 : (univ.map g.toEmbedding).card = k := by simp
  have hf : ⇑f = (univ.map f.toEmbedding).orderEmbOfFin h1 :=
    orderEmbOfFin_unique h1 (fun x => mem_map_of_mem _ (mem_univ x)) f.strictMono
  have hg : ⇑g = (univ.map g.toEmbedding).orderEmbOfFin h2 :=
    orderEmbOfFin_unique h2 (fun x => mem_map_of_mem _ (mem_univ x)) g.strictMono
  have h := abv_minor_le_maxMinorAbs v A (univ.map f.toEmbedding) (univ.map g.toEmbedding)
  rwa [minor_eq_det A h1 h2, ← hf, ← hg] at h

theorem abv_det_add_single_le (v : FinitePlace K) (X : Matrix (Fin n) (Fin n) K) {k : ℕ}
    (f g : Fin k ↪o Fin n) (a b : Fin k) {c : K} (hc : v c ≤ 1) :
    v (X.submatrix f g + single a b c).det ≤ maxMinorAbs v X := by
  cases k with
  | zero => exact Fin.elim0 a
  | succ m =>
    set Y := X.submatrix f g with hY
    have hupd : Y + single a b c = updateRow Y a (Y a + c • Pi.single b 1) := by
      ext i j
      rcases eq_or_ne i a with rfl | hi
      · by_cases hj : j = b
        · subst hj
          simp [updateRow_self]
        · simp [updateRow_self, Matrix.single, hj, Ne.symm hj]
      · simp [updateRow_ne hi, Matrix.single_apply_of_row_ne (Ne.symm hi)]
    have hdet : (Y + single a b c).det =
        Y.det + c * ((-1) ^ ((a : ℕ) + b) * (Y.submatrix a.succAbove b.succAbove).det) := by
      rw [hupd, det_updateRow_add, updateRow_eq_self, det_updateRow_smul,
        ← adjugate_fin_succ_eq_det_submatrix, adjugate_apply]
    have hsub : Y.submatrix a.succAbove b.succAbove =
        X.submatrix ((Fin.succAboveOrderEmb a).trans f) ((Fin.succAboveOrderEmb b).trans g) := by
      ext i j
      rfl
    rw [hdet, hsub]
    have hM := abv_det_submatrix_le v X f g
    have hM' := abv_det_submatrix_le v X ((Fin.succAboveOrderEmb a).trans f)
      ((Fin.succAboveOrderEmb b).trans g)
    have hle := v.add_le Y.det (c * ((-1) ^ ((a : ℕ) + b) *
      (X.submatrix ((Fin.succAboveOrderEmb a).trans f)
        ((Fin.succAboveOrderEmb b).trans g)).det))
    rw [map_mul, map_mul, map_pow, map_neg_eq_map, map_one, one_pow, one_mul] at hle
    have h0 : 0 ≤ v (X.submatrix ((Fin.succAboveOrderEmb a).trans f)
        ((Fin.succAboveOrderEmb b).trans g)).det := apply_nonneg _ _
    refine hle.trans (max_le hM ?_)
    calc v c * v (X.submatrix ((Fin.succAboveOrderEmb a).trans f)
          ((Fin.succAboveOrderEmb b).trans g)).det ≤
          1 * v (X.submatrix ((Fin.succAboveOrderEmb a).trans f)
            ((Fin.succAboveOrderEmb b).trans g)).det :=
          mul_le_mul_of_nonneg_right hc h0
      _ ≤ maxMinorAbs v X := by rw [one_mul]; exact hM'

theorem maxMinorAbs_add_single_le (v : FinitePlace K) (X : Matrix (Fin n) (Fin n) K)
    (i j : Fin n) {c : K} (hc : v c ≤ 1) : maxMinorAbs v (X + single i j c) ≤ maxMinorAbs v X := by
  refine sup'_le _ _ fun p _ => ?_
  obtain ⟨I, J⟩ := p
  show v (minor (X + single i j c) I J) ≤ _
  by_cases hc' : J.card = I.card
  · rw [minor_eq_det _ rfl hc']
    set f := I.orderEmbOfFin rfl
    set g := J.orderEmbOfFin hc'
    have hsplit : (X + single i j c).submatrix f g =
        X.submatrix f g + (single i j c).submatrix f g := by
      ext; simp
    rw [hsplit]
    by_cases hij : i ∈ I ∧ j ∈ J
    · obtain ⟨a, ha⟩ : ∃ a, f a = i := by
        have : i ∈ Set.range f := by rw [range_orderEmbOfFin]; exact hij.1
        exact this
      obtain ⟨b, hb⟩ : ∃ b, g b = j := by
        have : j ∈ Set.range g := by rw [range_orderEmbOfFin]; exact hij.2
        exact this
      have hs : (single i j c).submatrix f g = single a b c := by
        ext a' b'
        simp only [submatrix_apply, Matrix.single, of_apply, ← ha, ← hb, f.injective.eq_iff,
          g.injective.eq_iff]
      rw [hs]
      exact abv_det_add_single_le v X f g a b hc
    · have hs : (single i j c).submatrix f g = 0 := by
        ext a' b'
        rw [submatrix_apply, Matrix.zero_apply]
        refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
        rintro ⟨h1, h2⟩
        exact hij ⟨h1 ▸ orderEmbOfFin_mem I rfl a', h2 ▸ orderEmbOfFin_mem J hc' b'⟩
      rw [hs, add_zero]
      exact abv_det_submatrix_le v X f g
  · rw [minor_eq_zero_of_card_ne _ hc', map_zero]
    exact zero_le_one.trans (one_le_maxMinorAbs v X)

theorem maxMinorAbs_add_le (v : FinitePlace K) (A Q : Matrix (Fin n) (Fin n) K)
    (hQ : ∀ i j, v (Q i j) ≤ 1) : maxMinorAbs v (A + Q) ≤ maxMinorAbs v A := by
  classical
  have key : ∀ s : Finset (Fin n × Fin n),
      maxMinorAbs v (A + ∑ p ∈ s, single p.1 p.2 (Q p.1 p.2)) ≤ maxMinorAbs v A := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, add_zero]
    | insert p s hp ih =>
      rw [sum_insert hp, add_comm (single p.1 p.2 (Q p.1 p.2)), ← add_assoc]
      exact (maxMinorAbs_add_single_le v _ p.1 p.2 (hQ p.1 p.2)).trans ih
  have hQ' : ∑ p : Fin n × Fin n, single p.1 p.2 (Q p.1 p.2) = Q := by
    rw [Fintype.sum_prod_type]
    exact (matrix_eq_sum_single Q).symm
  have h := key univ
  rwa [hQ'] at h

theorem maxMinorAbs_eq_one_of_not_mem (A : Matrix (Fin n) (Fin n) K) :
    ∃ S : Finset (FinitePlace K), ∀ v ∉ S, maxMinorAbs v A = 1 := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset (Fin n) × Finset (Fin n)),
      P = univ.filter fun p => minor A p.1 p.2 ≠ 0 := ⟨_, rfl⟩
  have hfin : ∀ p ∈ P,
      (Function.mulSupport fun v : FinitePlace K => v (minor A p.1 p.2)).Finite := by
    intro p hp
    rw [hP, mem_filter] at hp
    exact FinitePlace.hasFiniteMulSupport hp.2
  refine ⟨P.attach.biUnion fun p => (hfin p.1 p.2).toFinset, fun v hv => ?_⟩
  apply le_antisymm _ (one_le_maxMinorAbs v A)
  refine sup'_le _ _ fun p _ => ?_
  show v (minor A p.1 p.2) ≤ 1
  by_cases hp : minor A p.1 p.2 = 0
  · rw [hp, map_zero]
    exact zero_le_one
  · have hpP : p ∈ P := by rw [hP, mem_filter]; exact ⟨mem_univ _, hp⟩
    by_contra hlt
    apply hv
    rw [mem_biUnion]
    exact ⟨⟨p, hpP⟩, mem_attach _ _, (Set.Finite.mem_toFinset _).mpr fun h => hlt (le_of_eq h)⟩

theorem finite_support_log_maxMinorAbs (A : Matrix (Fin n) (Fin n) K) :
    (Function.support fun v : FinitePlace K => Real.log (maxMinorAbs v A)).Finite := by
  obtain ⟨S, hS⟩ := maxMinorAbs_eq_one_of_not_mem A
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hvS
  exact hv (by show Real.log _ = 0; rw [hS v hvS, Real.log_one])

theorem finiteHeight_nonneg (A : Matrix (Fin n) (Fin n) K) : 0 ≤ finiteHeight A :=
  finsum_nonneg fun v => Real.log_nonneg (one_le_maxMinorAbs v A)

theorem abv_le_one_of_isIntegral (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)
  rwa [FinitePlace.norm_embedding_eq] at h

theorem finiteHeight_add_le (A Q : Matrix (Fin n) (Fin n) K) (hQ : ∀ i j, IsIntegral ℤ (Q i j)) :
    finiteHeight (A + Q) ≤ finiteHeight A := by
  refine finsum_le_finsum (finite_support_log_maxMinorAbs _)
    (finite_support_log_maxMinorAbs _) fun v => ?_
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (one_le_maxMinorAbs v _))
    (maxMinorAbs_add_le v A Q fun i j => abv_le_one_of_isIntegral v (hQ i j))

omit [NumberField K] in
theorem isIntegral_of_pow_eq_one {x : K} {k : ℕ} (hk : 0 < k) (hx : x ^ k = 1) :
    IsIntegral ℤ x :=
  IsIntegral.of_pow hk (by rw [hx]; exact isIntegral_one)

end B0092
