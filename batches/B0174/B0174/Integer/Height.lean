module

public import B0174.Integer.Main
public import B0034.Height.LowerBound

@[expose] public section

namespace B0174

open Matrix Module B0038 Polynomial Statements B0034 B0034.Statements NumberField

noncomputable section

theorem minor_map_int_cases {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.IsTotallyUnimodular)
    (I J : Finset (Fin n)) :
    minor (A.map (algebraMap ℤ ℚ)) I J = 0 ∨ minor (A.map (algebraMap ℤ ℚ)) I J = 1 ∨
      minor (A.map (algebraMap ℤ ℚ)) I J = -1 := by
  by_cases hc : J.card = I.card
  · rw [minor_eq_det _ rfl hc]
    have hsub : (A.map (algebraMap ℤ ℚ)).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hc) =
        (A.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hc)).map (algebraMap ℤ ℚ) := rfl
    rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    obtain ⟨t, ht⟩ := (isTotallyUnimodular_iff A).mp hA I.card (I.orderEmbOfFin rfl)
      (J.orderEmbOfFin hc)
    rw [← ht]
    cases t <;> simp
  · left
    exact minor_eq_zero_of_card_ne _ hc

theorem graphHeight_eq_of_isTotallyUnimodular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.IsTotallyUnimodular) :
    graphHeight (A.map (algebraMap ℤ ℚ)) = Real.log (minorCount (A.map (algebraMap ℤ ℚ))) / 2 := by
  classical
  set A' := A.map (algebraMap ℤ ℚ) with hA'
  have hmin := minor_map_int_cases A hA
  have hfin : ∀ v : FinitePlace ℚ, Finset.univ.sup' Finset.univ_nonempty
      (fun p : Finset (Fin n) × Finset (Fin n) => v (minor A' p.1 p.2)) = 1 := by
    intro v
    refine le_antisymm (Finset.sup'_le _ _ fun p _ => ?_) ?_
    · rcases hmin p.1 p.2 with h | h | h <;> rw [← hA'] at h <;> simp [h]
    · refine Finset.le_sup'_of_le _ (Finset.mem_univ ((∅ : Finset (Fin n)), ∅)) ?_
      simp [minor_empty]
  have hcount : ∑ p : Finset (Fin n) × Finset (Fin n), ‖minor A' p.1 p.2‖ ^ 2 =
      (minorCount A' : ℝ) := by
    rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hmin p.1 p.2 with h | h | h <;> rw [← hA'] at h <;> simp [h]
  have harch : ∀ σ : ℚ →+* ℂ, Real.log ((1 + (A'.map σ)ᴴ * A'.map σ).det.re) =
      Real.log (minorCount A') := by
    intro σ
    rw [re_det_one_add_conjTranspose_mul_self]
    simp only [minor_map]
    rw [← hcount]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases hmin p.1 p.2 with h | h | h <;> rw [← hA'] at h <;> simp [h]
  unfold graphHeight
  rw [Fintype.sum_eq_single (Rat.castHom ℂ) fun σ hσ => absurd (Subsingleton.elim σ _) hσ,
    harch]
  simp only [hfin, Real.log_one, finsum_zero, add_zero, Module.finrank_self, Nat.cast_one,
    div_one]

theorem minorCount_le_of_identity_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (P : Finset (Fin n)) (hrow : ∀ i ∈ P, ∀ j, A i j ≠ 0 → j = i)
    (hcol : ∀ j ∈ P, ∀ i, A i j ≠ 0 → i = j) :
    minorCount A ≤ 2 ^ (Finset.univ \ P).card * 2 ^ (Finset.univ \ P).card * 2 ^ P.card := by
  classical
  set S := Finset.univ \ P with hS
  have hpad : ∀ I J : Finset (Fin n), minor A I J ≠ 0 → I ∩ P = J ∩ P := by
    intro I J hIJ
    have hc : J.card = I.card := by
      by_contra hne
      exact hIJ (minor_eq_zero_of_card_ne A hne)
    rw [minor_eq_det A rfl hc] at hIJ
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxI, hxP⟩
      refine ⟨?_, hxP⟩
      by_contra hxJ
      obtain ⟨r, hr⟩ : ∃ r, I.orderEmbOfFin rfl r = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]
        exact hxI
      refine hIJ (det_eq_zero_of_row_eq_zero r fun c => ?_)
      simp only [submatrix_apply, hr]
      by_contra hne
      have := hrow x hxP _ hne
      exact hxJ (this ▸ Finset.orderEmbOfFin_mem J hc c)
    · rintro ⟨hxJ, hxP⟩
      refine ⟨?_, hxP⟩
      by_contra hxI
      obtain ⟨c, hc'⟩ : ∃ c, J.orderEmbOfFin hc c = x := by
        rw [← Set.mem_range, Finset.range_orderEmbOfFin]
        exact hxJ
      refine hIJ (det_eq_zero_of_column_eq_zero c fun r => ?_)
      simp only [submatrix_apply, hc']
      by_contra hne
      have := hcol x hxP _ hne
      exact hxI (this ▸ Finset.orderEmbOfFin_mem I rfl r)
  rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) => minor A p.1 p.2 ≠ 0)
    (t := S.powerset ×ˢ S.powerset ×ˢ P.powerset)
    (fun p => (p.1 ∩ S, p.2 ∩ S, p.1 ∩ P))
    (fun p _ => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
        Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right, Finset.inter_subset_right⟩)
    (by
      rintro ⟨I, J⟩ hp ⟨I', J'⟩ hp' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      have hsplit : ∀ X : Finset (Fin n), X = X ∩ S ∪ X ∩ P := by
        intro X
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, hS, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      have hJ : J ∩ P = J' ∩ P := by rw [← hpad I J hp, ← hpad I' J' hp', e3]
      rw [hsplit I, hsplit J, hsplit I', hsplit J', e1, e2, e3, hJ])
  rw [Finset.card_product, Finset.card_product, Finset.card_powerset, Finset.card_powerset] at hcard
  rw [mul_assoc]
  exact hcard

end

end B0174
