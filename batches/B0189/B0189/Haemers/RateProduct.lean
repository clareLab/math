module

public import B0189.Haemers.ConversionRate

@[expose] public section

noncomputable section

namespace B0189

open Statements Polynomial PolynomialRank

variable {G H : Graph} {m n h r s k : ℕ}

theorem degeneration_of_pairings (p : Fin m → Fin G.n)
    (A B : Fin m → Fin n → ℂ[X])
    (hab : ∀ i j, G.rel (p i) (p j) →
      ∃ q : ℂ[X], ∑ t, A i t * B j t = X ^ h * q ∧ q.coeff 0 = if i = j then 1 else 0) :
    IsFittingPencilDegeneration G n m h := by
  classical
  have he (i j) : ∃ q : ℂ[X], (G.rel (p i) (p j) → ∑ t, A i t * B j t = X ^ h * q) ∧
      q.coeff 0 = if i = j then 1 else 0 := by
    by_cases hr : G.rel (p i) (p j)
    · obtain ⟨q, hq, hq'⟩ := hab i j hr
      exact ⟨q, fun _ => hq, hq'⟩
    · have hne : i ≠ j := by rintro rfl; exact hr (G.refl _)
      exact ⟨0, fun h => (hr h).elim, by simp [hne]⟩
  choose q hq h0 using he
  refine ⟨fun v i => if p i = v then A i else 0, fun v j => if p j = v then B j else 0,
    Matrix.of (fun i j => if p j = p i then q i j else 0), ?_, ?_, ?_⟩
  · intro i j
    simp only [Matrix.of_apply]
    split
    · exact h0 i j
    · rename_i hn
      have hij : i ≠ j := by rintro rfl; exact hn rfl
      simp [hij]
  · intro i j
    rw [Finset.sum_eq_single (p i)]
    · simp only [Matrix.of_apply, ↓reduceIte]
      by_cases hp : p j = p i
      · simp only [hp, ↓reduceIte]
        exact hq i j (by rw [hp]; exact G.refl _)
      · simp [hp]
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  · intro v w hn hr i j
    by_cases hv : p i = v
    · by_cases hw : p j = w
      · subst v w
        simp only [↓reduceIte]
        rw [dotProduct, hq i j hr, pow_succ]
        have hij : i ≠ j := fun h => hn (congrArg p h)
        exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr ((h0 i j).trans (ite_eq_right hij)))
      · simp [hw]
    · simp [hv]

theorem product_degeneration (hg : IsFittingPencilDegeneration G n m h)
    (hh : IsFittingPencilDegeneration H s r k) :
    IsFittingPencilDegeneration (strongProduct G H) (n * s) (m * r) (h + k) := by
  obtain ⟨F⟩ := exists_orthogonalFamily hg
  obtain ⟨D⟩ := exists_orthogonalFamily hh
  obtain ⟨A, hA⟩ := F.normalize
  obtain ⟨B, hB⟩ := D.normalize
  let e : Fin (m * r) ≃ Fin m × Fin r := finProdFinEquiv.symm
  let u : Fin (n * s) ≃ Fin n × Fin s := finProdFinEquiv.symm
  let f : Fin G.n × Fin H.n ≃ Fin (strongProduct G H).n := Fintype.equivFin _
  let v (i) := (F.p (e i).1, D.p (e i).2)
  refine degeneration_of_pairings (fun i => f (v i))
    (fun i t => A (e i).1 (u t).1 * B (e i).2 (u t).2)
    (fun i t => F.B (e i).1 (u t).1 * D.B (e i).2 (u t).2) ?_
  intro i j hij
  change G.rel (f.symm (f (v i))).1 (f.symm (f (v j))).1 ∧
    H.rel (f.symm (f (v i))).2 (f.symm (f (v j))).2 at hij
  simp only [Equiv.symm_apply_apply, v] at hij
  obtain ⟨q, hq, hq0⟩ := hA _ _ hij.1
  obtain ⟨p, hp, hp0⟩ := hB _ _ hij.2
  refine ⟨q * p, ?_, ?_⟩
  · rw [pow_add, mul_mul_mul_comm, ← hq, ← hp]
    refine (Equiv.sum_comp u (fun t => A (e i).1 t.1 * B (e i).2 t.2 *
      (F.B (e j).1 t.1 * D.B (e j).2 t.2))).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_mul_mul_comm _ _ _ _
  · change constantCoeff (q * p) = _
    rw [map_mul]
    change q.coeff 0 * p.coeff 0 = _
    rw [hq0, hp0]
    by_cases he : i = j
    · simp [he]
    · rw [ite_eq_right he]
      by_cases ht : (e i).1 = (e j).1
      · have hu : (e i).2 ≠ (e j).2 := fun h => he (e.injective (Prod.ext ht h))
        rw [ite_eq_right hu, mul_zero]
      · rw [ite_eq_right ht, zero_mul]

theorem fittingRate_nonneg (G : Graph) (E : Set ℕ) : 0 ≤ fittingRate G E :=
  le_csSup (show BddAbove (conversionValues G E) from ⟨_, conversionValues_bdd G E⟩)
    (Or.inl rfl)

theorem fittingRate_mul_le (G H : Graph) (E F : Set ℕ) :
    fittingRate G E * fittingRate H F ≤
      fittingRate (strongProduct G H) (Set.image2 (· + ·) E F) := by
  have hp := fittingRate_nonneg (strongProduct G H) (Set.image2 (· + ·) E F)
  rcases (fittingRate_nonneg H F).eq_or_lt with hz | hh
  · rw [← hz, mul_zero]
    exact hp
  rw [← le_div_iff₀ hh]
  refine csSup_le (show (conversionValues G E).Nonempty from ⟨0, Or.inl rfl⟩) ?_
  rintro _ (rfl | ⟨n, m, h, hn, hm, he, hd, rfl⟩)
  · exact div_nonneg hp hh.le
  rw [le_div_iff₀ hh, mul_comm, ← le_div_iff₀ (by positivity : 0 < (m : ℝ) / n)]
  refine csSup_le (show (conversionValues H F).Nonempty from ⟨0, Or.inl rfl⟩) ?_
  rintro _ (rfl | ⟨s, r, k, hs, hr, hf, ht, rfl⟩)
  · exact div_nonneg hp (by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (m : ℝ) / n), mul_comm, div_mul_div_comm,
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact le_csSup (show BddAbove
    (conversionValues (strongProduct G H) (Set.image2 (· + ·) E F)) from
    ⟨_, conversionValues_bdd _ _⟩)
    (Or.inr ⟨n * s, m * r, h + k, by positivity, by positivity, ⟨h, he, k, hf, rfl⟩,
      product_degeneration hd ht, rfl⟩)

theorem fittingRate_le_fractional (E : Set ℕ) (G : Graph) :
    fittingRate G E ≤ fractionalHaemersBound ℂ G := by
  have hf := quantumSpectrum_subset_classicalSpectrum fractionalHaemersBound_mem_quantumSpectrum
  exact (conversionRate_le E G).trans
    (relativeCapacity_le_spectralPoint hf hf fractionalHaemersBound_le_haemersBound G)

theorem idempotent_product_le {E : Set ℕ} (hE : E.Nonempty) (G H : Graph) :
    (independenceNumber IdempotentCohomomorphism (strongProduct G H) : ℝ) ≤
      fittingRate G E * fractionalHaemersBound ℂ H := by
  have hi := independenceNumber_mem_of_bounds (classical_le_quantum.trans quantum_le_idempotent)
    le_rfl (strongProduct G H)
  rcases Nat.eq_zero_or_pos H.n with hz | hp
  · have hb := fractionalHaemersMonotone _ _ hi
    rw [fractionalHaemersBound_edgeless, fractionalHaemersBound_strongProduct,
      fractionalHaemersBound_empty ℂ hz, mul_zero] at hb
    rwa [fractionalHaemersBound_empty ℂ hz, mul_zero]
  · exact code_le_conversionRate hE hp hi

theorem idempotent_le_fittingRate {E : Set ℕ} (hE : E.Nonempty) (G : Graph) :
    (independenceNumber IdempotentCohomomorphism G : ℝ) ≤ fittingRate G E := by
  let e : Fin (strongProduct G (edgeless 1)).n ≃ Fin G.n :=
    (productEquiv G (edgeless 1)).trans (Equiv.prodUnique _ (Fin 1))
  have he (v w) (h : (strongProduct G (edgeless 1)).rel v w) : G.rel (e v) (e w) := h.1
  obtain ⟨d, hd, P, hP⟩ := independenceNumber_mem_of_bounds
    (classical_le_quantum.trans quantum_le_idempotent) le_rfl G
  have hi : IdempotentCohomomorphism (edgeless (independenceNumber IdempotentCohomomorphism G))
      (strongProduct G (edgeless 1)) := by
    refine ⟨d, hd, fun i v => P i (e v), fun i => (e.sum_comp (P i)).trans (hP.1 i),
      fun i y z => ?_, fun i j v w h h' => hP.2.2 i j _ _ h (he v w h')⟩
    simp only [hP.2.1, e.injective.eq_iff]
  have hb := code_le_conversionRate hE (show 0 < (edgeless 1).n from one_pos) hi
  rwa [fractionalHaemersBound_mem_spectrum.1, mul_one] at hb

end B0189

end
