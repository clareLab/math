module

public import B0195.Bernoulli.Basic
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.Dynamics.Ergodic.Action.Basic

@[expose] public section

namespace B0195

open Finset B0135 MeasureTheory Filter ProbabilityTheory
open scoped symmDiff

variable {H B : Type*} [Group H] [MeasurableSpace B] [Fintype B] [Nonempty B]
  [MeasurableSingletonClass B]

theorem eq_zero_or_one_of_abs_sub_sq_le {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → |x - x ^ 2| ≤ 4 * ε) :
    x = 0 ∨ x = 1 := by
  have h0 : x - x ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < |x - x ^ 2| := abs_pos.2 hne
    have := h (|x - x ^ 2| / 8) (by positivity)
    linarith
  have : x * (1 - x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

theorem infinitePi_eq_zero_or_one {H' : Subgroup H} [Infinite H'] {D : Set (H → B)}
    (hD : MeasurableSet D)
    (hinv : ∀ h ∈ H', Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B))
      ((shift h ⁻¹' D) ∆ D) = 0) :
    Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) D = 0 ∨
      Measure.infinitePi (fun _ : H => uniformOn (Set.univ : Set B)) D = 1 := by
  classical
  set β := Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B) with hβ
  have hsq : ∀ ε : ℝ, 0 < ε → |(β D).toReal - (β D).toReal ^ 2| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨A, hA, hAD⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := β)
      isSetRing_measurableCylinders ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hD (ENNReal.ofReal_pos.2 hε)
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hA
    obtain ⟨h', hh'⟩ := Infinite.exists_notMem_finset
      (((s ×ˢ s).image fun p => p.1 * p.2⁻¹).subtype (· ∈ H'))
    set A := MeasureTheory.cylinder (α := fun _ : H => B) s S with hAdef
    set A' := shift (h' : H) ⁻¹' A with hA'def
    set D' := shift (h' : H) ⁻¹' D with hD'def
    have hA' : MeasurableSet A := hS.cylinder
    have hdisj : Disjoint s (s.image ((h' : H)⁻¹ * ·)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y, hy, hyx⟩ := mem_image.1 hx'
      apply hh'
      rw [mem_subtype, mem_image]
      exact ⟨(y, x), mem_product.2 ⟨hy, hx⟩, by rw [← hyx]; group⟩
    have hind : β (A ∩ A') = β A * β A := by
      rw [infinitePi_inter_eq_mul _ hdisj, infinitePi_preimage_shift _ hA']
      · intro b b' hbb' hb
        simp only [hAdef, MeasureTheory.mem_cylinder] at hb ⊢
        convert hb using 1
        funext i
        exact (hbb' i i.2).symm
      · intro b b' hbb' hb
        simp only [hA'def, hAdef, Set.mem_preimage, MeasureTheory.mem_cylinder] at hb ⊢
        convert hb using 1
        funext i
        exact (hbb' _ (mem_image_of_mem _ i.2)).symm
    have hae : D' =ᵐ[β] D := measure_symmDiff_eq_zero_iff.1 (hinv _ h'.2)
    have hDD : β (D ∩ D') = β D := by
      have hrefl : D =ᵐ[β] D := Filter.Eventually.of_forall fun _ => Iff.rfl
      rw [measure_congr (ae_eq_set_inter hrefl hae), Set.inter_self]
    have hsd : β (D' ∆ A') = β (A ∆ D) := by
      rw [hD'def, hA'def, ← Set.preimage_symmDiff, infinitePi_preimage_shift _ (hD.symmDiff hA'),
        symmDiff_comm]
    have h1 := abs_toReal_sub_le_of_subset_union β (P := D ∩ D') (Q := A ∩ A')
      (D := (A ∆ D) ∪ (D' ∆ A'))
      (by
        intro x hx
        by_cases hq : x ∈ A ∩ A'
        · exact Or.inl hq
        · right
          simp only [Set.mem_inter_iff] at hx hq
          simp only [Set.mem_union, Set.mem_symmDiff]
          tauto)
      (by
        intro x hx
        by_cases hq : x ∈ D ∩ D'
        · exact Or.inl hq
        · right
          simp only [Set.mem_inter_iff] at hx hq
          simp only [Set.mem_union, Set.mem_symmDiff]
          tauto)
    have h2 := abs_toReal_sub_le_of_subset_union β (P := D) (Q := A) (D := A ∆ D)
      (by intro x hx; by_cases hq : x ∈ A <;> simp_all)
      (by intro x hx; by_cases hq : x ∈ D <;> simp_all)
    have hε' : (β (A ∆ D)).toReal ≤ ε := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAD.le
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have hU : (β ((A ∆ D) ∪ (D' ∆ A'))).toReal ≤ 2 * ε := by
      have := ENNReal.toReal_mono (by finiteness) (measure_union_le (μ := β) (A ∆ D) (D' ∆ A'))
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsd] at this
      linarith
    rw [hDD, hind, ENNReal.toReal_mul] at h1
    have hx0 : 0 ≤ (β D).toReal := ENNReal.toReal_nonneg
    have hx1 : (β D).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    have ha0 : 0 ≤ (β A).toReal := ENNReal.toReal_nonneg
    have ha1 : (β A).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    set x := (β D).toReal
    set a := (β A).toReal
    have e1 : |x - a * a| ≤ 2 * ε := h1.trans hU
    have e2 : |a - x| ≤ ε := by rw [abs_sub_comm]; exact h2.trans hε'
    have e4 : |a + x| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have e3 : |a * a - x ^ 2| ≤ 2 * ε := by
      rw [show a * a - x ^ 2 = (a - x) * (a + x) by ring, abs_mul]
      calc |a - x| * |a + x| ≤ ε * 2 := mul_le_mul e2 e4 (abs_nonneg _) hε.le
        _ = 2 * ε := by ring
    calc |x - x ^ 2| = |(x - a * a) + (a * a - x ^ 2)| := by ring_nf
      _ ≤ |x - a * a| + |a * a - x ^ 2| := abs_add_le _ _
      _ ≤ 4 * ε := by linarith
  rcases eq_zero_or_one_of_abs_sub_sq_le hsq with h0 | h1
  · left
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0 with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  · right
    rw [← ENNReal.ofReal_toReal (measure_ne_top β D), h1, ENNReal.ofReal_one]

theorem ergodicSMul_bernoulliProduct {L : Type*} [MulAction H L] [MeasurableSpace L]
    [MeasurableSingletonClass L] [Fintype L] [Nonempty L] [MulAction.IsPretransitive H L]
    (H' : Subgroup H) [Infinite H'] (htriv : ∀ h ∈ H', ∀ ℓ : L, h • ℓ = ℓ) :
    ErgodicSMul H (BernoulliProduct H L B) (bernoulliProductMeasure H L B) where
  measure_preimage_smul h s hs := by
    rw [← Measure.map_apply (measurable_bernoulliProduct_smul h) hs,
      bernoulliProductMeasure_map_smul]
  aeconst_of_forall_preimage_smul_ae_eq {E} hE hinv := by
    classical
    set β := Measure.infinitePi fun _ : H => uniformOn (Set.univ : Set B) with hβ
    set c : ENNReal := (Fintype.card L : ENNReal)⁻¹ with hc
    have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
    have hslice : ∀ S : Set (BernoulliProduct H L B), MeasurableSet S →
        bernoulliProductMeasure H L B S = ∑ ℓ : L, c * β (Prod.mk ℓ ⁻¹' S) := by
      intro S hS
      show ((uniformOn (Set.univ : Set L)).prod β) S = _
      rw [Measure.prod_apply hS, lintegral_fintype]
      refine sum_congr rfl fun ℓ _ => ?_
      rw [uniformOn_singleton_univ, mul_comm]
    have hmeasE : ∀ ℓ : L, MeasurableSet (Prod.mk ℓ ⁻¹' E : Set (H → B)) :=
      fun ℓ => measurable_prodMk_left hE
    have hpre : ∀ (g : H) (ℓ : L), β ((shift g ⁻¹' (Prod.mk (g • ℓ) ⁻¹' E)) ∆
        (Prod.mk ℓ ⁻¹' E : Set (H → B))) = 0 := by
      intro g ℓ
      have h0 : bernoulliProductMeasure H L B (((g • ·) ⁻¹' E) ∆ E) = 0 :=
        measure_symmDiff_eq_zero_iff.2 (hinv g)
      rw [hslice _ ((measurable_bernoulliProduct_smul g hE).symmDiff hE)] at h0
      have h1 := (sum_eq_zero_iff.1 h0) ℓ (mem_univ _)
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hc0
      · exact h2
    have heq : ∀ (g : H) (ℓ : L), β (Prod.mk (g • ℓ) ⁻¹' E : Set (H → B)) =
        β (Prod.mk ℓ ⁻¹' E : Set (H → B)) := by
      intro g ℓ
      rw [← infinitePi_preimage_shift g (hmeasE (g • ℓ))]
      exact measure_congr (measure_symmDiff_eq_zero_iff.1 (hpre g ℓ))
    have h01 : ∀ ℓ : L, β (Prod.mk ℓ ⁻¹' E : Set (H → B)) = 0 ∨
        β (Prod.mk ℓ ⁻¹' E : Set (H → B)) = 1 := by
      intro ℓ
      refine infinitePi_eq_zero_or_one (H' := H') (hmeasE ℓ) fun h hh => ?_
      have := hpre h ℓ
      rwa [htriv h hh ℓ] at this
    obtain ⟨ℓ₀⟩ := (inferInstance : Nonempty L)
    have hall : ∀ ℓ : L, β (Prod.mk ℓ ⁻¹' E : Set (H → B)) =
        β (Prod.mk ℓ₀ ⁻¹' E : Set (H → B)) := by
      intro ℓ
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H ℓ₀ ℓ
      exact heq g ℓ₀
    have hμE : bernoulliProductMeasure H L B E = β (Prod.mk ℓ₀ ⁻¹' E : Set (H → B)) := by
      rw [hslice E hE, sum_congr rfl fun ℓ _ => by rw [hall ℓ], sum_const, card_univ,
        nsmul_eq_mul, ← mul_assoc, hc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
        one_mul]
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hE, hμE]
    exact h01 ℓ₀

end B0195
