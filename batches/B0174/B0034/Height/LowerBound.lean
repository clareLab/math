module

public import B0034.Height.Basic
public import B0034.Matrix.Converse

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements NumberField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem log_minorCount_div_two_le_graphHeight (A : Matrix (Fin n) (Fin n) K) :
    Real.log (minorCount A) / 2 ≤ graphHeight A := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset (Fin n) × Finset (Fin n)),
      P = univ.filter fun p => minor A p.1 p.2 ≠ 0 := ⟨_, rfl⟩
  have hmemP : ∀ p, p ∈ P ↔ minor A p.1 p.2 ≠ 0 := fun p => by
    rw [hP, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hm : (minorCount A : ℝ) = P.card := by
    rw [minorCount, Nat.card_eq_fintype_card, Fintype.card_subtype, hP]
  have hm1 : (1 : ℝ) ≤ P.card := by
    rw [← hm]
    exact_mod_cast one_le_minorCount A
  have hmpos : (0 : ℝ) < P.card := by linarith
  have hempty : ((∅ : Finset (Fin n)), (∅ : Finset (Fin n))) ∈ P :=
    (hmemP _).mpr (by rw [minor_empty]; exact one_ne_zero)
  have hσ : ∀ σ : K →+* ℂ, Real.log P.card +
      2 / P.card * ∑ p ∈ P, Real.log ‖σ (minor A p.1 p.2)‖ ≤
        Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) := by
    intro σ
    have hpos : ∀ p ∈ P, 0 < ‖σ (minor A p.1 p.2)‖ ^ 2 := fun p hp => by
      have : σ (minor A p.1 p.2) ≠ 0 := (map_ne_zero σ).mpr ((hmemP p).mp hp)
      positivity
    have hdet : ∑ p ∈ P, ‖σ (minor A p.1 p.2)‖ ^ 2 ≤ ((1 + (A.map σ)ᴴ * A.map σ).det.re) := by
      rw [re_det_one_add_conjTranspose_mul_self]
      simp only [minor_map]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ P) fun p _ _ => sq_nonneg _
    have hSpos : 0 < ∑ p ∈ P, ‖σ (minor A p.1 p.2)‖ ^ 2 := sum_pos hpos ⟨_, hempty⟩
    have hw : ∑ _p ∈ P, (1 / P.card : ℝ) = 1 := by
      rw [sum_const, nsmul_eq_mul]
      field_simp
    have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := P)
      (w := fun _ => 1 / (P.card : ℝ)) (p := fun p => ‖σ (minor A p.1 p.2)‖ ^ 2)
      (fun _ _ => by positivity) hw (fun p hp => Set.mem_Ioi.mpr (hpos p hp))
    simp only [smul_eq_mul] at hjensen
    rw [← mul_sum, ← mul_sum] at hjensen
    have hlog : Real.log (1 / P.card * ∑ p ∈ P, ‖σ (minor A p.1 p.2)‖ ^ 2) =
        Real.log (∑ p ∈ P, ‖σ (minor A p.1 p.2)‖ ^ 2) - Real.log P.card := by
      rw [Real.log_mul (by positivity) hSpos.ne', one_div, Real.log_inv]
      ring
    have hsq : ∀ p ∈ P, Real.log (‖σ (minor A p.1 p.2)‖ ^ 2) =
        2 * Real.log ‖σ (minor A p.1 p.2)‖ := fun p _ => by
      rw [Real.log_pow]
      norm_num
    rw [sum_congr rfl hsq, hlog] at hjensen
    have hmono := Real.log_le_log hSpos hdet
    have h2 : 2 / (P.card : ℝ) * ∑ p ∈ P, Real.log ‖σ (minor A p.1 p.2)‖ =
        1 / P.card * ∑ p ∈ P, 2 * Real.log ‖σ (minor A p.1 p.2)‖ := by
      rw [← mul_sum]
      ring
    rw [h2]
    linarith
  have hv : ∀ v : FinitePlace K, 1 / (P.card : ℝ) * ∑ p ∈ P, Real.log (v (minor A p.1 p.2)) ≤
      Real.log (univ.sup' univ_nonempty
        fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) := by
    intro v
    have h1 : ∀ p ∈ P, Real.log (v (minor A p.1 p.2)) ≤ Real.log (univ.sup' univ_nonempty
        fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) := fun p hp =>
      Real.log_le_log (FinitePlace.pos_iff.mpr ((hmemP p).mp hp))
        (le_sup' (fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) (mem_univ p))
    have h2 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul] at h2
    calc 1 / (P.card : ℝ) * ∑ p ∈ P, Real.log (v (minor A p.1 p.2))
        ≤ 1 / P.card * (P.card * Real.log (univ.sup' univ_nonempty
          fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.log (univ.sup' univ_nonempty
          fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) := by
          field_simp
  have hfin : ∀ p ∈ P,
      (Function.mulSupport fun v : FinitePlace K => v (minor A p.1 p.2)).Finite :=
    fun p hp => FinitePlace.hasFiniteMulSupport ((hmemP p).mp hp)
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace K),
      ∀ p ∈ P, ∀ v : FinitePlace K, v (minor A p.1 p.2) ≠ 1 → v ∈ S := by
    refine ⟨P.attach.biUnion fun p => (hfin p.1 p.2).toFinset, fun p hp v hv => ?_⟩
    rw [mem_biUnion]
    exact ⟨⟨p, hp⟩, mem_attach _ _, (Set.Finite.mem_toFinset _).mpr hv⟩
  have hmax1 : ∀ v : FinitePlace K, v ∉ S → univ.sup' univ_nonempty
      (fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) = 1 := by
    intro v hvS
    apply le_antisymm
    · refine sup'_le _ _ fun p _ => ?_
      show v (minor A p.1 p.2) ≤ 1
      by_cases hp : p ∈ P
      · by_contra hlt
        exact hvS (hS p hp v fun h => hlt (le_of_eq h))
      · rw [not_not.mp ((hmemP p).not.mp hp), map_zero]
        exact zero_le_one
    · have := le_sup' (fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2))
        (mem_univ ((∅ : Finset (Fin n)), (∅ : Finset (Fin n))))
      simp only [minor_empty, map_one] at this
      exact this
  have hsupp_max : Function.support (fun v : FinitePlace K => Real.log (univ.sup' univ_nonempty
      fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2))) ⊆ ↑S := by
    intro v hv
    by_contra hvS
    exact hv (by show Real.log _ = 0; rw [hmax1 v hvS, Real.log_one])
  have hsupp_p : ∀ p ∈ P, Function.support
      (fun v : FinitePlace K => Real.log (v (minor A p.1 p.2))) ⊆ ↑S := by
    intro p hp v hv
    by_contra hvS
    have h1 : v (minor A p.1 p.2) = 1 := by
      by_contra h1
      exact hvS (hS p hp v h1)
    exact hv (by show Real.log (v (minor A p.1 p.2)) = 0; rw [h1, Real.log_one])
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcard : (Fintype.card (K →+* ℂ) : ℝ) = Module.finrank ℚ K := by
    exact_mod_cast NumberField.Embeddings.card K ℂ
  have hemb := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (K →+* ℂ))) => hσ σ
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hcard, ← mul_sum, sum_comm] at hemb
  have hplace : 1 / (P.card : ℝ) * ∑ p ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (minor A p.1 p.2)) ≤
      ∑ᶠ v : FinitePlace K, Real.log (univ.sup' univ_nonempty
        fun p : Finset (Fin n) × Finset (Fin n) => v (minor A p.1 p.2)) := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_max]
    have h1 : ∀ p ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (minor A p.1 p.2)) =
        ∑ v ∈ S, Real.log (v (minor A p.1 p.2)) :=
      fun p hp => finsum_eq_sum_of_support_subset _ (hsupp_p p hp)
    rw [sum_congr rfl h1, sum_comm, mul_sum]
    exact sum_le_sum fun v _ => hv v
  have hsum0 : ∑ p ∈ P, ∑ σ : K →+* ℂ, Real.log ‖σ (minor A p.1 p.2)‖ =
      - ∑ p ∈ P, ∑ᶠ v : FinitePlace K, Real.log (v (minor A p.1 p.2)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    have := sum_log_embeddings_add_finsum_log _ ((hmemP p).mp hp)
    linarith
  have hlin : 2 / (P.card : ℝ) * ∑ p ∈ P, ∑ σ : K →+* ℂ, Real.log ‖σ (minor A p.1 p.2)‖ =
      - (2 * (1 / (P.card : ℝ) * ∑ p ∈ P, ∑ᶠ v : FinitePlace K,
        Real.log (v (minor A p.1 p.2)))) := by
    rw [hsum0]
    ring
  unfold graphHeight
  rw [le_div_iff₀ hd, hm]
  linarith

end B0034
