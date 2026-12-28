module

public import B0176.Valuation.TranslationStabilizer

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

abbrev Column (K : Type u) (X : Type w) (r : ℕ) := Fin r × List X → K

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {j : Fin r}

def Normalized (j : Fin r) (s : Column K X r) : Prop :=
  ConstantsVanish j s ∧ s (j, []) = 1

def IntegralMultiple (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ))
    (s : Column K X r) (a : K) : Prop :=
  (fun i => ofCoeffs s i * C a) ∈ integralPreimage v P

def Lifts (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ)) (j : Fin r)
    (a : K) (s : Column K X r) : Prop := Normalized j s ∧ IntegralMultiple P v s a

def HasCommonLift (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ))
    (j : Fin r) : Prop :=
  ∃ s, Normalized j s ∧ ∀ a ∈ leadingIdeal v P j, IntegralMultiple P v s a

theorem integralMultiple_iff {a : K} {s : Column K X r} :
    IntegralMultiple P v s a ↔ ∀ i w, evalForm (coeffForm P w i) s * a ∈ integer v := by
  unfold IntegralMultiple
  change (∀ i w, ((P *ᵥ fun j => ofCoeffs s j * C a) i).coeff w ∈ integer v) ↔ _
  simp only [mulVec_mul_C, coeff_mul_C, evalForm_coeffForm_eq]

theorem IntegralMultiple.mono {a b : K} {s : Column K X r} (h : IntegralMultiple P v s a)
    (ha : a ≠ 0) (hle : v a ≤ v b) : IntegralMultiple P v s b := by
  rw [integralMultiple_iff] at h ⊢
  intro i w
  have he := (integer v).mul_mem (h i w) ((mul_inv_mem_integer_iff ha).mpr hle)
  rwa [mul_assoc, mul_comm b, ← mul_assoc a, mul_inv_cancel₀ ha, one_mul] at he

theorem Lifts.mono {a b : K} {s : Column K X r} (h : Lifts P v j a s)
    (ha : a ≠ 0) (hle : v a ≤ v b) : Lifts P v j b s :=
  ⟨h.1, h.2.mono ha hle⟩

theorem exists_normalized_lift {a : K} (ha : a ∈ leadingIdeal v P j) (ha0 : a ≠ 0) :
    ∃ s, Lifts P v j a s := by
  obtain ⟨u, hu, hu0, hua⟩ := ha
  let s := fun i => u i * C a⁻¹
  refine ⟨coeffs s, ⟨fun i hi => ?_, ?_⟩, ?_⟩
  · change (u i * C a⁻¹).coeff [] = 0
    rw [coeff_mul_C, show (u i).coeff [] = 0 from hu0 i hi, zero_mul]
  · change (u j * C a⁻¹).coeff [] = 1
    rw [coeff_mul_C, hua, mul_inv_cancel₀ ha0]
  · unfold IntegralMultiple
    rw [ofCoeffs_coeffs]
    have he : (fun i => s i * C a) = u := by
      funext i
      ext w
      simp only [s, coeff_mul_C, inv_mul_cancel_right₀ ha0]
    rwa [he]

theorem exists_nonzero_of_no_common (h : ¬ HasCommonLift P v j) :
    ∃ a ∈ leadingIdeal v P j, a ≠ 0 := by
  by_contra! hz
  refine h ⟨fun p => if p.1 = j then 1 else 0,
    ⟨fun i hi => ite_eq_right (ne_of_lt (show i < j from hi)), ite_eq_left rfl⟩,
    fun a ha => ?_⟩
  rw [hz a ha, integralMultiple_iff]
  exact fun _ _ => by rw [mul_zero]; exact (integer v).zero_mem

theorem not_cofinal_of_no_common (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (h : ¬ HasCommonLift P v j) :
    ¬ CofinalCoset (leadingThresholds P v j) := by
  intro hc
  obtain ⟨s, hs0, hs1, hs⟩ := exists_lift_of_cofinalCoset P hsurj j hc
  refine h ⟨coeffs s, ⟨hs0, hs1⟩, fun a ha => ?_⟩
  unfold IntegralMultiple
  rw [ofCoeffs_coeffs]
  exact hs a ha

theorem Lifts.affine {a b : K} {s t : Column K X r} (hs : Lifts P v j a s)
    (ht : Lifts P v j a t) (ha : a ≠ 0) (hb : b ≠ 0) (hle : v a ≤ v b) :
    Lifts P v j b (s + (a * b⁻¹) • (t - s)) := by
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hs.1.1 i hi,
      ht.1.1 i hi, sub_self, smul_zero, add_zero]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hs.1.2, ht.1.2, sub_self, smul_zero,
      add_zero]
  · rw [integralMultiple_iff]
    intro i w
    rw [map_add, map_smul, map_sub, smul_eq_mul, add_mul, mul_right_comm (a * b⁻¹),
      inv_mul_cancel_right₀ hb, mul_comm a, sub_mul]
    exact (integer v).add_mem (integralMultiple_iff.mp (hs.2.mono ha hle) i w)
      ((integer v).sub_mem (integralMultiple_iff.mp ht.2 i w) (integralMultiple_iff.mp hs.2 i w))

end B0176.Series
