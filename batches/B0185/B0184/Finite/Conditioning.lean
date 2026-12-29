module

public import B0184.Finite.Mixture
public import B0184.Cost.Uncertainty

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω ι α β γ : Type} [Fintype Ω] {μ : Ω → ℝ}

def given (μ : Ω → ℝ) (J : Ω → ι) (j : ι) := condLaw μ (fun i => J i = j)

theorem given_eq (μ : Ω → ℝ) (J : Ω → ι) (j : ι) (i : Ω) :
    given μ J j i = if J i = j then μ i / law μ J j else 0 := rfl

theorem isLaw_given (hμ : IsLaw μ) {J : Ω → ι} {j : ι} (hj : 0 < law μ J j) :
    IsLaw (given μ J j) := by
  constructor
  · intro i
    rw [given_eq]
    split
    · exact div_nonneg (hμ.1 i) hj.le
    · exact le_rfl
  · simp only [given_eq]
    rw [← sum_filter, ← sum_div]
    exact div_self hj.ne'

theorem law_given (μ : Ω → ℝ) (J : Ω → ι) (j : ι) (f : Ω → α) (x : α) :
    law (given μ J j) f x = law μ (fun i => (J i, f i)) (j, x) / law μ J j := by
  rw [law_def, law_def, sum_filter, sum_filter, sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : J i = j <;> by_cases h : f i = x <;> simp [given_eq, e, h]

theorem entropy_given (hμ : IsLaw μ) (J : Ω → ι) (f : Ω → α) :
    entropy μ (fun i => (J i, f i)) = entropy μ J +
      ∑ j ∈ supportImage μ J, law μ J j * entropy (given μ J j) f := by
  let F := fun i => (J i, f i)
  have he : entropy μ F =
      ∑ z ∈ supportImage μ J ×ˢ univ.image f, negMulLog (law μ F z) := by
    rw [entropy_eq_sum_support hμ.1]
    apply sum_subset
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hz
      exact mem_product.mpr ⟨mem_supportImage.mpr ⟨i, hi, rfl⟩, mem_image_of_mem _ (mem_univ i)⟩
    · intro z _ hz
      rw [law_eq_zero_of_notMem hμ.1 hz, negMulLog_zero]
  rw [he, sum_product, entropy_eq_sum_support hμ.1, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hp := law_pos_of_mem hμ.1 hj
  have hw := isLaw_given hμ hp
  have hs : ∑ x ∈ univ.image f, law (given μ J j) f x = 1 := by
    rw [← hw.2]
    simp only [law_def]
    exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _
  have hx : ∀ x, law μ F (j, x) = law μ J j * law (given μ J j) f x := by
    intro x
    rw [law_given, mul_div_cancel₀ _ hp.ne']
  simp only [hx, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hs, one_mul, entropy]

def IsFnOf (μ : Ω → ℝ) (J : Ω → ι) (f : Ω → α) :=
  ∀ i k, 0 < μ i → 0 < μ k → f i = f k → J i = J k

omit [Fintype Ω] in
theorem IsFnOf.pair_left {J : Ω → ι} {f : Ω → α} (hf : IsFnOf μ J f) (g : Ω → β) :
    IsFnOf μ J (fun i => (f i, g i)) :=
  fun i k hi hk e => hf i k hi hk (Prod.mk.inj e).1

omit [Fintype Ω] in
theorem IsFnOf.pair_right {J : Ω → ι} {f : Ω → α} (hf : IsFnOf μ J f) (g : Ω → β) :
    IsFnOf μ J (fun i => (g i, f i)) :=
  fun i k hi hk e => hf i k hi hk (Prod.mk.inj e).2

theorem IsFnOf.entropy_eq (hμ : IsLaw μ) {J : Ω → ι} {f : Ω → α} (hf : IsFnOf μ J f) :
    entropy μ f = entropy μ J +
      ∑ j ∈ supportImage μ J, law μ J j * entropy (given μ J j) f := by
  rw [← entropy_given hμ]
  exact entropy_congr hμ.1 fun i k hi hk =>
    ⟨fun e => Prod.ext (hf i k hi hk e) e, fun e => (Prod.mk.inj e).2⟩

end B0184
