module

public import B0184.Cost.Extension

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

def sumWeight (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) : Ω₁ ⊕ Ω₂ → ℝ := Sum.elim w₁ w₂

theorem entropy_pair_le_add {μ : Ω → ℝ} (hμ : IsLaw μ) (f : Ω → α) (h : Ω → β) :
    entropy μ (fun ω => (f ω, h ω)) ≤ entropy μ f + entropy μ h := by
  have := mutualInfo_nonneg hμ f h
  unfold mutualInfo at this
  linarith

theorem law_sumWeight (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) (f : Ω₁ ⊕ Ω₂ → α) (c : α) :
    law (sumWeight w₁ w₂) f c =
      law w₁ (fun a => f (Sum.inl a)) c + law w₂ (fun b => f (Sum.inr b)) c := by
  simp only [law_def, sum_filter, Fintype.sum_sum_type, sumWeight, Sum.elim_inl, Sum.elim_inr]

theorem sum_sumWeight (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) :
    ∑ ω, sumWeight w₁ w₂ ω = ∑ a, w₁ a + ∑ b, w₂ b := by
  simp only [Fintype.sum_sum_type, sumWeight, Sum.elim_inl, Sum.elim_inr]

omit [Fintype Ω₁] [Fintype Ω₂] in
theorem sumWeight_nonneg {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : ∀ a, 0 ≤ w₁ a)
    (h₂ : ∀ b, 0 ≤ w₂ b) (ω : Ω₁ ⊕ Ω₂) : 0 ≤ sumWeight w₁ w₂ ω := by
  cases ω
  · exact h₁ _
  · exact h₂ _

theorem entropy_sumWeight {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : ∀ a, 0 ≤ w₁ a)
    (h₂ : ∀ b, 0 ≤ w₂ b) (f : Ω₁ ⊕ Ω₂ → α) (hd : ∀ a b, f (Sum.inl a) ≠ f (Sum.inr b)) :
    entropy (sumWeight w₁ w₂) f =
      entropy w₁ (fun a => f (Sum.inl a)) + entropy w₂ (fun b => f (Sum.inr b)) := by
  rw [entropy_eq (sumWeight_nonneg h₁ h₂), entropy_eq h₁, entropy_eq h₂, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    have h0 : law w₂ (fun b => f (Sum.inr b)) (f (Sum.inl a)) = 0 := by
      rw [law_def]
      refine sum_eq_zero fun b hb => ?_
      simp only [mem_filter, mem_univ, true_and] at hb
      exact absurd hb.symm (hd a b)
    rw [law_sumWeight, h0, add_zero]
    rfl
  · refine sum_congr rfl fun b _ => ?_
    have h0 : law w₁ (fun a => f (Sum.inl a)) (f (Sum.inr b)) = 0 := by
      rw [law_def]
      refine sum_eq_zero fun a ha => ?_
      simp only [mem_filter, mem_univ, true_and] at ha
      exact absurd ha (hd a b)
    rw [law_sumWeight, h0, zero_add]
    rfl

theorem entropy_smul {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {c : ℝ} (hc : 0 ≤ c) (f : Ω → α) :
    entropy (fun ω => c * μ ω) f = c * entropy μ f - c * log c * ∑ ω, μ ω := by
  have hcμ : ∀ ω, 0 ≤ c * μ ω := fun ω => mul_nonneg hc (hμ ω)
  have hlaw : ∀ x, law (fun ω => c * μ ω) f x = c * law μ f x := fun x => by
    rw [law_def, law_def, mul_sum]
  rw [entropy_eq hcμ, entropy_eq hμ, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [hlaw]
  rcases hc.eq_or_lt with h0 | h0
  · rw [← h0]
    ring
  · rcases (hμ ω).eq_or_lt with h1 | h1
    · rw [← h1]
      ring
    · rw [Real.log_mul h0.ne' (law_pos hμ f h1).ne']
      ring

theorem entropy_bool_flag (w₁ : Ω₁ → ℝ) (w₂ : Ω₂ → ℝ) :
    entropy (sumWeight w₁ w₂) (Sum.elim (fun _ => true) (fun _ => false)) =
      negMulLog (∑ a, w₁ a) + negMulLog (∑ b, w₂ b) := by
  rw [entropy, sum_subset (subset_univ _) fun x _ hx => ?_]
  · rw [Fintype.sum_bool, law_sumWeight, law_sumWeight]
    simp only [Sum.elim_inl, Sum.elim_inr, law_def]
    simp
  · have : law (sumWeight w₁ w₂) (Sum.elim (fun _ => true) (fun _ => false)) x = 0 := by
      rw [law_def]
      refine sum_eq_zero fun ω hω => ?_
      simp only [mem_filter, mem_univ, true_and] at hω
      subst hω
      exact absurd (by convert mem_image_of_mem _ (mem_univ ω)) hx
    rw [this, negMulLog_zero]

theorem costTOf_sumWeight {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : ∀ a, 0 ≤ w₁ a)
    (h₂ : ∀ b, 0 ≤ w₂ b) (X₁ : Ω₁ → α) (X₂ : Ω₂ → α) (Y₁ : Ω₁ → β) (Y₂ : Ω₂ → β)
    (C₁ : Ω₁ → γ) (C₂ : Ω₂ → γ) (D₁ : Ω₁ → δ) (D₂ : Ω₂ → δ) (hC : ∀ a b, C₁ a ≠ C₂ b)
    (hD : ∀ a b, D₁ a ≠ D₂ b) :
    costTOf (sumWeight w₁ w₂) (Sum.elim X₁ X₂) (Sum.elim Y₁ Y₂) (Sum.elim C₁ C₂)
      (Sum.elim D₁ D₂) = costTOf w₁ X₁ Y₁ C₁ D₁ + costTOf w₂ X₂ Y₂ C₂ D₂ := by
  simp only [costTOf, condMutualInfo, mutualInfo]
  rw [entropy_sumWeight h₁ h₂ (fun i => (Sum.elim X₁ X₂ i, Sum.elim C₁ C₂ i))
      fun a b h => hC a b (Prod.mk.inj h).2,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim Y₁ Y₂ i, Sum.elim C₁ C₂ i))
      fun a b h => hC a b (Prod.mk.inj h).2,
    entropy_sumWeight h₁ h₂ (Sum.elim C₁ C₂) hC,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim X₁ X₂ i, Sum.elim Y₁ Y₂ i, Sum.elim C₁ C₂ i))
      fun a b h => hC a b (Prod.mk.inj (Prod.mk.inj h).2).2,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim X₁ X₂ i, Sum.elim D₁ D₂ i))
      fun a b h => hD a b (Prod.mk.inj h).2,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim Y₁ Y₂ i, Sum.elim D₁ D₂ i))
      fun a b h => hD a b (Prod.mk.inj h).2,
    entropy_sumWeight h₁ h₂ (Sum.elim D₁ D₂) hD,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim X₁ X₂ i, Sum.elim Y₁ Y₂ i, Sum.elim D₁ D₂ i))
      fun a b h => hD a b (Prod.mk.inj (Prod.mk.inj h).2).2,
    entropy_sumWeight h₁ h₂ (fun i => (Sum.elim C₁ C₂ i, Sum.elim D₁ D₂ i))
      fun a b h => hC a b (Prod.mk.inj h).1]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem mutualInfo_sumWeight_ge {w₁ : Ω₁ → ℝ} {w₂ : Ω₂ → ℝ} (h₁ : ∀ a, 0 ≤ w₁ a)
    (h₂ : ∀ b, 0 ≤ w₂ b) (hs : ∑ a, w₁ a + ∑ b, w₂ b = 1) (X₁ : Ω₁ → α) (X₂ : Ω₂ → α)
    (Y₁ : Ω₁ → β) (Y₂ : Ω₂ → β) (φ : α × β → Bool)
    (hφ₁ : ∀ a, 0 < w₁ a → φ (X₁ a, Y₁ a) = true)
    (hφ₂ : ∀ b, 0 < w₂ b → φ (X₂ b, Y₂ b) = false) :
    mutualInfo w₁ X₁ Y₁ + mutualInfo w₂ X₂ Y₂ -
        2 * (negMulLog (∑ a, w₁ a) + negMulLog (∑ b, w₂ b)) ≤
      mutualInfo (sumWeight w₁ w₂) (Sum.elim X₁ X₂) (Sum.elim Y₁ Y₂) := by
  have hμ : IsLaw (sumWeight w₁ w₂) := ⟨sumWeight_nonneg h₁ h₂, by rw [sum_sumWeight, hs]⟩
  let F : Ω₁ ⊕ Ω₂ → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hF := entropy_bool_flag w₁ w₂
  have hXY : entropy (sumWeight w₁ w₂) (fun i => (Sum.elim X₁ X₂ i, Sum.elim Y₁ Y₂ i)) =
      entropy w₁ (fun a => (X₁ a, Y₁ a)) + entropy w₂ (fun b => (X₂ b, Y₂ b)) := by
    rw [entropy_congr hμ.1 (g := fun i => (F i, (Sum.elim X₁ X₂ i, Sum.elim Y₁ Y₂ i)))
      fun ω ω' hω hω' => ?_]
    · rw [entropy_sumWeight h₁ h₂ _ fun a b h => by simp [F] at h]
      simp only [F, Sum.elim_inl, Sum.elim_inr]
      congr 1
      · exact entropy_congr h₁ fun _ _ _ _ => by simp
      · exact entropy_congr h₂ fun _ _ _ _ => by simp
    · have key : ∀ ω, 0 < sumWeight w₁ w₂ ω →
          F ω = φ (Sum.elim X₁ X₂ ω, Sum.elim Y₁ Y₂ ω) := by
        intro ω hω
        cases ω with
        | inl a => exact (hφ₁ a hω).symm
        | inr b => exact (hφ₂ b hω).symm
      constructor
      · intro h
        rw [key ω hω, key ω' hω', h]
      · intro h
        exact (Prod.mk.inj h).2
  have hX := entropy_pair_le_add hμ F (Sum.elim X₁ X₂)
  have hY := entropy_pair_le_add hμ F (Sum.elim Y₁ Y₂)
  rw [entropy_sumWeight h₁ h₂ _ fun a b h => by simp [F] at h] at hX hY
  simp only [F, Sum.elim_inl, Sum.elim_inr] at hX hY
  rw [entropy_congr h₁ (f := fun a => (true, X₁ a)) (g := X₁) fun _ _ _ _ => by simp,
    entropy_congr h₂ (f := fun b => (false, X₂ b)) (g := X₂) fun _ _ _ _ => by simp] at hX
  rw [entropy_congr h₁ (f := fun a => (true, Y₁ a)) (g := Y₁) fun _ _ _ _ => by simp,
    entropy_congr h₂ (f := fun b => (false, Y₂ b)) (g := Y₂) fun _ _ _ _ => by simp] at hY
  simp only [mutualInfo]
  rw [hXY]
  have hF' : entropy (sumWeight w₁ w₂) F = negMulLog (∑ a, w₁ a) + negMulLog (∑ b, w₂ b) := hF
  linarith

theorem mutualInfo_smul {μ : Ω → ℝ} (hμ : IsLaw μ) {c : ℝ} (hc : 0 ≤ c) (f : Ω → α)
    (g : Ω → β) :
    mutualInfo (fun ω => c * μ ω) f g = c * mutualInfo μ f g - c * log c := by
  simp only [mutualInfo]
  rw [entropy_smul hμ.1 hc, entropy_smul hμ.1 hc, entropy_smul hμ.1 hc, hμ.2]
  ring

theorem costTOf_smul {μ : Ω → ℝ} (hμ : IsLaw μ) {c : ℝ} (hc : 0 ≤ c) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) (D : Ω → δ) :
    costTOf (fun ω => c * μ ω) X Y C D = c * costTOf μ X Y C D - c * log c := by
  simp only [costTOf, condMutualInfo, mutualInfo]
  rw [entropy_smul hμ.1 hc (fun i => (X i, C i)), entropy_smul hμ.1 hc (fun i => (Y i, C i)),
    entropy_smul hμ.1 hc C, entropy_smul hμ.1 hc (fun i => (X i, Y i, C i)),
    entropy_smul hμ.1 hc (fun i => (X i, D i)), entropy_smul hμ.1 hc (fun i => (Y i, D i)),
    entropy_smul hμ.1 hc D, entropy_smul hμ.1 hc (fun i => (X i, Y i, D i)),
    entropy_smul hμ.1 hc (fun i => (C i, D i)), hμ.2]
  ring

theorem costTOf_copy_const {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → α) (Y : Ω → β)
    {φ : α → γ} (hφ : Function.Injective φ) (c : δ) :
    costTOf μ X Y (fun ω => φ (X ω)) (fun _ => c) = mutualInfo μ X Y := by
  simp only [costTOf, condMutualInfo, mutualInfo]
  rw [entropy_congr hμ (f := fun i => (X i, φ (X i))) (g := X) fun _ _ _ _ => by
      simp [hφ.eq_iff],
    entropy_congr hμ (f := fun i => (Y i, φ (X i))) (g := fun i => (X i, Y i)) fun _ _ _ _ => by
      simp only [Prod.mk.injEq, hφ.eq_iff]; tauto,
    entropy_comp_injective hμ X hφ,
    entropy_congr hμ (f := fun i => (X i, Y i, φ (X i))) (g := fun i => (X i, Y i))
      fun _ _ _ _ => by simp only [Prod.mk.injEq, hφ.eq_iff]; tauto,
    entropy_congr hμ (f := fun i => (X i, c)) (g := X) fun _ _ _ _ => by simp,
    entropy_congr hμ (f := fun i => (Y i, c)) (g := Y) fun _ _ _ _ => by simp,
    entropy_congr hμ (f := fun i => (X i, Y i, c)) (g := fun i => (X i, Y i))
      fun _ _ _ _ => by simp,
    entropy_congr hμ (f := fun i => (φ (X i), c)) (g := X) fun _ _ _ _ => by simp [hφ.eq_iff]]
  ring

end B0184
