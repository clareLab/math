module

public import B0154.Parity.Forward

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S₁ S₂ S₃ S₄ T₁ T₂ T₃ T₄ : Type} [Fintype Ω]

theorem condEntropy_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S₁} {f' : Ω → T₁}
    {g : Ω → S₂} {g' : Ω → T₂} (hf : ∀ ω ω', f ω = f ω' ↔ f' ω = f' ω')
    (hg : ∀ ω ω', g ω = g ω' ↔ g' ω = g' ω') : condEntropy μ f g = condEntropy μ f' g' := by
  unfold condEntropy
  rw [entropy_congr hμ fun ω ω' _ _ => hg ω ω',
    entropy_congr hμ (f := fun ω => (f ω, g ω)) (g := fun ω => (f' ω, g' ω))
      fun ω ω' _ _ => by simp only [Prod.mk.injEq, hf, hg]]

theorem condMutualInfo_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {f : Ω → S₁} {f' : Ω → T₁}
    {g : Ω → S₂} {g' : Ω → T₂} {h : Ω → S₃} {h' : Ω → T₃}
    (hf : ∀ ω ω', f ω = f ω' ↔ f' ω = f' ω') (hg : ∀ ω ω', g ω = g ω' ↔ g' ω = g' ω')
    (hh : ∀ ω ω', h ω = h ω' ↔ h' ω = h' ω') :
    condMutualInfo μ f g h = condMutualInfo μ f' g' h' := by
  unfold condMutualInfo
  rw [entropy_congr hμ fun ω ω' _ _ => hh ω ω',
    entropy_congr hμ (f := fun ω => (f ω, h ω)) (g := fun ω => (f' ω, h' ω))
      fun ω ω' _ _ => by simp only [Prod.mk.injEq, hf, hh],
    entropy_congr hμ (f := fun ω => (g ω, h ω)) (g := fun ω => (g' ω, h' ω))
      fun ω ω' _ _ => by simp only [Prod.mk.injEq, hg, hh],
    entropy_congr hμ (f := fun ω => (f ω, g ω, h ω)) (g := fun ω => (f' ω, g' ω, h' ω))
      fun ω ω' _ _ => by simp only [Prod.mk.injEq, hf, hg, hh]]

theorem ingletonDeficit_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {U : Ω → S₁} {U' : Ω → T₁}
    {V : Ω → S₂} {V' : Ω → T₂} {A : Ω → S₃} {A' : Ω → T₃} {B : Ω → S₄} {B' : Ω → T₄}
    (hU : ∀ ω ω', U ω = U ω' ↔ U' ω = U' ω') (hV : ∀ ω ω', V ω = V ω' ↔ V' ω = V' ω')
    (hA : ∀ ω ω', A ω = A ω' ↔ A' ω = A' ω') (hB : ∀ ω ω', B ω = B ω' ↔ B' ω = B' ω') :
    ingletonDeficit μ U V A B = ingletonDeficit μ U' V' A' B' := by
  unfold ingletonDeficit
  rw [mutualInfo_congr hμ hU hV, condMutualInfo_congr hμ hU hV hA,
    condMutualInfo_congr hμ hU hV hB, mutualInfo_congr hμ hA hB]

theorem errorTermsLE_congr {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {U : Ω → S₁} {U' : Ω → T₁}
    {V : Ω → S₂} {V' : Ω → T₂} {A : Ω → S₃} {A' : Ω → T₃} {B : Ω → S₄} {B' : Ω → T₄}
    (hU : ∀ ω ω', U ω = U ω' ↔ U' ω = U' ω') (hV : ∀ ω ω', V ω = V ω' ↔ V' ω = V' ω')
    (hA : ∀ ω ω', A ω = A ω' ↔ A' ω = A' ω') (hB : ∀ ω ω', B ω = B ω' ↔ B' ω = B' ω') {t : ℝ}
    (h : ErrorTermsLE μ U V A B t) : ErrorTermsLE μ U' V' A' B' t := by
  unfold ErrorTermsLE at h ⊢
  rwa [← condMutualInfo_congr hμ hU hA hV, ← condMutualInfo_congr hμ hV hA hU,
    ← condMutualInfo_congr hμ hU hB hV, ← condMutualInfo_congr hμ hV hB hU]

theorem card_image_imageFactorization_le {μ : Ω → ℝ} (U : Ω → S₁) (V : Ω → S₂) {K : ℝ}
    (h : ∀ v, (((univ.filter fun ω => V ω = v ∧ 0 < μ ω).image U).card : ℝ) ≤ K)
    (v : {s // s ∈ univ.image V}) :
    (((univ.filter fun ω => imageFactorization V ω = v ∧ 0 < μ ω).image
      (imageFactorization U)).card : ℝ) ≤ K := by
  refine le_trans ?_ (h v.1)
  norm_cast
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro x hx
  simp only [mem_coe, mem_image, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨ω, ⟨h1, h2⟩, rfl⟩ := hx
  exact ⟨ω, ⟨congrArg Subtype.val h1, h2⟩, rfl⟩

end

end B0154
