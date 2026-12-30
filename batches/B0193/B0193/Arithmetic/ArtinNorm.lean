module

public import B0193.Arithmetic.PrimaryPrimeClasses
public import B0193.Arithmetic.OrdinaryBaseChange
public import B0193.Algebra.AbelianProPQuotient
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.FieldTheory.Separable

public section

open NumberField
open scoped nonZeroDivisors

namespace B0193

theorem primary_artin_transport {p : ℕ} [Fact p.Prime] {K L Ω : Type}
    [Field K] [Field L] [Field Ω] [Algebra K Ω] [Algebra L Ω]
    [NumberField K] [NumberField L] [IsAlgClosure K Ω] [IsAlgClosure L Ω]
    {u : OrdinaryQuotient p L Ω ≃* PrimaryClasses p L} (hu : IsPrimaryArtinInverse u)
    (e : OrdinaryQuotient p K Ω ≃* PrimaryClasses p K)
    (N : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K))
    (τ : Ω ≃+* Ω) (r : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[K] Ω)) (hr : ∀ g x, r g (τ x) = τ (g x))
    (h : ∀ (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal] (σ : Ω ≃ₐ[L] Ω),
      IsAbsoluteFrobenius P σ → ∀ v : (Ideal (𝓞 L))⁰, v.val = P.comap (integerEmbedding L Ω) →
      ∀ c : ℕ, ClassGroup.mk0 v ^ c ∈ PrimaryClasses p L →
        N (ClassGroup.mk0 v ^ c) = (e (QuotientGroup.mk (r (σ ^ c)))).val) :
    ∀ g : Ω ≃ₐ[L] Ω, N (u (QuotientGroup.mk g)).val = (e (QuotientGroup.mk (r g))).val := by
  obtain ⟨cr, hi, hc⟩ := absolute_transport L K Ω τ r hr
  obtain ⟨f, ⟨_, hf⟩, _⟩ := (abelian_pro_p_map p _ _ (ordinaryRelations L Ω)
    (ordinaryRelations K Ω) r cr (fun g hg => (or_congr (hi g) (hc g)).mpr hg)).2
  let a := N.comp ((PrimaryClasses p L).subtype.comp u.toMonoidHom)
  let b := (PrimaryClasses p K).subtype.comp (e.toMonoidHom.comp f)
  have he : a = b := by
    refine primary_artin_ext hu a b ?_
    intro P hP σ hσ v hv c hc'
    change N (u (QuotientGroup.mk (σ ^ c))).val = (e (f (QuotientGroup.mk (σ ^ c)))).val
    rw [hu P σ hσ v hv c hc', hf]
    exact h P σ hσ v hv c hc'
  intro g
  have H := DFunLike.congr_fun he (QuotientGroup.mk g)
  change N (u (QuotientGroup.mk g)).val = (e (f (QuotientGroup.mk g))).val at H
  rwa [hf] at H

attribute [local instance] FractionRing.liftAlgebra in
theorem artin_norm : Statements.ArtinNorm := by
  intro p hp K L Ω _ _ _ _ _ _ _ _ _ _ e u he hu N hN
  let : IsAlgClosure L Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top L (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  let r : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[K] Ω) :=
    ⟨⟨fun g => g.restrictScalars K, rfl⟩, fun _ _ => rfl⟩
  refine primary_artin_transport hu e N (RingEquiv.refl Ω) r (fun _ _ => rfl) ?_
  intro P hP σ hσ w hw c hc
  obtain ⟨g, hg⟩ := (absolute_frobenius K Ω P).1
  let d := (P.comap (integerEmbedding L Ω)).inertiaDeg (𝓞 K)
  let v₀ := P.comap (integerEmbedding K Ω)
  have hv : v₀.IsMaximal := maximal_contraction K Ω P
  let v : (Ideal (𝓞 K))⁰ :=
    ⟨v₀, mem_nonZeroDivisors_iff_ne_zero.mpr (Ideal.IsMaximal.ne_bot_of_isIntegral_int v₀)⟩
  have hn : N (ClassGroup.mk0 w ^ c) = ClassGroup.mk0 v ^ (d * c) := by
    have hm : w.val.IsMaximal := hw.symm ▸ maximal_contraction L Ω P
    have hl : w.val.LiesOver v₀ := ⟨by rw [hw, contraction_under]⟩
    have hw' : Ideal.relNorm (𝓞 K) w.val = (v ^ d).val := by
      rw [Ideal.relNorm_eq_pow_of_isMaximal w.val v₀, hw]
      rfl
    rw [map_pow, hN w (v ^ d) hw', map_pow, pow_mul]
  have hx : ClassGroup.mk0 v ^ (d * c) ∈ PrimaryClasses p K := by
    rw [← hn]
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.mp hc
    exact CommGroup.mem_primaryComponent.mpr ⟨k, by rw [← map_pow, hk, map_one]⟩
  let q := QuotientGroup.mk' (abelianProPKernel p (ordinaryRelations K Ω))
  have hq : q (r σ) = q (g ^ d) := by
    have hi := frobenius_restriction K L Ω P g σ hg hσ
    have hz : q (r σ * (g ^ d)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ((abelian_pro_p_quotient p _ (ordinaryRelations K Ω)).2.1
        (.inl ⟨P, hP, Ideal.mem_inertia.mp hi⟩))
    rwa [map_mul, map_inv, mul_inv_eq_one] at hz
  change _ = (e (q (r (σ ^ c)))).val
  rw [hn, map_pow, map_pow, hq, ← map_pow q, ← pow_mul]
  exact (he P g hg v rfl _ hx).symm

end B0193
