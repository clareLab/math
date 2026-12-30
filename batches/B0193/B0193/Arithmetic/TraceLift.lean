module

public import B0193.Statements.Main
import Mathlib.GroupTheory.GroupAction.ConjAct

public section

namespace B0193

private theorem conjugation_power {G : Type} [Group G] (τ x : G) (i : ℕ) :
    (MulAut.conj τ).toMonoidHom^[i] x = τ ^ i * x * (τ ^ i)⁻¹ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    change τ * (τ ^ i * x * (τ ^ i)⁻¹) * τ⁻¹ = _
    rw [pow_succ', mul_inv_rev]
    simp only [mul_assoc]

private theorem trace_image_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (p r : ℕ) (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] (τ σ : Ω ≃ₐ[K] Ω)
    (h : ∀ i : ℕ, τ ^ i * (σ ^ i)⁻¹ ∈ H) :
    traceImage p r H (MulAut.conj τ).toMonoidHom ≤
      traceImage p r H (MulAut.conj σ).toMonoidHom := by
  unfold traceImage
  rw [AddSubgroup.closure_le]
  rintro _ ⟨x, y, hy, rfl⟩
  let z := fun i : ℕ => MulAut.conjNormal (σ ^ i) x
  refine AddSubgroup.subset_closure ⟨x, z, fun i => (conjugation_power σ x.val i).symm, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  let t : H := ⟨_, h i⟩
  have he : y i = t * z i * t⁻¹ := by
    apply Subtype.ext
    rw [hy, conjugation_power]
    change τ ^ i * x.val * (τ ^ i)⁻¹ =
      τ ^ i * (σ ^ i)⁻¹ * (σ ^ i * x.val * (σ ^ i)⁻¹) * (τ ^ i * (σ ^ i)⁻¹)⁻¹
    group
  let q := QuotientGroup.mk' (unramifiedKernel K Ω p H)
  apply congrArg Additive.ofMul
  change q (y i) = q (z i)
  rw [he, map_mul, map_mul, map_inv, mul_comm (q t), mul_inv_cancel_right]

theorem trace_lift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (p r : ℕ)
    (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] (τ σ : Ω ≃ₐ[K] Ω)
    (h : (QuotientGroup.mk τ : (Ω ≃ₐ[K] Ω) ⧸ H) = QuotientGroup.mk σ) :
    traceImage p r H (MulAut.conj τ).toMonoidHom =
      traceImage p r H (MulAut.conj σ).toMonoidHom := by
  have ht (a b : Ω ≃ₐ[K] Ω) (he : QuotientGroup.mk' H a = QuotientGroup.mk' H b)
      (i : ℕ) : a ^ i * (b ^ i)⁻¹ ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H _ = 1
    rw [map_mul, map_inv, map_pow, map_pow, he, mul_inv_cancel]
  exact le_antisymm (trace_image_le p r H τ σ (ht τ σ h))
    (trace_image_le p r H σ τ (ht σ τ h.symm))

end B0193
