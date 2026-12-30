module

public import B0193.Algebra.ProjectionKernel
public import B0193.Algebra.SmallNormCokernel

public section

namespace B0193

open Submodule

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem surjection_of_scalar_image (U V : Submodule R M) (r : R)
    (h : V = Ideal.span {r} • U) : ∃ f : U →ₗ[R] V, Function.Surjective f := by
  let f : U →ₗ[R] V := (r • U.subtype).codRestrict V (fun x => by
    rw [h]
    exact smul_mem_smul (Ideal.mem_span_singleton_self _) x.property)
  refine ⟨f, ?_⟩
  rintro ⟨v, hv⟩
  rw [h, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hv
  obtain ⟨x, hx, he⟩ := hv
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

theorem scalar_image_chain (J : ℕ → Submodule R M) (r : ℕ → R) {n₀ : ℕ}
    (h : ∀ i ≥ n₀, J (i + 1) = Ideal.span {r i} • J i) (n : ℕ) (hn : n₀ ≤ n) :
    ∃ f : J n₀ →ₗ[R] J n, Function.Surjective f := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨LinearMap.id, Function.surjective_id⟩
  | succ i hi ih =>
    obtain ⟨g, hg⟩ := surjection_of_scalar_image _ _ _ (h i hi)
    obtain ⟨f, hf⟩ := ih
    exact ⟨g.comp f, hg.comp hf⟩

theorem scalar_quotient_card (I : Ideal R) (U V W : Submodule R M)
    (hv : V = I • U) (hw : W = I • V) (f : U →ₗ[R] V)
    (hf : Function.Surjective f) [Finite (M ⧸ V)] [Finite (M ⧸ W)] :
    Nat.card (M ⧸ W) * Nat.card (M ⧸ U) ≤ Nat.card (M ⧸ V) * Nat.card (M ⧸ V) := by
  have : Finite (M ⧸ (I • U)) := by rwa [← hv]
  have : Finite (M ⧸ (I • V)) := by rwa [← hw]
  obtain ⟨hU, ha⟩ := card_quotient_smul U I
  obtain ⟨_, hb⟩ := card_quotient_smul V I
  rw [← hv] at ha
  rw [← hw] at hb
  obtain ⟨g, hg⟩ := quotient_surjection I f hf
  rw [← hb, mul_assoc]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective g hg)) ?_
  rw [mul_left_comm, ha]

end B0193
