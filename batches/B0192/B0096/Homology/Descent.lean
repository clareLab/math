module

public import B0096.Homology.Carriers
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

variable {k : Type*} [Field k] {H : Type*} [Group H] (Λ : Subgroup H)
  {X Y Z : Type*} [MulAction H X] [MulAction H Y] [MulAction H Z]

theorem isEquivariant_comp {f : (Y →₀ k) →ₗ[k] (Z →₀ k)} {g : (X →₀ k) →ₗ[k] (Y →₀ k)}
    (hf : IsEquivariant (H := H) f) (hg : IsEquivariant (H := H) g) :
    IsEquivariant (H := H) (f.comp g) := fun h v => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, hf]

theorem isEquivariant_sub {f g : (X →₀ k) →ₗ[k] (Y →₀ k)} (hf : IsEquivariant (H := H) f)
    (hg : IsEquivariant (H := H) g) : IsEquivariant (H := H) (f - g) := fun h v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, hf, hg, map_sub]

theorem isEquivariant_id :
    IsEquivariant (H := H) (LinearMap.id : (X →₀ k) →ₗ[k] (X →₀ k)) := fun _ _ => rfl

theorem descend_single (f : (X →₀ k) →ₗ[k] (Y →₀ k)) (o : MulAction.orbitRel.Quotient Λ X) :
    descend Λ f (single o 1) = orbitProjection Λ (f (single o.out 1)) := by
  rw [descend, linearCombination_single, one_smul]

theorem descend_comp {f : (Y →₀ k) →ₗ[k] (Z →₀ k)} {g : (X →₀ k) →ₗ[k] (Y →₀ k)}
    (hf : IsEquivariant (H := H) f) :
    descend Λ (f.comp g) = (descend Λ f).comp (descend Λ g) :=
  linearMap_ext_single fun o => by
    rw [LinearMap.comp_apply, descend_single, descend_single, descend_orbitProjection Λ hf,
      LinearMap.comp_apply]

theorem descend_id : descend Λ (LinearMap.id : (X →₀ k) →ₗ[k] (X →₀ k)) = LinearMap.id :=
  linearMap_ext_single fun o => by
    rw [descend_single, LinearMap.id_apply, LinearMap.id_apply, orbitProjection_single,
      Quotient.out_eq]

theorem descend_sub (f g : (X →₀ k) →ₗ[k] (Y →₀ k)) :
    descend Λ (f - g) = descend Λ f - descend Λ g :=
  linearMap_ext_single fun o => by
    rw [LinearMap.sub_apply, descend_single, descend_single, descend_single, LinearMap.sub_apply,
      map_sub]

theorem descend_zero : descend Λ (0 : (X →₀ k) →ₗ[k] (Y →₀ k)) = 0 :=
  linearMap_ext_single fun o => by
    rw [descend_single, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

theorem descend_surjective {f : (X →₀ k) →ₗ[k] (Y →₀ k)} (hf : IsEquivariant (H := H) f)
    (hs : Function.Surjective f) : Function.Surjective (descend Λ f) := by
  intro w
  obtain ⟨v, rfl⟩ := orbitProjection_surjective Λ w
  obtain ⟨u, rfl⟩ := hs v
  exact ⟨orbitProjection Λ u, descend_orbitProjection Λ hf u⟩

theorem isComplex_descend {Ξ : ℕ → Type*} [∀ n, MulAction H (Ξ n)]
    {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)} (hd : ∀ n, IsEquivariant (H := H) (d n))
    (hc : IsComplex (C := fun n => Ξ n →₀ k) d) :
    IsComplex (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k)
      (fun n => descend Λ (d n)) := fun n => by
  rw [← descend_comp Λ (hd n), hc n, descend_zero]

theorem finite_orbitRel_subgroup [Finite (MulAction.orbitRel.Quotient H X)] [Λ.Normal]
    [Λ.FiniteIndex] : Finite (MulAction.orbitRel.Quotient Λ X) := by
  refine Finite.of_surjective (fun p : (H ⧸ Λ) × MulAction.orbitRel.Quotient H X =>
    (Quotient.mk _ ((p.1.out : H) • p.2.out) : MulAction.orbitRel.Quotient Λ X)) ?_
  intro y
  induction y using Quotient.inductionOn with
  | h x =>
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1
    (MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel H X) x))
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul Λ g⁻¹
  refine ⟨(QuotientGroup.mk g⁻¹, Quotient.mk _ x), Quotient.sound (MulAction.orbitRel_apply.2
    (MulAction.mem_orbit_iff.2 ⟨⟨g⁻¹ * l * g, ?_⟩, ?_⟩))⟩
  · simpa using (inferInstance : Λ.Normal).conj_mem _ l.2 g⁻¹
  · change (g⁻¹ * l * g) • x = (QuotientGroup.mk g⁻¹ : H ⧸ Λ).out • (Quotient.mk _ x).out
    rw [hl, ← hg, ← mul_smul]

end

end B0096
