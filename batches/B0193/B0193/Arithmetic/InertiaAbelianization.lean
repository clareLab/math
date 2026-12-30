module

public import B0193.Arithmetic.AbelianExponent
public import B0193.Arithmetic.ContractionConjugacy
public import B0193.Arithmetic.UnramifiedExtension
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

theorem inertia_abelianization {p d : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin d → PadicInt p))
    (cπ : Continuous π) (sπ : Function.Surjective π)
    (P : Ideal (integralClosure ℤ Ω)) [P.IsMaximal]
    (hP : ∀ Q : Ideal (integralClosure ℤ Ω), Q.IsMaximal →
      (Q.inertia (Ω ≃ₐ[K] Ω)).map π ≠ ⊥ →
      Q.comap (integerEmbedding K Ω) = P.comap (integerEmbedding K Ω))
    (h : abelianProPKernel p (ordinaryRelations K Ω) = ⊤)
    {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (f : (Ω ≃ₐ[K] Ω) →* A) (cf : Continuous f)
    (hf : unramifiedKernel K Ω p π.ker ≤ f.ker.comap π.ker.subtype) :
    ∀ x, f x ∈ (P.inertia (Ω ≃ₐ[K] Ω)).map f := by
  let G := Ω ≃ₐ[K] Ω
  let I := P.inertia G
  let S := ordinaryRelations K Ω
  have hi : IsClosed (I.map f : Set A) :=
    ((absolute_inertia K Ω P).1.isCompact.image cf).isClosed
  let L : ClosedSubgroup G := ⟨(I.map f).comap f, hi.preimage cf⟩
  have hker : f.ker ≤ L.toSubgroup := by
    intro x hx
    change f x ∈ I.map f
    rw [MonoidHom.mem_ker.mp hx]
    exact Subgroup.one_mem _
  have hs : S ⊆ L.toSubgroup := by
    intro x hx
    by_cases hz : π x = 1
    · have hmem : (⟨x, hz⟩ : π.ker) ∈ unramifiedKernel K Ω p π.ker :=
        Subgroup.mem_iInf.mpr fun i => i.property.2.2.1 hx
      exact hker (hf hmem)
    have hfin : x ∈ finiteInertia K Ω := hx.resolve_right fun hr =>
      hz ((real_splitting K Ω x hr).2 _ π)
    obtain ⟨Q, hQ, hxQ⟩ := hfin
    have hu : x ∈ Q.inertia G := Ideal.mem_inertia.mpr hxQ
    have hn : (Q.inertia G).map π ≠ ⊥ := fun he =>
      hz (show π x ∈ (⊥ : Subgroup _) from he ▸
        (show π x ∈ (Q.inertia G).map π from ⟨x, hu, rfl⟩))
    obtain ⟨g, _, hg⟩ := (contraction_conjugacy K Ω Q P).mp (hP Q hQ hn)
    change f x ∈ (P.inertia G).map f
    rw [hg]
    refine ⟨g * x * g⁻¹, ⟨x, hu, rfl⟩, ?_⟩
    rw [map_mul, map_mul, map_inv, mul_comm (f g), mul_inv_cancel_right]
  intro x
  change x ∈ L.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open L, Subgroup.mem_sInf]
  rintro V ⟨ho, hl⟩
  have hc := (Group.Abelianization.commutator_le_ker f).trans (hker.trans hl)
  have he := abelian_exponent p d G π cπ sπ (π.ker.subtype ⁻¹' S) V ho hc
    (hf.trans (Subgroup.comap_mono (hker.trans hl)))
  have hx : x ∈ abelianProPKernel p S := h.symm ▸ Subgroup.mem_top x
  exact Subgroup.mem_iInf.mp hx ⟨V, ho, hc, fun _ hw => hl (hs hw), he⟩

end B0193
