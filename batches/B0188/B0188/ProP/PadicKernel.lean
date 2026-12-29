module

public import B0188.ProP.PadicSection
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section

open B0183

namespace B0188

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Q : Type v} [Group Q] [TopologicalSpace Q]
  (f : G →* Q) (t : Q →* G) (hf : Continuous f) (ht : Continuous t)
  (he : Function.LeftInverse f t)

include hf ht he in
theorem exists_kernel_homeomorph :
    ∃ e : f.ker × Q ≃ₜ G, ∀ x, e x = x.1.val * t x.2 := by
  let e : f.ker × Q ≃ₜ G :=
    { toFun := fun x => x.1.val * t x.2
      invFun := fun y => (⟨y * (t (f y))⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, f y)
      left_inv := by
        rintro ⟨x, y⟩
        have hx := MonoidHom.mem_ker.mp x.property
        ext <;> simp [hx, he _]
      right_inv := by intro y; simp
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
        (ht.comp continuous_snd)
      continuous_invFun := by
        apply Continuous.prodMk _ hf
        apply Continuous.subtype_mk
        exact continuous_id.mul (ht.comp hf).inv }
  exact ⟨e, fun _ => rfl⟩

include hf ht he in
theorem exists_finite_normal_generators (hfin : TopologicallyGeneratedByFiniteSet G) :
    ∃ S : Finset G, (S : Set G) ⊆ f.ker ∧
      ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → (S : Set G) ⊆ N → f.ker ≤ N := by
  classical
  obtain ⟨T, hd⟩ := hfin
  let r := fun x => x * (t (f x))⁻¹
  refine ⟨T.image r, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    change f (r x) = 1
    simp [r, he _]
  intro N hn hc hN
  let q := QuotientGroup.mk' N
  have heq : Set.EqOn q (q.comp (t.comp f)) (T : Set G) := by
    intro x hx
    have hm : r x ∈ N := hN (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hq : q (r x) = 1 := by
      change (QuotientGroup.mk (r x) : G ⧸ N) = 1
      rwa [QuotientGroup.eq_one_iff]
    unfold r at hq
    rw [map_mul, map_inv] at hq
    exact mul_inv_eq_one.mp hq
  have hcl : IsClosed {x | r x ∈ N} :=
    hc.preimage (continuous_id.mul (ht.comp hf).inv)
  intro x hx
  have hmem : r x ∈ N := by
    apply closure_minimal _ hcl (hd x)
    intro y hy
    have hy' : q y = q (t (f y)) := MonoidHom.eqOn_closure heq hy
    change r y ∈ N
    rw [← QuotientGroup.eq_one_iff]
    change q (y * (t (f y))⁻¹) = 1
    rw [map_mul, map_inv, hy', mul_inv_cancel]
  simpa [r, MonoidHom.mem_ker.mp hx] using hmem

theorem IsProPGroup.padic_kernel {p : ℕ} [Fact p.Prime] [CompactSpace G] [T2Space G]
    (hG : IsProPGroup p G) (hfin : TopologicallyGeneratedByFiniteSet G)
    (hb : FreeByPadicIntegers p G) :
    ∃ (f : G →* Multiplicative ℤ_[p]) (t : Multiplicative ℤ_[p] →* G),
      Continuous f ∧ Continuous t ∧ Function.LeftInverse f t ∧ HasCountableFreeBasis p f.ker ∧
      (∃ e : f.ker × Multiplicative ℤ_[p] ≃ₜ G, ∀ x, e x = x.1.val * t x.2) ∧
      ∃ S : Finset G, (S : Set G) ⊆ f.ker ∧
        ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → (S : Set G) ⊆ N → f.ker ≤ N := by
  obtain ⟨f, hf, hs, hb⟩ := hb
  obtain ⟨g, hg⟩ := hs (Multiplicative.ofAdd 1)
  obtain ⟨t, ht, he, _⟩ := exists_padic_section hG f hf g hg
  exact ⟨f, t, hf, ht, he, hb, exists_kernel_homeomorph f t hf ht he,
    exists_finite_normal_generators f t hf ht he hfin⟩

end B0188
