module

public import B0198.RamifiedCharacters.Algebra.ProcyclicLifting
public import Mathlib.Topology.Algebra.Group.Quotient

public section

namespace B0198.RamifiedCharacters

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]

theorem procyclic_image (π : G →* H) (hp : Continuous π) (x : G) :
    π '' (procyclicSubgroup x : Set G) = (procyclicSubgroup (π x) : Set H) := by
  rw [procyclic_closure, procyclic_closure,
    (hp.isClosedMap.closure_image_eq_of_continuous hp _).symm, ← Set.range_comp]
  simp only [Function.comp_def, map_pow]

theorem procyclic_product (π : G →* H) (hp : Continuous π) (sur : Function.Surjective π)
    (x y : G)
    (fac : ∀ g : G, ∃ a ∈ procyclicSubgroup x, ∃ b ∈ procyclicSubgroup y, π (a * b) = π g)
    (dis : ∀ a ∈ procyclicSubgroup x, ∀ b ∈ procyclicSubgroup y, π a = π b → π b = 1) :
    Function.Bijective (fun z : procyclicSubgroup (π x) × procyclicSubgroup (π y) =>
      (z.1 : H) * (z.2 : H)) := by
  have trivial (a : H) (ha : a ∈ (procyclicSubgroup (π x) : Set H))
      (hb : a ∈ (procyclicSubgroup (π y) : Set H)) : a = 1 := by
    rw [← procyclic_image π hp x] at ha
    rw [← procyclic_image π hp y] at hb
    obtain ⟨b, h, rfl⟩ := hb
    obtain ⟨c, hc, e⟩ := ha
    exact dis c hc b h e
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ e
    change a.val * b.val = c.val * d.val at e
    have eq : a.val⁻¹ * c.val = b.val * d.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
    have ac := trivial _ ((procyclicSubgroup (π x)).mul_mem
      ((procyclicSubgroup (π x)).inv_mem a.property) c.property)
      (by
        rw [eq]
        exact (procyclicSubgroup (π y)).mul_mem b.property
          ((procyclicSubgroup (π y)).inv_mem d.property))
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp ac)) (Subtype.ext
      (mul_inv_eq_one.mp (eq.symm.trans ac)))
  · intro h
    obtain ⟨g, rfl⟩ := sur h
    obtain ⟨a, ha, b, hb, eq⟩ := fac g
    refine ⟨(⟨π a, ?_⟩, ⟨π b, ?_⟩), (map_mul π a b).symm.trans eq⟩
    · exact (show π a ∈ (procyclicSubgroup (π x) : Set H) by
        rw [← procyclic_image π hp x]; exact ⟨a, ha, rfl⟩)
    · exact (show π b ∈ (procyclicSubgroup (π y) : Set H) by
        rw [← procyclic_image π hp y]; exact ⟨b, hb, rfl⟩)

theorem quotient_zero_dimensional [ZeroDimensionalSpace G] (N : Subgroup G) [N.Normal]
    [IsClosed (N : Set G)] : ZeroDimensionalSpace (G ⧸ N) := by
  let π := QuotientGroup.mk' N
  have cp : Continuous π := continuous_quotient_mk'
  have op : IsOpenMap π := QuotientGroup.isOpenMap_coe
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) ?_
  intro a U ha hu
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N a
  obtain ⟨V, hV, hx, sub⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show x ∈ π ⁻¹' U from ha) (hu.preimage cp)
  exact ⟨π '' V, ⟨(hV.1.isCompact.image cp).isClosed, op _ hV.2⟩, ⟨x, hx, rfl⟩,
    Set.image_subset_iff.mpr sub⟩

omit [CompactSpace G] in
theorem quotient_period (N : Subgroup G) [N.Normal] (x : G)
    (test : ∀ n : ℕ, ∃ U : Subgroup G, IsOpen (U : Set G) ∧ N ≤ U ∧
      ∀ k : ℕ, x ^ k ∈ U → 2 ^ n ∣ k) : infiniteTwoPart (QuotientGroup.mk' N x) := by
  let π := QuotientGroup.mk' N
  intro n
  obtain ⟨U, op, sub, dv⟩ := test n
  have ho : IsOpenMap π := QuotientGroup.isOpenMap_coe
  refine ⟨π '' (U : Set G), ho _ op, ⟨1, U.one_mem, map_one π⟩, fun k hk => dv k ?_⟩
  obtain ⟨a, ha, e⟩ := hk
  have eq : π (a⁻¹ * x ^ k) = 1 := by rw [map_mul, map_inv, map_pow, e]; exact inv_mul_cancel _
  exact (U.mul_mem_cancel_left (U.inv_mem ha)).mp (sub ((QuotientGroup.eq_one_iff _).mp eq))

end B0198.RamifiedCharacters
