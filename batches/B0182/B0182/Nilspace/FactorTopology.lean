module

public import B0182.Nilspace.Topology
public import B0058.Structure.Commutative
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.InductiveDimension.Classes

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function Topology

variable {X : Type*} [TopologicalSpace X] {N : Nilspace X}

theorem hasClosedCubes_of_image {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace X]
    {M : Nilspace Y} (h : HasClosedCubes N) {f : X → Y} (hf : Continuous f)
    (hM : ∀ n, M.cube n = (fun c => f ∘ c) '' N.cube n) : HasClosedCubes M := by
  intro n
  rw [hM n]
  exact ((h n).isCompact.image (continuous_pi fun v => hf.comp (continuous_apply v))).isClosed

instance instTopologicalSpaceFactor (N : Nilspace X) (s : ℕ) : TopologicalSpace (N.Factor s) :=
  inferInstanceAs (TopologicalSpace (Quotient (N.relSetoid s)))

instance instCompactSpaceFactor [CompactSpace X] (N : Nilspace X) (s : ℕ) :
    CompactSpace (N.Factor s) :=
  inferInstanceAs (CompactSpace (Quotient (N.relSetoid s)))

theorem continuous_factorMap (s : ℕ) : Continuous (N.factorMap s) :=
  continuous_quotient_mk'

theorem isOpen_factor_iff {s : ℕ} {U : Set (N.Factor s)} :
    IsOpen U ↔ IsOpen (N.factorMap s ⁻¹' U) :=
  Iff.rfl

omit [TopologicalSpace X] in
theorem surjective_factorMap (s : ℕ) : Surjective (N.factorMap s) :=
  fun q => ⟨Quotient.out q, factorMap_out q⟩

theorem isOpenMap_factorMap [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    (hk : N.IsStep (m + 1)) : IsOpenMap (N.factorMap m) := by
  intro U hU
  rw [isOpen_factor_iff]
  have e : N.factorMap m ⁻¹' (N.factorMap m '' U) =
      ⋃ τ : N.StructureGroup m hk, (-τ).1 ⁻¹' U := by
    ext y
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨τ, hτ⟩ := StructureGroup.exists_eq (hk := hk) (factorMap_eq_iff.1 hxy)
      refine ⟨τ, ?_⟩
      rw [← hτ, StructureGroup.neg_apply_apply]
      exact hx
    · rintro ⟨τ, hτ⟩
      exact ⟨_, hτ, factorMap_eq_iff.2 (StructureGroup.rel_apply (-τ) y).symm⟩
  rw [e]
  exact isOpen_iUnion fun τ => hU.preimage (continuous_structureGroup_apply h (-τ))

theorem isOpenQuotientMap_factorMap [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    (hk : N.IsStep (m + 1)) : IsOpenQuotientMap (N.factorMap m) :=
  ⟨surjective_factorMap m, continuous_factorMap m, isOpenMap_factorMap h hk⟩

theorem t2Space_factor [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    (hk : N.IsStep (m + 1)) : T2Space (N.Factor m) := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_factorMap h hk)]
  have e : {q : X × X | N.factorMap m q.1 = N.factorMap m q.2} = {q : X × X | N.Rel m q.1 q.2} :=
    Set.ext fun q => factorMap_eq_iff
  rw [e]
  exact h.isClosed_rel m

theorem hasClosedCubes_factor [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    (hk : N.IsStep (m + 1)) : HasClosedCubes (N.factor m) := by
  have := t2Space_factor h hk
  refine hasClosedCubes_of_image h (continuous_factorMap m) fun n => ?_
  ext c
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', hc', rfl⟩
  · rintro ⟨c', hc', rfl⟩
    exact ⟨c', hc', rfl⟩

theorem exists_isClopen_superset_of_disjoint [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] {K C : Set X} (hK : IsClosed K) (hC : IsClosed C)
    (hKC : Disjoint K C) : ∃ U, IsClopen U ∧ K ⊆ U ∧ Disjoint U C := by
  classical
  have hV : ∀ z ∈ K, ∃ V : Set X, IsClopen V ∧ z ∈ V ∧ V ⊆ Cᶜ := fun z hz =>
    exists_isClopen_mem_of_isOpen hC.isOpen_compl (Set.disjoint_left.1 hKC hz)
  choose! V hVc hzV hVC using hV
  obtain ⟨t, hcover⟩ := hK.isCompact.elim_finite_subcover (fun z : K => V z)
    (fun z => (hVc z z.2).isOpen) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzV z hz⟩)
  refine ⟨⋃ z ∈ t, V z, isClopen_biUnion_finset fun z _ => hVc z z.2, hcover, ?_⟩
  refine Set.disjoint_left.2 fun x hx hxC => ?_
  obtain ⟨z, -, hz⟩ := Set.mem_iUnion₂.1 hx
  exact hVC z z.2 hz hxC

theorem totallyDisconnectedSpace_factor [CompactSpace X] [T2Space X]
    [TotallyDisconnectedSpace X] (h : HasClosedCubes N) {m : ℕ} (hk : N.IsStep (m + 1)) :
    TotallyDisconnectedSpace (N.Factor m) := by
  have := t2Space_factor h hk
  suffices TotallySeparatedSpace (N.Factor m) from inferInstance
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro f f' hff'
  have hcl : ∀ g : N.Factor m, IsClosed (N.factorMap m ⁻¹' {g}) := fun g =>
    isClosed_singleton.preimage (continuous_factorMap m)
  obtain ⟨U, hU, hKU, hUC⟩ := exists_isClopen_superset_of_disjoint (hcl f) (hcl f')
    (Set.disjoint_left.2 fun x hx hx' => hff' (hx.symm.trans hx'))
  refine ⟨N.factorMap m '' U, ⟨(hU.isClosed.isCompact.image (continuous_factorMap m)).isClosed,
    isOpenMap_factorMap h hk U hU.isOpen⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := surjective_factorMap m f
    exact ⟨x, hKU hx, hx⟩
  · rintro ⟨u, hu, hu'⟩
    exact Set.disjoint_left.1 hUC hu hu'

end B0182
