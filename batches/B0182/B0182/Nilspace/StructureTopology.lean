module

public import B0182.Nilspace.FactorTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function Topology

variable {X : Type*} [TopologicalSpace X] {N : Nilspace X} {m : ℕ} {hk : N.IsStep (m + 1)}

instance instTopologicalSpaceStructureGroup (N : Nilspace X) (m : ℕ) (hk : N.IsStep (m + 1)) :
    TopologicalSpace (N.StructureGroup m hk) :=
  TopologicalSpace.induced (fun τ => τ.1) inferInstance

theorem continuous_structureGroup_val : Continuous fun τ : N.StructureGroup m hk => τ.1 :=
  continuous_induced_dom

theorem continuous_structureGroup_eval (x : X) :
    Continuous fun τ : N.StructureGroup m hk => τ.1 x :=
  (continuous_apply x).comp continuous_structureGroup_val

theorem continuous_structureGroup_iff {Z : Type*} [TopologicalSpace Z]
    {φ : Z → N.StructureGroup m hk} : Continuous φ ↔ ∀ x, Continuous fun z => (φ z).1 x :=
  continuous_induced_rng.trans continuous_pi_iff

omit [TopologicalSpace X] in
theorem structureGroup_apply_eq_parallelCompletion_of_eq (τ : N.StructureGroup m hk)
    {x₀ y : X} (hy : N.Rel m x₀ y) (h : τ.1 x₀ = y) (x : X) :
    τ.1 x = parallelCompletion N m ⟨((x₀, y), x), hy⟩ := by
  have hp := τ.2 x₀ x
  rw [h] at hp
  exact (parallelCompletion_eq hk hp).symm

omit [TopologicalSpace X] in
theorem neg_apply_eq_parallelCompletion (τ : N.StructureGroup m hk) (x : X) :
    (-τ).1 x = parallelCompletion N m ⟨((τ.1 x, x), x), (StructureGroup.rel_apply τ x).symm⟩ :=
  structureGroup_apply_eq_parallelCompletion_of_eq (-τ) _ (StructureGroup.neg_apply_apply τ x) x

theorem continuous_vadd_structureGroup [CompactSpace X] (h : HasClosedCubes N) :
    Continuous fun p : N.StructureGroup m hk × X => p.1.1 p.2 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩
  · have e : (fun p : N.StructureGroup m hk × X => p.1.1 p.2) = fun p => parallelCompletion N m
        ⟨((x₀, p.1.1 x₀), p.2), StructureGroup.rel_apply p.1 x₀⟩ :=
      funext fun p => structureGroup_apply_eq_parallelCompletion p.1 x₀ p.2
    rw [e]
    exact (continuous_parallelCompletion h hk).comp (Continuous.subtype_mk
      ((continuous_const.prodMk ((continuous_structureGroup_eval x₀).comp continuous_fst)).prodMk
        continuous_snd) _)

theorem isTopologicalAddGroup_structureGroup [CompactSpace X] (h : HasClosedCubes N) :
    IsTopologicalAddGroup (N.StructureGroup m hk) where
  continuous_add := continuous_structureGroup_iff.2 fun x =>
    (continuous_vadd_structureGroup h).comp
      (continuous_fst.prodMk ((continuous_structureGroup_eval x).comp continuous_snd))
  continuous_neg := continuous_structureGroup_iff.2 fun x => by
    have e : (fun τ : N.StructureGroup m hk => (-τ).1 x) = fun τ => parallelCompletion N m
        ⟨((τ.1 x, x), x), (StructureGroup.rel_apply τ x).symm⟩ :=
      funext fun τ => neg_apply_eq_parallelCompletion τ x
    rw [e]
    exact (continuous_parallelCompletion h hk).comp (Continuous.subtype_mk
      (((continuous_structureGroup_eval x).prodMk continuous_const).prodMk continuous_const) _)

theorem t2Space_structureGroup [T2Space X] : T2Space (N.StructureGroup m hk) :=
  Topology.IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ he =>StructureGroup.ext fun x => congrFun he x⟩

theorem compactSpace_structureGroup [CompactSpace X] (h : HasClosedCubes N) :
    CompactSpace (N.StructureGroup m hk) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton (N.StructureGroup m hk) :=
      ⟨fun τ τ' => StructureGroup.ext fun x => isEmptyElim x⟩
    exact ⟨Set.subsingleton_univ.isCompact⟩
  · let K : Set X := {y | N.Rel m x₀ y}
    have hK : IsClosed K := (h.isClosed_rel m).preimage (continuous_const.prodMk continuous_id)
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
    have hg := fun y : K => StructureGroup.exists_eq (hk := hk) (x := x₀) (y := y.1) y.2
    choose g hg using hg
    have hcont : Continuous g := by
      refine continuous_structureGroup_iff.2 fun x => ?_
      have e : (fun y : K => (g y).1 x) = fun y => parallelCompletion N m ⟨((x₀, y.1), x), y.2⟩ :=
        funext fun y => structureGroup_apply_eq_parallelCompletion_of_eq (g y) y.2 (hg y) x
      rw [e]
      exact (continuous_parallelCompletion h hk).comp (Continuous.subtype_mk
        ((continuous_const.prodMk continuous_subtype_val).prodMk continuous_const) _)
    have hsurj : Surjective g := fun τ =>
      ⟨⟨τ.1 x₀, StructureGroup.rel_apply τ x₀⟩, StructureGroup.eq_of_apply_eq (hg _)⟩
    exact ⟨by rw [← hsurj.range_eq]; exact isCompact_range hcont⟩

variable (N m hk) in
def invariantSubgroup {Q : Type*} (q : X → Q) : AddSubgroup (N.StructureGroup m hk) where
  carrier := {τ | ∀ x, q (τ.1 x) = q x}
  add_mem' := fun {τ σ} hτ hσ x => (hτ (σ.1 x)).trans (hσ x)
  zero_mem' := fun _ => rfl
  neg_mem' := fun {τ} hτ x => by
    have e := hτ ((-τ).1 x)
    rw [StructureGroup.apply_neg_apply] at e
    exact e.symm

omit [TopologicalSpace X] in
theorem mem_invariantSubgroup {Q : Type*} {q : X → Q} {τ : N.StructureGroup m hk} :
    τ ∈ invariantSubgroup N m hk q ↔ ∀ x, q (τ.1 x) = q x :=
  Iff.rfl

theorem isOpen_invariantSubgroup [CompactSpace X] (h : HasClosedCubes N) {Q : Type*}
    {q : X → Q} (hq : IsLocallyConstant q) :
    IsOpen (invariantSubgroup N m hk q : Set (N.StructureGroup m hk)) := by
  have := isTopologicalAddGroup_structureGroup (hk := hk) h
  have hf : IsLocallyConstant fun p : N.StructureGroup m hk × X => q (p.1.1 p.2) :=
    hq.comp_continuous (continuous_vadd_structureGroup h)
  have hg : IsLocallyConstant fun p : N.StructureGroup m hk × X => q p.2 :=
    hq.comp_continuous continuous_snd
  have hn : IsOpen {p : N.StructureGroup m hk × X | q (p.1.1 p.2) = q p.2} := by
    have e : {p : N.StructureGroup m hk × X | q (p.1.1 p.2) = q p.2} =
        ⋃ y : Q, {p | q (p.1.1 p.2) = y} ∩ {p | q p.2 = y} := by
      ext p
      constructor
      · intro hp
        exact Set.mem_iUnion.2 ⟨q p.2, hp, rfl⟩
      · intro hp
        obtain ⟨y, h1, h2⟩ := Set.mem_iUnion.1 hp
        exact (h1 : _ = y).trans (h2 : _ = y).symm
    rw [e]
    exact isOpen_iUnion fun y => (hf.isOpen_fiber y).inter (hg.isOpen_fiber y)
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : N.StructureGroup m hk))) isCompact_univ hn (by
      rintro ⟨τ, x⟩ ⟨hτ, -⟩
      rw [Set.mem_singleton_iff] at hτ
      subst hτ
      exact rfl)
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset
    (hu.mem_nhds (h0u (Set.mem_singleton _))) fun τ hτ x => ?_)
  exact huv (Set.mk_mem_prod hτ (hv (Set.mem_univ x)))

end B0182
