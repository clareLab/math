module

public import B0063.Extension.Basic
public import B0058.Structure.Group
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function

section Completion

variable {X : Type*} {N : Nilspace X}

variable (N) in
noncomputable def parallelCompletion (m : ℕ)
    (r : {r : (X × X) × X // N.Rel m r.1.1 r.1.2}) : X :=
  Classical.choose (exists_isParallel r.2 r.1.2)

theorem isParallel_parallelCompletion {m : ℕ} (r : {r : (X × X) × X // N.Rel m r.1.1 r.1.2}) :
    N.IsParallel (m + 1) r.1.1.1 r.1.1.2 r.1.2 (parallelCompletion N m r) :=
  Classical.choose_spec (exists_isParallel r.2 r.1.2)

theorem parallelCompletion_eq {m : ℕ} (hk : N.IsStep (m + 1))
    {r : {r : (X × X) × X // N.Rel m r.1.1 r.1.2}} {y : X}
    (h : N.IsParallel (m + 1) r.1.1.1 r.1.1.2 r.1.2 y) : parallelCompletion N m r = y :=
  (isParallel_parallelCompletion r).unique hk h

theorem structureGroup_apply_eq_parallelCompletion {m : ℕ} {hk : N.IsStep (m + 1)}
    (τ : N.StructureGroup m hk) (x₀ x : X) :
    τ.1 x = parallelCompletion N m ⟨((x₀, τ.1 x₀), x), StructureGroup.rel_apply τ x₀⟩ :=
  (parallelCompletion_eq hk (τ.2 x₀ x)).symm

end Completion

variable {X : Type*} [TopologicalSpace X]

def HasClosedCubes (N : Nilspace X) : Prop :=
  ∀ n, IsClosed (N.cube n)

variable {N : Nilspace X}

theorem HasClosedCubes.isClosed_cubeOn (h : HasClosedCubes N) (ι : Type*) [Fintype ι] :
    IsClosed (N.cubeOn ι) := by
  have e : N.cubeOn ι = (fun c : (ι → Fin 2) → X => fun v => c (v ∘ Fintype.equivFin ι)) ⁻¹'
      N.cube (Fintype.card ι) := by
    ext c
    exact B0063.Nilspace.mem_cubeOn_iff_equivFin
  rw [e]
  exact (h _).preimage (continuous_pi fun v => continuous_apply _)

theorem continuous_pointArrow_apply {α : Type*} [Fintype α] (v : α → Fin 2) :
    Continuous fun q : X × X => pointArrow q.1 q.2 v := by
  by_cases hv : ∀ a, v a = 1
  · simpa [pointArrow, hv] using continuous_snd
  · simpa [pointArrow, hv] using continuous_fst

theorem continuous_pointArrow {α : Type*} [Fintype α] :
    Continuous fun q : X × X => pointArrow (α := α) q.1 q.2 :=
  continuous_pi fun v => continuous_pointArrow_apply v

theorem HasClosedCubes.isClosed_rel (h : HasClosedCubes N) (s : ℕ) :
    IsClosed {q : X × X | N.Rel s q.1 q.2} :=
  (h.isClosed_cubeOn (Fin (s + 1))).preimage continuous_pointArrow

theorem continuous_arrow_pointArrow (k : ℕ) :
    Continuous fun q : (X × X) × (X × X) =>
      arrow (α := Fin k) (pointArrow (α := Unit) q.1.1 q.2.1)
        (pointArrow (α := Unit) q.1.2 q.2.2) := by
  have h1 : Continuous fun q : (X × X) × (X × X) => (q.1.2, q.2.2) := by fun_prop
  have h0 : Continuous fun q : (X × X) × (X × X) => (q.1.1, q.2.1) := by fun_prop
  refine continuous_pi fun v => ?_
  by_cases hv : ∀ a, v (Sum.inl a) = 1
  · simp only [arrow_of_forall hv]
    exact (continuous_pointArrow_apply _).comp h1
  · simp only [arrow_of_not hv]
    exact (continuous_pointArrow_apply _).comp h0

theorem HasClosedCubes.isClosed_isParallel (h : HasClosedCubes N) (k : ℕ) :
    IsClosed {q : (X × X) × (X × X) | N.IsParallel k q.1.1 q.1.2 q.2.1 q.2.2} :=
  (h.isClosed_cubeOn (Fin k ⊕ Unit)).preimage (continuous_arrow_pointArrow k)

theorem continuous_parallelCompletion [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    (hk : N.IsStep (m + 1)) : Continuous (parallelCompletion N m) := by
  refine continuous_of_isClosed_graph ?_
  have e : (parallelCompletion N m).graph =
      (fun q : {r : (X × X) × X // N.Rel m r.1.1 r.1.2} × X =>
        ((q.1.1.1.1, q.1.1.1.2), (q.1.1.2, q.2))) ⁻¹'
        {q : (X × X) × (X × X) | N.IsParallel (m + 1) q.1.1 q.1.2 q.2.1 q.2.2} := by
    ext q
    constructor
    · intro hq
      change parallelCompletion N m q.1 = q.2 at hq
      change N.IsParallel (m + 1) q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2
      rw [← hq]
      exact isParallel_parallelCompletion q.1
    · intro hq
      exact parallelCompletion_eq hk hq
  rw [e]
  refine (h.isClosed_isParallel (m + 1)).preimage ?_
  have h1 : Continuous fun q : {r : (X × X) × X // N.Rel m r.1.1 r.1.2} × X => q.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact (h1.fst.fst.prodMk h1.fst.snd).prodMk (h1.snd.prodMk continuous_snd)

theorem continuous_structureGroup_apply [CompactSpace X] (h : HasClosedCubes N) {m : ℕ}
    {hk : N.IsStep (m + 1)} (τ : N.StructureGroup m hk) : Continuous τ.1 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (τ.1 ⁻¹' s)]; exact isOpen_empty⟩
  · have e : τ.1 = fun x => parallelCompletion N m
        ⟨((x₀, τ.1 x₀), x), StructureGroup.rel_apply τ x₀⟩ :=
      funext fun x => structureGroup_apply_eq_parallelCompletion τ x₀ x
    rw [e]
    exact (continuous_parallelCompletion h hk).comp
      (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)

end B0182
