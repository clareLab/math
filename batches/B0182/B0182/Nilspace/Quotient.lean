module

public import B0182.Nilspace.Trivialization
public import B0182.Nilspace.Extension
public import Mathlib.Topology.DiscreteQuotient

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace Function Topology

universe u

theorem isDegreeLT_map {ι A A' : Type*} [Fintype ι] [AddCommGroup A] [AddCommGroup A'] {r : ℕ}
    {d : (ι → Fin 2) → A} (hd : IsDegreeLT ι r d) (f : A →+ A') :
    IsDegreeLT ι r fun v => f (d v) := by
  obtain ⟨a, ha, hda⟩ := hd
  refine ⟨fun S => f (a S), fun S hS => show f (a S) = 0 by rw [ha S hS, map_zero],
    fun v => ?_⟩
  change f (d v) = monomialSum (fun S => f (a S)) v
  rw [hda v]
  simp only [monomialSum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

theorem isDegreeLT_of_faces {X F G : Type*} [AddCommGroup G] {N : Nilspace X} {φ : X → F}
    {δ : X → G} {r : ℕ} (hr : 1 ≤ r)
    (hH : ∀ n ≤ r + 1, ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
      IsDegreeLT (Fin n) (r + 1) fun v => δ (c₁ v) - δ (c₂ v)) (n : ℕ) :
    ∀ c₁ ∈ N.cube n, ∀ c₂ ∈ N.cube n, φ ∘ c₁ = φ ∘ c₂ →
      IsDegreeLT (Fin n) (r + 1) fun v => δ (c₁ v) - δ (c₂ v) := by
  classical
  intro c₁ hc₁ c₂ hc₂ he
  rw [← B0063.mem_degreeNilspace_cube_iff (ht := hr), ← mem_cubeOn_fin]
  refine mem_cubeOn_of_faces (B0063.isStep_degreeNilspace hr) fun T hT b => ?_
  rw [B0063.Nilspace.mem_cubeOn_iff_equivFin, B0063.mem_degreeNilspace_cube_iff]
  have hg : IsDiscreteCubeMorphism
      (fun w : Fin (Fintype.card T) → Fin 2 => faceMap T b (w ∘ Fintype.equivFin T)) :=
    (IsDiscreteCubeMorphism.faceMap T b).comp
      (IsDiscreteCubeMorphism.reindex (Fintype.equivFin T))
  exact hH _ (by simpa using hT) _ (N.comp_mem _ hg c₁ hc₁) _ (N.comp_mem _ hg c₂ hc₂)
    (funext fun w => congrFun he _)

theorem isOpen_setOf_comp_mem {X G V : Type*} [TopologicalSpace X] [Finite V] {δ : X → G}
    (hδ : IsLocallyConstant δ) (W : Set (V → G)) : IsOpen {c : V → X | δ ∘ c ∈ W} := by
  have e : {c : V → X | δ ∘ c ∈ W} =
      ⋃ c₀ ∈ {c : V → X | δ ∘ c ∈ W}, ⋂ v, (fun c : V → X => c v) ⁻¹' (δ ⁻¹' {δ (c₀ v)}) := by
    ext c
    constructor
    · intro hc
      exact Set.mem_biUnion hc (Set.mem_iInter.2 fun v => rfl)
    · intro hc
      obtain ⟨c₀, hc₀, hcc⟩ := Set.mem_iUnion₂.1 hc
      have hcc' : δ ∘ c = δ ∘ c₀ := funext fun v => Set.mem_iInter.1 hcc v
      change δ ∘ c ∈ W
      rw [hcc']
      exact hc₀
  rw [e]
  exact isOpen_biUnion fun c₀ _ => isOpen_iInter_of_finite fun v =>
    (hδ {δ (c₀ v)}).preimage (continuous_apply v)

theorem continuous_sumElim_pair {X V : Type*} [TopologicalSpace X] :
    Continuous fun p : (V → X) × (V → X) => Sum.elim p.1 p.2 := by
  refine continuous_pi fun i => ?_
  rcases i with v | v
  · exact (continuous_apply v).comp continuous_fst
  · exact (continuous_apply v).comp continuous_snd

theorem isClosed_setOf_sumElim {X G V : Type*} [TopologicalSpace X] [Fintype V] {δ : X → G}
    (hδ : IsLocallyConstant δ) (W : Set (V ⊕ V → G)) :
    IsClosed {p : (V → X) × (V → X) | δ ∘ Sum.elim p.1 p.2 ∈ W} :=
  isOpen_compl_iff.1 ((isOpen_setOf_comp_mem hδ Wᶜ).preimage continuous_sumElim_pair)

theorem proj_eq_of_le {F : Type*} [TopologicalSpace F] {A B : DiscreteQuotient F} (h : A ≤ B)
    {a b : F} (hab : A.proj a = A.proj b) : B.proj a = B.proj b := by
  have e := congrArg (DiscreteQuotient.ofLE h) hab
  rwa [DiscreteQuotient.ofLE_proj, DiscreteQuotient.ofLE_proj] at e

theorem exists_discreteQuotient_separating {F K V : Type*} [TopologicalSpace F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [TopologicalSpace K] {u₁ u₂ : K → V → F}
    (hu₁ : ∀ v, Continuous fun k => u₁ k v) (hu₂ : ∀ v, Continuous fun k => u₂ k v)
    {S : Set K} (hS : IsCompact S) (hSu : ∀ k ∈ S, u₁ k ≠ u₂ k) :
    ∃ P : DiscreteQuotient F, ∀ k ∈ S, ∃ v, P.proj (u₁ k v) ≠ P.proj (u₂ k v) := by
  have : Nonempty (DiscreteQuotient F) := ⟨⊤⟩
  let t : DiscreteQuotient F → Set K := fun P => ⋂ v, {k | P.proj (u₁ k v) = P.proj (u₂ k v)}
  have htc : ∀ P, IsClosed (t P) := fun P => isClosed_iInter fun v =>
    isClosed_eq (P.proj_continuous.comp (hu₁ v)) (P.proj_continuous.comp (hu₂ v))
  have hst : Disjoint S (⋂ P, t P) := Set.disjoint_left.2 fun k hkS hkt =>
    hSu k hkS (funext fun v => DiscreteQuotient.eq_of_forall_proj_eq fun P =>
      Set.mem_iInter.1 (Set.mem_iInter.1 hkt P) v)
  have hdir : Directed (· ⊇ ·) t := fun P P' => ⟨P ⊓ P',
    fun k hk => Set.mem_iInter.2 fun v => proj_eq_of_le inf_le_left (Set.mem_iInter.1 hk v),
    fun k hk => Set.mem_iInter.2 fun v => proj_eq_of_le inf_le_right (Set.mem_iInter.1 hk v)⟩
  obtain ⟨P, hP⟩ := hS.elim_directed_family_closed t htc hst hdir
  refine ⟨P, fun k hk => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 hP hk
    (Set.mem_iInter.2 fun v => Classical.byContradiction fun h => hne ⟨v, h⟩)

end B0182
