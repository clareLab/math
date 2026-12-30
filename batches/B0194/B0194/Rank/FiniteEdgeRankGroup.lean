module

public import B0194.Rank.VertexCenter

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {G : Type*} [Group G]

theorem ContainsCenterRanks.mono {L : AddSubgroup (L2 G)} {H K : Subgroup G}
    (h : ContainsCenterRanks L K) (hle : H ≤ K) : ContainsCenterRanks L H := by
  intro m n A
  let f := Subgroup.inclusion hle
  have he (x : MonoidAlgebra ℂ H) :
      MonoidAlgebra.mapDomain K.subtype (MonoidAlgebra.mapDomain f x) =
        MonoidAlgebra.mapDomain H.subtype x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.mapDomain_add,
        MonoidAlgebra.mapDomain_add, hx, hy]
    | single g c => rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.mapDomain_single]; rfl
  have h' := h _ _ (A.map (MonoidAlgebra.mapDomain f))
  have hm : (A.map (MonoidAlgebra.mapDomain f)).map (MonoidAlgebra.mapDomain K.subtype) =
      A.map (MonoidAlgebra.mapDomain H.subtype) := Matrix.ext fun i j => he (A i j)
  rwa [← centerRank_map, hm, centerRank_map H.subtype_injective] at h'

theorem TreeAction.containsCenterRanks_iff (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) (L : AddSubgroup (L2 G)) :
    (∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), centerRank A ∈ L) ↔
      ∀ v, ContainsCenterRanks L (T.stab v) := by
  constructor
  · intro h v m n A
    rw [← centerRank_map]
    exact h _ _ _
  intro hv m n A
  have he : ∀ H : Subgroup G, Finite H → ContainsCenterRanks L H := by
    intro H hH
    obtain ⟨v, h⟩ := T.exists_fixed_of_finite H
    exact (hv v).mono (fun g hg => h g hg)
  have h1 : centerTrace (lp.single 2 (1 : G) (1 : ℂ)) ∈ L := by
    let H : Subgroup G := ⊥
    let : DecidableEq H := Classical.typeDecidableEq H
    have hh := he H inferInstance 1 1 (1 : Mat (MonoidAlgebra ℂ H) 1 1)
    have hker : (convolveCLM (1 : Mat (MonoidAlgebra ℂ H) 1 1)).ker = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      change convolveCLM (1 : Mat (MonoidAlgebra ℂ H) 1 1) x = 0 at hx
      rwa [convolveCLM_one] at hx
    rw [centerRank, centerDimension_injective _ (convolveCLM_commutes _) hker,
      Fintype.card_fin, one_smul, induceCenter_centerTrace, l2Extend_single, map_one] at hh
    exact hh
  exact centerRank_mem_of_finite_edges L T hf h1 hv he A

theorem TreeAction.rankGroup_eq_of_finite_edges (T : TreeAction G)
    (hf : ∀ e : T.Edge, Finite (T.edgeStab e)) :
    rankGroup ⊤ G = ⨆ v, rankGroup ⊤ (T.stab v) := by
  let L := ⨆ v, rankGroup ⊤ (T.stab v)
  let e : L2 G →+ ℝ :=
    { toFun := fun v => ((v : G → ℂ) 1).re
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : ∀ (m n : ℕ) (A : Mat (MonoidAlgebra ℂ G) m n), centerRank A ∈ L.comap e := by
    rw [T.containsCenterRanks_iff hf]
    intro v m n A
    rw [← centerRank_map]
    change ((centerRank _ : G → ℂ) 1).re ∈ L
    rw [centerRank_one, Complex.ofReal_re, vnRank_map_hom (T.stab v).subtype_injective]
    exact (le_iSup (fun x => rankGroup ⊤ (T.stab x)) v) (vnRank_mem_rankGroup A)
  refine le_antisymm ?_ (iSup_le fun v => rankGroup_subgroup_le _ _)
  rw [rankGroup, AddSubgroup.closure_le]
  rintro _ ⟨m, n, A, rfl⟩
  have hh := h m n (A.map (toComplex ⊤))
  change ((centerRank (A.map (toComplex ⊤)) : G → ℂ) 1).re ∈ L at hh
  rwa [centerRank_one, Complex.ofReal_re] at hh

end B0194
