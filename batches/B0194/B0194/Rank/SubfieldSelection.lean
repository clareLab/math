module

public import B0194.Rank.SubfieldLattice
public import B0194.Rank.SubfieldDescent
public import B0194.Rank.RelativeWreath

@[expose] public noncomputable section

namespace B0194.PPSubspaceOver

open InvariantSubspace WreathProduct

universe u v

variable {ι κ : Type v} {F G H : Type u} [Group F] [Group G] [Group H]
  [Fintype ι] [Fintype κ] {k : Subfield ℂ}

theorem objective_le (W : InvariantSubspace ι G) (t : ℝ)
    {X : InvariantSubspace ι G} (hx : PPClosureOver k X) :
    dim (W ⊓ X) - t * dim X ≤ dim (W ⊓ selection k W t) - t * dim (selection k W t) :=
  (selectionProblem k W).objective_le_greatestMaximizer t ⟨X, hx⟩

theorem le_selection (W : InvariantSubspace ι G) (t : ℝ)
    {X : InvariantSubspace ι G} (hx : PPClosureOver k X)
    (h : dim (W ⊓ selection k W t) - t * dim (selection k W t) ≤ dim (W ⊓ X) - t * dim X) :
    X ≤ selection k W t :=
  (selectionProblem k W).le_greatestMaximizer t ⟨X, hx⟩ fun Y =>
    (objective_le W t Y.2).trans h

theorem matrix_selection (M : Matrix κ ι (MonoidAlgebra k G))
    {W : InvariantSubspace ι G} {V : InvariantSubspace κ G}
    (hw : ∀ x ∈ W.1, convolveCLM (M.map (toComplexHom k G)) x ∈ V.1) (t : ℝ) :
    ∀ x ∈ (selection k W t).1,
      convolveCLM (M.map (toComplexHom k G)) x ∈ (selection k V t).1 := by
  let A := M.map (toComplexHom k G)
  let T := convolveCLM A
  have hT := convolveCLM_commutes A
  let X := selection k W t
  let Y := selection k V t
  have hx : PPClosureOver k X := selection_mem _ _ _
  have hy : PPClosureOver k Y := selection_mem _ _ _
  have hx' : PPClosureOver k (X ⊓ comapInv T hT Y) :=
    DimClosure.binary isDimension hx (hy.comap M) (· ⊓ ·) (fun _ _ => IsPPOver.inf)
      inf_comm isDimension.dimDist_inf_le
  have hy' : PPClosureOver k (Y ⊔ mapInv T hT X) :=
    DimClosure.binary isDimension hy (hx.map M) (· ⊔ ·) (fun _ _ => IsPPOver.sup)
      sup_comm isDimension.dimDist_sup_le
  refine (mapInv_le_iff T hT).mp (le_sup_right.trans (le_selection V t hy' ?_))
  have ha := congrArg (t * ·) (dim_inf_comapInv_add_dim_sup_mapInv T hT X Y)
  rw [mul_add, mul_add] at ha
  have hb := objective_le W t hx'
  have he := PPSubspace.overlap_le T hT hw X Y
  change _ ≤ dim (W ⊓ X) - t * dim X at hb
  change dim (V ⊓ Y) - t * dim Y ≤ _
  linarith

variable {i : F →* G} {j : G →* H} (hi : Function.Injective i) (hj : Function.Injective j)

theorem selection_of_induced (W : InvariantSubspace ι F) (t : ℝ)
    (Z : InvariantSubspace ι F) (hz : PPClosureOver k Z)
    (he : induced hi Z = selection k (induced hi W) t) :
    selection k W t = Z := by
  have ha := objective_le (induced hi W) t ((selection_mem k W t).induce hi)
  rw [← he, ← induced_inf, ← induced_inf, dim_induced, dim_induced, dim_induced,
    dim_induced] at ha
  have hb := objective_le W t hz
  have hc : induced hi (selection k W t) ≤ induced hi Z := by
    rw [he]
    apply le_selection _ _ ((selection_mem k W t).induce hi)
    rw [← he, ← induced_inf, ← induced_inf, dim_induced, dim_induced, dim_induced,
      dim_induced]
    exact hb
  exact le_antisymm (le_of_induced_le hi hc) (le_selection W t hz ha)

theorem selection_fixed (k : Subfield ℂ) (W : InvariantSubspace ι F) (t : ℝ)
    {ψ : G →* G} (hψ : Function.Injective ψ) (he : ψ.comp i = i) :
    induced hψ (selection k (induced hi W) t) = selection k (induced hi W) t := by
  let V := induced hi W
  let X := selection k V t
  have hv : induced hψ V = V :=
    (induced_induced hi hψ W).trans (induced_congr _ _ he W)
  apply eq_of_le_of_dim_le _ _ _ (dim_induced hψ X).ge
  apply le_selection V t ((selection_mem k V t).induce hψ)
  have he' : V ⊓ induced hψ X = induced hψ (V ⊓ X) := by
    rw [induced_inf, hv]
  change dim (V ⊓ X) - t * dim X ≤ dim (V ⊓ induced hψ X) - t * dim (induced hψ X)
  rw [he', dim_induced, dim_induced]

include hj in
theorem selection_induced_of_double
    (hs : ∀ g ∉ (j.comp i).range, ∃ ψ : H →* H, Function.Injective ψ ∧
      ψ.comp (j.comp i) = j.comp i ∧ g ∉ ψ.range)
    {J : Subgroup (GroupDouble (j.comp i))} (ha : J ≤ (doubleMap (j.comp i) false).range)
    (hm : RelativelyMaximal k (GroupDouble (j.comp i)) J)
    (W : InvariantSubspace ι F) (t : ℝ) :
    selection k (induced hi W) t = induced hi (selection k W t) := by
  have hf : Function.Injective (j.comp i) := hj.comp hi
  let X := selection k (induced hf W) t
  let Z := restrictedSpace hf X
  have hz : induced hf Z = X := by
    refine induced_restrictedSpace hf X ?_
    intro a b g hg
    obtain ⟨ψ, hψ, he, hn⟩ := hs g hg
    have hu : induced hψ X = X := selection_fixed hf k W t hψ he
    rw [← hu, starProjection_induced_single, homExtend_apply_of_not_mem hψ _ _ hn]
  have hp := (hm.ppClosureOver_induced_iff hf ha Z).mp (by rw [hz]; exact selection_mem _ _ _)
  have he := selection_of_induced hf W t Z hp hz
  rw [he]
  refine selection_of_induced hj _ _ _ (hp.induce hi) ?_
  rw [induced_induced, induced_induced]
  exact hz

theorem selection_induced_of_wreath {K : Subgroup G} [K.Normal] (hk : K ≤ i.range)
    (hm : RelativelyMaximal k (GroupDouble ((sectionHom K).comp i))
      ((quotient K).ker.map (doubleMap ((sectionHom K).comp i) false)))
    (W : InvariantSubspace ι F) (t : ℝ) :
    selection k (induced hi W) t = induced hi (selection k W t) := by
  have hu : Function.Injective (sectionHom K) := SemidirectProduct.inr_injective
  refine selection_induced_of_double hi hu ?_ ?_ hm W t
  · intro x hx
    obtain ⟨φ, hφ, hf, _, hn⟩ := separates_inclusion K i hk x hx
    exact ⟨φ, hφ, hf, hn⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩

end B0194.PPSubspaceOver
