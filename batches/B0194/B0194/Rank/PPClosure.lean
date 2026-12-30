module

public import B0194.Rank.DefinableSubspace
public import B0194.Lattice.DimensionClosure

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace

universe u

section Operators

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]
  (T : L2 (ι × G) →L[ℂ] L2 (κ × G)) (hT : CommutesWithRightTranslations T)

theorem dimDist_mapInv_le (X Y : InvariantSubspace ι G) :
    dimDist dim (mapInv T hT X) (mapInv T hT Y) ≤ dimDist dim X Y := by
  refine isDimension.dimDist_map_le isDimension (mapInv T hT) ?_ ?_ X Y
  · intro a b hab
    rw [mapInv_le_iff]
    exact fun _ hx => map_mem_mapInv T hT (hab hx)
  intro a b hab
  have ha := dim_inf_comapInv_add_dim_sup_mapInv T hT a ⊥
  have hb := dim_inf_comapInv_add_dim_sup_mapInv T hT b ⊥
  rw [bot_sup_eq] at ha hb
  have hn := isDimension.mono (inf_le_inf hab (le_refl (comapInv T hT ⊥)))
  linarith

theorem dimDist_comapInv_le (X Y : InvariantSubspace κ G) :
    dimDist dim (comapInv T hT X) (comapInv T hT Y) ≤ dimDist dim X Y := by
  refine isDimension.dimDist_map_le isDimension (comapInv T hT) ?_ ?_ X Y
  · intro a b hab x hx
    exact hab (show T x ∈ a.1 from hx)
  intro a b hab
  have ha := dim_inf_comapInv_add_dim_sup_mapInv T hT ⊤ a
  have hb := dim_inf_comapInv_add_dim_sup_mapInv T hT ⊤ b
  rw [top_inf_eq] at ha hb
  have hn := isDimension.mono (sup_le_sup hab (le_refl (mapInv T hT ⊤)))
  linarith

end Operators

variable {ι κ : Type u} {G : Type*} [Group G] [Fintype ι] [Fintype κ]

def PPClosure (X : InvariantSubspace ι G) : Prop :=
  DimClosure dim IsPP X

variable {X Y : InvariantSubspace ι G}

theorem IsPP.closure (h : IsPP X) : PPClosure X := dimClosure_of_mem h

namespace PPClosure

theorem of_sSup (s : Set (InvariantSubspace ι G)) (hs : ∀ a ∈ s, PPClosure a) :
    PPClosure (sSup s) :=
  DimClosure.of_sSup isDimension IsPP.bot (fun _ _ => IsPP.sup) s hs

theorem of_sInf (s : Set (InvariantSubspace ι G)) (hs : ∀ a ∈ s, PPClosure a) :
    PPClosure (sInf s) :=
  DimClosure.of_sInf isDimension IsPP.top (fun _ _ => IsPP.inf) s hs

theorem map (hx : PPClosure X) (M : Matrix κ ι (MonoidAlgebra ℂ G)) :
    PPClosure (mapInv (convolveCLM M) (convolveCLM_commutes M) X) :=
  DimClosure.map hx _ (fun _ h => h.map M) (dimDist_mapInv_le _ _)

theorem comap (hx : PPClosure X) (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    PPClosure (comapInv (convolveCLM M) (convolveCLM_commutes M) X) :=
  DimClosure.map hx _ (fun _ h => h.comap M) (dimDist_comapInv_le _ _)

theorem isPP (hx : PPClosure X) {d : ℕ} (hd : RankDenominator G d) (hp : 0 < d) :
    IsPP X := by
  have hpos : 0 < 1 / (d : ℝ) := by positivity
  obtain ⟨Y, hy, he⟩ := hx _ (half_pos hpos)
  suffices X = Y by rw [this]; exact hy
  apply isDimension.eq_of_dimDist_nonpos
  by_contra! h
  obtain ⟨Z, hz, he'⟩ := hx _ (lt_min (half_pos hpos) h)
  rw [lt_min_iff] at he'
  have hne : Y ≠ Z := by
    rintro rfl
    exact lt_irrefl _ he'.2
  have hl : 1 / (d : ℝ) ≤ dimDist dim Y Z := by
    obtain ⟨_, _, _, _, A, B, rfl⟩ := hy
    obtain ⟨_, _, _, _, C, D, rfl⟩ := hz
    exact hd.projectedKernel_separation hp A B C D hne
  have hu := isDimension.dimDist_triangle Y X Z
  rw [dimDist_comm dim Y X] at hu
  linarith

theorem dimension (hx : PPClosure X) {d : ℕ} (hd : RankDenominator G d) (hp : 0 < d) :
    ∃ z : ℤ, (d : ℝ) * dim X = z :=
  (hx.isPP hd hp).dimension hd

end PPClosure

end B0194
