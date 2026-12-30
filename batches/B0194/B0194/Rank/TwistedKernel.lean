module

public import B0194.Rank.Schur
public import B0194.Rank.InducedKernel

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra

universe u

variable {G H : Type*} [Group G] [Group H] {d : ℕ}
  {π : G →* GeneralLinearGroup (Fin d) ℂ}
  {ι κ μ α β ν : Type u} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]
  [Fintype ν]

theorem Twists.dim_projectedKernel (h : Twists π)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G)) :
    dim (projectedKernel (twistOf π A) (twistOf π B)) = d * dim (projectedKernel A B) := by
  have he : twistOf π (fromCols A B) =
      (fromCols (twistOf π A) (twistOf π B)).submatrix (Equiv.refl _)
        (Equiv.sumProdDistrib κ μ (Fin d)) := by
    refine Matrix.ext fun i j => ?_
    rcases j with ⟨j | j, b⟩ <;> rfl
  have hr := vnRank_twistOf π h (fromCols A B)
  rw [he, vnRank_submatrix_equiv] at hr
  simp only [B0194.dim_projectedKernel, SylvesterRank.ppLength,
    rankOf_vnRankSylvester, hr, vnRank_twistOf π h B, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul]
  ring

theorem Twists.dim_inf_projectedKernel (h : Twists π)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))
    (C : Matrix α κ (MonoidAlgebra ℂ G)) (D : Matrix α β (MonoidAlgebra ℂ G)) :
    dim (projectedKernel (twistOf π A) (twistOf π B) ⊓
      projectedKernel (twistOf π C) (twistOf π D)) =
      d * dim (projectedKernel A B ⊓ projectedKernel C D) := by
  let e := (Equiv.sumProdDistrib κ (μ ⊕ β) (Fin d)).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib μ β (Fin d)))
  have he : twistOf π (fromCols (fromRows A C) (fromBlocks B 0 0 D)) =
      (fromCols (fromRows (twistOf π A) (twistOf π C))
        (fromBlocks (twistOf π B) 0 0 (twistOf π D))).submatrix
          (Equiv.sumProdDistrib ι α (Fin d)) e := by
    apply Matrix.ext
    rintro ⟨i | i, a⟩ ⟨j | (j | j), b⟩ <;> rfl
  have hr := vnRank_twistOf π h (fromCols (fromRows A C) (fromBlocks B 0 0 D))
  rw [he, vnRank_submatrix_equiv, vnRank_stacked, vnRank_stacked, vnRank_twistOf π h B,
    vnRank_twistOf π h D, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hr
  linarith

def IsTwistedKernel (π : G →* GeneralLinearGroup (Fin d) ℂ)
    (X : InvariantSubspace κ G) (Y : InvariantSubspace (κ × Fin d) G) : Prop :=
  ∃ (ι μ : Type u) (_ : Fintype ι) (_ : Fintype μ)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G)),
    X = projectedKernel A B ∧ Y = projectedKernel (twistOf π A) (twistOf π B)

theorem IsPP.exists_twistedKernel {X : InvariantSubspace κ G} (hx : IsPP X)
    (π : G →* GeneralLinearGroup (Fin d) ℂ) : ∃ Y, IsTwistedKernel π X Y := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  exact ⟨_, _, _, _, _, A, B, rfl, rfl⟩

namespace IsTwistedKernel

variable {X X' : InvariantSubspace κ G} {Y Y' : InvariantSubspace (κ × Fin d) G}

theorem dimension (hx : IsTwistedKernel π X Y) (h : Twists π) : dim Y = d * dim X := by
  obtain ⟨_, _, _, _, A, B, rfl, rfl⟩ := hx
  exact h.dim_projectedKernel A B

theorem distance (hx : IsTwistedKernel π X Y) (hx' : IsTwistedKernel π X' Y')
    (h : Twists π) : dimDist dim Y Y' = d * dimDist dim X X' := by
  rw [dimDist, dimDist, hx.dimension h, hx'.dimension h]
  obtain ⟨_, _, _, _, A, B, rfl, rfl⟩ := hx
  obtain ⟨_, _, _, _, C, D, rfl, rfl⟩ := hx'
  rw [h.dim_inf_projectedKernel]
  ring

theorem comap (hx : IsTwistedKernel π X Y) (M : Matrix κ ν (MonoidAlgebra ℂ G)) :
    IsTwistedKernel π (comapInv (convolveCLM M) (convolveCLM_commutes M) X)
      (comapInv (convolveCLM (twistOf π M)) (convolveCLM_commutes _) Y) := by
  obtain ⟨_, _, _, _, A, B, rfl, rfl⟩ := hx
  refine ⟨_, _, _, _, A * M, B, comapInv_projectedKernel A B M, ?_⟩
  rw [comapInv_projectedKernel, twistOf_mul]

end IsTwistedKernel

omit [Fintype ι] [Fintype κ] in
theorem twistOf_mapDomain (π : G →* GeneralLinearGroup (Fin d) ℂ)
    (i : H →* G) (A : Matrix ι κ (MonoidAlgebra ℂ H)) :
    twistOf π (A.map (mapDomain i)) = (twistOf (π.comp i) A).map (mapDomain i) := by
  refine Matrix.ext fun p q => ?_
  simp only [twistOf, Matrix.map_apply]
  induction A p.1 q.1 using MonoidAlgebra.induction_linear with
  | zero => simp [twistEntry_zero]
  | add x y hx hy => rw [mapDomain_add, twistEntry_add, twistEntry_add, mapDomain_add, hx, hy]
  | single g c => rw [mapDomain_single, twistEntry_single, twistEntry_single, mapDomain_single]; rfl

theorem IsTwistedKernel.induce {i : H →* G} (hi : Function.Injective i)
    {X : InvariantSubspace κ H} {Y : InvariantSubspace (κ × Fin d) H}
    (hx : IsTwistedKernel (π.comp i) X Y) :
    IsTwistedKernel π (induced hi X) (induced hi Y) := by
  obtain ⟨_, _, _, _, A, B, rfl, rfl⟩ := hx
  rw [induced_projectedKernel, induced_projectedKernel]
  refine ⟨_, _, _, _, A.map (mapDomain i), B.map (mapDomain i), rfl, ?_⟩
  rw [twistOf_mapDomain, twistOf_mapDomain]

end B0194
