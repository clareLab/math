module

public import B0194.Lattice.DimensionLimit
public import B0194.Rank.TwistedKernel

@[expose] public noncomputable section

namespace B0194

open Filter Topology InvariantSubspace

universe u

variable {ι κ : Type u} [Fintype ι] [Fintype κ] {G H : Type*} [Group G] [Group H]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ}

def IsTwistedSubspace (π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ)
    (X : InvariantSubspace ι G) (Y : InvariantSubspace (ι × Fin d) G) : Prop :=
  ∃ a b, (∀ n : ℕ, IsTwistedKernel π (a n) (b n)) ∧ DimLimit dim a X ∧ DimLimit dim b Y

variable {X X' : InvariantSubspace ι G} {Y Y' : InvariantSubspace (ι × Fin d) G}

theorem IsTwistedKernel.subspace (hx : IsTwistedKernel π X Y) : IsTwistedSubspace π X Y :=
  ⟨fun _ => X, fun _ => Y, fun _ => hx, DimLimit.const _ _, DimLimit.const _ _⟩

theorem PPClosure.exists_twistedSubspace (hx : PPClosure X) (h : Twists π) :
    ∃ Y, IsTwistedSubspace π X Y := by
  choose a ha he using fun n : ℕ => hx ((1 / 2 : ℝ) ^ n) (by positivity)
  choose b hb using fun n => (ha n).exists_twistedKernel π
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hl : DimLimit dim a X :=
    DimLimit.of_le isDimension ht fun n => by rw [dimDist_comm]; exact (he n).le
  have hu (n : ℕ) : dimDist dim (b n) (b (n + 1)) ≤ 2 * d * (1 / 2 : ℝ) ^ n := by
    rw [(hb n).distance (hb (n + 1)) h, mul_assoc 2, mul_left_comm 2]
    refine mul_le_mul_of_nonneg_left ((isDimension.dimDist_triangle _ X _).trans ?_)
      (Nat.cast_nonneg d)
    rw [dimDist_comm dim (a n)]
    have hi := he (n + 1)
    rw [pow_succ] at hi
    linarith [he n, isDimension.dimDist_nonneg X (a n)]
  obtain ⟨Y, hy⟩ := isDimension.exists_dimLimit b _ (by positivity) hu
  exact ⟨Y, a, b, hb, hl, hy⟩

namespace IsTwistedSubspace

theorem dimension (hx : IsTwistedSubspace π X Y) (h : Twists π) : dim Y = d * dim X := by
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  refine tendsto_nhds_unique (hb.dim isDimension) ?_
  simp_rw [fun n => (hab n).dimension h]
  exact (ha.dim isDimension).const_mul _

theorem distance (hx : IsTwistedSubspace π X Y) (hx' : IsTwistedSubspace π X' Y')
    (h : Twists π) : dimDist dim Y Y' = d * dimDist dim X X' := by
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  obtain ⟨c, e, hce, hc, he⟩ := hx'
  refine tendsto_nhds_unique (hb.dist isDimension he) ?_
  simp_rw [fun n => (hab n).distance (hce n) h]
  exact (ha.dist isDimension hc).const_mul _

theorem unique (hx : IsTwistedSubspace π X Y) (hx' : IsTwistedSubspace π X Y')
    (h : Twists π) : Y = Y' := by
  apply isDimension.eq_of_dimDist_nonpos
  rw [hx.distance hx' h, dimDist_self, mul_zero]

theorem mono (hx : IsTwistedSubspace π X Y) (hx' : IsTwistedSubspace π X' Y')
    (h : Twists π) (hl : X ≤ X') : Y ≤ Y' := by
  have he := hx.distance hx' h
  rw [dimDist_of_le _ hl, dimDist, hx.dimension h, hx'.dimension h] at he
  apply inf_eq_left.mp
  apply eq_of_le_of_dim_le _ _ inf_le_left
  rw [hx.dimension h]
  linarith

theorem comap (hx : IsTwistedSubspace π X Y) (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    IsTwistedSubspace π (comapInv (convolveCLM M) (convolveCLM_commutes M) X)
      (comapInv (convolveCLM (twistOf π M)) (convolveCLM_commutes _) Y) := by
  obtain ⟨a, b, hab, ha, hb⟩ := hx
  exact ⟨_, _, fun n => (hab n).comap M,
    ha.map isDimension _ (dimDist_comapInv_le _ _),
    hb.map isDimension _ (dimDist_comapInv_le _ _)⟩

theorem induce {i : H →* G} (hi : Function.Injective i)
    {U : InvariantSubspace ι H} {V : InvariantSubspace (ι × Fin d) H}
    (hu : IsTwistedSubspace (π.comp i) U V) :
    IsTwistedSubspace π (induced hi U) (induced hi V) := by
  obtain ⟨a, b, hab, ha, hb⟩ := hu
  exact ⟨_, _, fun n => (hab n).induce hi,
    ha.map isDimension _ (fun x y => (dimDist_induced hi x y).le),
    hb.map isDimension _ (fun x y => (dimDist_induced hi x y).le)⟩

end IsTwistedSubspace

end B0194
