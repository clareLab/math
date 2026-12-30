module

public import B0194.Rank.DoubleMaximality

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra
open scoped Classical

universe u

variable {G H : Type*} [Group G] [Group H] {k : Subfield ℂ}
  {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ]

def IsPPOver (k : Subfield ℂ) (X : InvariantSubspace κ G) : Prop :=
  ∃ (ι μ : Type u) (_ : Fintype ι) (_ : Fintype μ)
    (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix ι μ (MonoidAlgebra k G)),
    X = projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))

def PPClosureOver (k : Subfield ℂ) (X : InvariantSubspace κ G) : Prop :=
  DimClosure dim (IsPPOver k) X

theorem isPPOver_projectedKernel (A : Matrix ι κ (MonoidAlgebra k G))
    (B : Matrix ι μ (MonoidAlgebra k G)) :
    IsPPOver k (projectedKernel (A.map (toComplexHom k G)) (B.map (toComplexHom k G))) :=
  ⟨ι, μ, inferInstance, inferInstance, A, B, rfl⟩

theorem toComplexHom_mapDomain {α β : Type*} (i : H →* G)
    (A : Matrix α β (MonoidAlgebra k H)) :
    (A.map (mapDomainRingHom k i)).map (toComplexHom k G) =
      (A.map (toComplexHom k H)).map (mapDomain i) := by
  refine Matrix.ext fun a b => ?_
  change toComplex k (mapDomain i (A a b)) = mapDomain i (toComplex k (A a b))
  induction A a b using MonoidAlgebra.induction_linear with
  | zero => simp [toComplex]
  | add x y hx hy =>
    simp only [toComplex, mapDomain_add, MonoidAlgebra.map_add] at hx hy ⊢
    rw [hx, hy]
  | single g t => simp [toComplex, MonoidAlgebra.map_single]

theorem tau_map_hom {i : H →* G} (hi : Function.Injective i) {m n : ℕ}
    (A : Mat (MonoidAlgebra k H) m n) :
    tau k (A.map (mapDomainRingHom k i)) = tau k A := by
  rw [tau_eq, tau_eq, toComplexHom_mapDomain, vnRank_map_hom hi]

namespace IsPPOver

variable {X Y : InvariantSubspace κ G}

theorem isPP (hx : IsPPOver k X) : IsPP X := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  exact isPP_projectedKernel _ _

theorem closure (hx : IsPPOver k X) : PPClosureOver k X := dimClosure_of_mem hx

theorem top : IsPPOver k (⊤ : InvariantSubspace κ G) := by
  let A : Matrix κ κ (MonoidAlgebra k G) := 0
  refine ⟨κ, κ, inferInstance, inferInstance, A, A, le_antisymm ?_ le_top⟩
  intro x _
  rw [mem_projectedKernel_iff]
  exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩

theorem bot : IsPPOver k (⊥ : InvariantSubspace κ G) := by
  refine ⟨κ, κ, inferInstance, inferInstance, 1, 0, le_antisymm bot_le ?_⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
    projectedKernel_le_iff]
  intro x y he
  rw [convolveCLM_zero] at he
  rw [val_bot, Submodule.mem_bot]
  exact (convolveCLM_one x).symm.trans he

theorem inf (hx : IsPPOver k X) (hy : IsPPOver k Y) : IsPPOver k (X ⊓ Y) := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hx
  obtain ⟨c, d, _, _, C, D, rfl⟩ := hy
  refine ⟨a ⊕ c, b ⊕ d, inferInstance, inferInstance, fromRows A C, fromBlocks B 0 0 D, ?_⟩
  rw [projectedKernel_inf, fromRows_map, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    Matrix.map_zero _ (map_zero _)]

theorem map (hx : IsPPOver k X) (M : Matrix ι κ (MonoidAlgebra k G)) :
    IsPPOver k (mapInv (convolveCLM (M.map (toComplexHom k G))) (convolveCLM_commutes _) X) := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hx
  refine ⟨ι ⊕ a, κ ⊕ b, inferInstance, inferInstance, fromRows 1 0, fromBlocks M 0 A B, ?_⟩
  rw [mapInv_projectedKernel, fromRows_map, fromBlocks_map, Matrix.map_one _ (map_zero _)
    (map_one _), Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)]

theorem comap (hx : IsPPOver k X) (M : Matrix κ ι (MonoidAlgebra k G)) :
    IsPPOver k (comapInv (convolveCLM (M.map (toComplexHom k G))) (convolveCLM_commutes _) X) := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hx
  refine ⟨a, b, inferInstance, inferInstance, A * M, B, ?_⟩
  rw [comapInv_projectedKernel, Matrix.map_mul]

theorem sup (hx : IsPPOver k X) (hy : IsPPOver k Y) : IsPPOver k (X ⊔ Y) := by
  let I : Matrix κ κ (MonoidAlgebra k G) := 1
  let O : Matrix κ κ (MonoidAlgebra k G) := 0
  have hz := ((hx.comap (fromCols I O)).inf (hy.comap (fromCols O I))).map (fromCols I I)
  simp only [I, O, fromCols_map, Matrix.map_one _ (map_zero (toComplexHom k G))
    (map_one (toComplexHom k G)), Matrix.map_zero _ (map_zero (toComplexHom k G))] at hz
  let J : Matrix κ κ (MonoidAlgebra ℂ G) := 1
  let L := fromCols J (0 : Matrix κ κ _)
  let R := fromCols (0 : Matrix κ κ _) J
  let M := fromCols J J
  let Z := comapInv (convolveCLM L) (convolveCLM_commutes L) X ⊓
    comapInv (convolveCLM R) (convolveCLM_commutes R) Y
  have he (z) : z ∈ Z.1 ↔ firstProjection κ κ G z ∈ X.1 ∧ secondProjection κ κ G z ∈ Y.1 := by
    unfold Z
    rw [val_inf, Submodule.mem_inf]
    change convolveCLM L z ∈ X.1 ∧ convolveCLM R z ∈ Y.1 ↔ _
    unfold L R J
    rw [convolveCLM_fromCols, convolveCLM_fromCols, convolveCLM_zero, convolveCLM_zero,
      convolveCLM_one, convolveCLM_one, add_zero, zero_add]
  have hm (z) : convolveCLM M z = firstProjection κ κ G z + secondProjection κ κ G z := by
    unfold M J
    rw [convolveCLM_fromCols, convolveCLM_one, convolveCLM_one]
  suffices X ⊔ Y = mapInv (convolveCLM M) (convolveCLM_commutes M) Z by rw [this]; exact hz
  apply le_antisymm
  · rw [le_iff, val_sup]
    refine Submodule.topologicalClosure_minimal _ ?_ (mapInv _ _ Z).2.1
    intro w hw
    obtain ⟨x, h, y, h', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨z, hl, hr⟩ := exists_pair x y
    have hh := hm z
    rw [hl, hr] at hh
    rw [← hh]
    apply map_mem_mapInv
    rw [he, hl, hr]
    exact ⟨h, h'⟩
  · rw [mapInv_le_iff]
    intro z h
    rw [hm, val_sup]
    exact Submodule.le_topologicalClosure _
      (Submodule.add_mem_sup ((he z).mp h).1 ((he z).mp h).2)

theorem induce {i : G →* H} (hi : Function.Injective i) (hx : IsPPOver k X) :
    IsPPOver k (induced hi X) := by
  obtain ⟨a, b, _, _, A, B, rfl⟩ := hx
  refine ⟨a, b, inferInstance, inferInstance, A.map (mapDomainRingHom k i),
    B.map (mapDomainRingHom k i), ?_⟩
  rw [induced_projectedKernel, toComplexHom_mapDomain, toComplexHom_mapDomain]

end IsPPOver

namespace PPClosureOver

variable {X : InvariantSubspace κ G}

theorem induce {i : G →* H} (hi : Function.Injective i) (hx : PPClosureOver k X) :
    PPClosureOver k (induced hi X) :=
  DimClosure.map hx _ (fun _ h => h.induce hi) fun _ _ => (dimDist_induced hi _ _).le

theorem map (hx : PPClosureOver k X) (M : Matrix ι κ (MonoidAlgebra k G)) :
    PPClosureOver k (mapInv (convolveCLM (M.map (toComplexHom k G))) (convolveCLM_commutes _) X) :=
  DimClosure.map hx _ (fun _ h => h.map M) (dimDist_mapInv_le _ _)

theorem comap (hx : PPClosureOver k X) (M : Matrix κ ι (MonoidAlgebra k G)) :
    PPClosureOver k (comapInv (convolveCLM (M.map (toComplexHom k G)))
      (convolveCLM_commutes _) X) :=
  DimClosure.map hx _ (fun _ h => h.comap M) (dimDist_comapInv_le _ _)

theorem of_sSup (s : Set (InvariantSubspace κ G)) (hs : ∀ a ∈ s, PPClosureOver k a) :
    PPClosureOver k (sSup s) :=
  DimClosure.of_sSup isDimension IsPPOver.bot (fun _ _ => IsPPOver.sup) s hs

theorem of_sInf (s : Set (InvariantSubspace κ G)) (hs : ∀ a ∈ s, PPClosureOver k a) :
    PPClosureOver k (sInf s) :=
  DimClosure.of_sInf isDimension IsPPOver.top (fun _ _ => IsPPOver.inf) s hs

theorem isPPOver (hx : PPClosureOver k X) {d : ℕ} (hd : RankDenominator G d) (hp : 0 < d) :
    IsPPOver k X := by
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
    exact hd.projectedKernel_separation hp _ _ _ _ hne
  have hu := isDimension.dimDist_triangle Y X Z
  rw [dimDist_comm dim Y X] at hu
  linarith

end PPClosureOver

end B0194
