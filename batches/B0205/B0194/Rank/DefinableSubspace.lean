module

public import B0194.Rank.ProjectedImage

@[expose] public noncomputable section

namespace B0194

open Matrix InvariantSubspace
open scoped Classical

universe u

variable {ι κ μ ν : Type u} {G : Type*} [Group G]
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def IsPP (X : InvariantSubspace κ G) : Prop :=
  ∃ (ι μ : Type u) (_ : Fintype ι) (_ : Fintype μ)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G)),
    X = projectedKernel A B

theorem isPP_projectedKernel (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) : IsPP (projectedKernel A B) :=
  ⟨ι, μ, inferInstance, inferInstance, A, B, rfl⟩

namespace IsPP

variable {X Y : InvariantSubspace κ G}

theorem top : IsPP (⊤ : InvariantSubspace κ G) := by
  let A : Matrix κ κ (MonoidAlgebra ℂ G) := 0
  suffices (⊤ : InvariantSubspace κ G) = projectedKernel A A by
    rw [this]
    exact isPP_projectedKernel _ _
  apply le_antisymm _ le_top
  intro x _
  rw [mem_projectedKernel_iff]
  exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩

theorem bot : IsPP (⊥ : InvariantSubspace κ G) := by
  let A : Matrix κ κ (MonoidAlgebra ℂ G) := 1
  suffices (⊥ : InvariantSubspace κ G) = projectedKernel A (0 : Matrix κ κ _) by
    rw [this]
    exact isPP_projectedKernel _ _
  apply le_antisymm bot_le
  rw [projectedKernel_le_iff]
  intro x y he
  rw [convolveCLM_zero] at he
  rw [val_bot, Submodule.mem_bot]
  exact (convolveCLM_one x).symm.trans he

theorem inf (hx : IsPP X) (hy : IsPP Y) : IsPP (X ⊓ Y) := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  obtain ⟨_, _, _, _, C, D, rfl⟩ := hy
  rw [projectedKernel_inf]
  exact isPP_projectedKernel _ _

theorem map (hx : IsPP X) (M : Matrix ι κ (MonoidAlgebra ℂ G)) :
    IsPP (mapInv (convolveCLM M) (convolveCLM_commutes M) X) := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  rw [mapInv_projectedKernel]
  exact isPP_projectedKernel _ _

theorem comap (hx : IsPP X) (M : Matrix κ ι (MonoidAlgebra ℂ G)) :
    IsPP (comapInv (convolveCLM M) (convolveCLM_commutes M) X) := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  rw [comapInv_projectedKernel]
  exact isPP_projectedKernel _ _

theorem sup (hx : IsPP X) (hy : IsPP Y) : IsPP (X ⊔ Y) := by
  let I : Matrix κ κ (MonoidAlgebra ℂ G) := 1
  let L := fromCols I (0 : Matrix κ κ _)
  let R := fromCols (0 : Matrix κ κ _) I
  let M := fromCols I I
  let Z := comapInv (convolveCLM L) (convolveCLM_commutes L) X ⊓
    comapInv (convolveCLM R) (convolveCLM_commutes R) Y
  have hz (z) : z ∈ Z.1 ↔ firstProjection κ κ G z ∈ X.1 ∧ secondProjection κ κ G z ∈ Y.1 := by
    unfold Z
    rw [val_inf, Submodule.mem_inf]
    change convolveCLM L z ∈ X.1 ∧ convolveCLM R z ∈ Y.1 ↔ _
    unfold L R I
    rw [convolveCLM_fromCols, convolveCLM_fromCols, convolveCLM_zero, convolveCLM_zero,
      convolveCLM_one, convolveCLM_one, add_zero, zero_add]
  have hm (z) : convolveCLM M z = firstProjection κ κ G z + secondProjection κ κ G z := by
    unfold M I
    rw [convolveCLM_fromCols, convolveCLM_one, convolveCLM_one]
  suffices X ⊔ Y = mapInv (convolveCLM M) (convolveCLM_commutes M) Z by
    rw [this]
    exact ((hx.comap L).inf (hy.comap R)).map M
  apply le_antisymm
  · rw [le_iff, val_sup]
    refine Submodule.topologicalClosure_minimal _ ?_ (mapInv _ _ Z).2.1
    intro w hw
    obtain ⟨x, h, y, h', rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨z, hl, hr⟩ := exists_pair x y
    have he := hm z
    rw [hl, hr] at he
    rw [← he]
    apply map_mem_mapInv
    rw [hz, hl, hr]
    exact ⟨h, h'⟩
  · rw [mapInv_le_iff]
    intro z h
    rw [hm, val_sup]
    exact Submodule.le_topologicalClosure _
      (Submodule.add_mem_sup ((hz z).mp h).1 ((hz z).mp h).2)

theorem dimension (hx : IsPP X) {d : ℕ} (hd : RankDenominator G d) :
    ∃ z : ℤ, (d : ℝ) * dim X = z := by
  obtain ⟨_, _, _, _, A, B, rfl⟩ := hx
  exact hd.projected A B

end IsPP

end B0194
