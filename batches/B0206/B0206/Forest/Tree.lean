module

public import B0206.Forest.Facts

@[expose] public section

namespace B0206.Forest

open B0206.Base

section General

variable (T : NormedForest)

theorem transfer_self (v : T.Node) : T.transfer v v = ContinuousLinearMap.id ℝ _ := by
  rw [NormedForest.transfer]
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem transfer_of_parent_eq_none {v u : T.Node} (h : u ≠ v) (hp : T.parent v = none) :
    T.transfer v u = 0 := by
  rw [NormedForest.transfer]
  split_ifs with h'
  · exact absurd h' h
  split
  · rfl
  · rename_i w hw
    rw [hp] at hw
    exact absurd hw (by simp)

theorem transfer_of_parent_eq_some {v u w : T.Node} (h : u ≠ v) (hp : T.parent v = some w) :
    T.transfer v u = (T.edge v w hp).comp (T.transfer w u) := by
  rw [NormedForest.transfer]
  split_ifs with h'
  · exact absurd h' h
  split
  · rename_i hw
    rw [hp] at hw
    exact absurd hw (by simp)
  · rename_i w' hw
    have e : w' = w := by
      rw [hp] at hw
      exact (Option.some.inj hw).symm
    subst e
    rfl

theorem norm_le_normB (f : T.Family) (v : T.Node) : ‖f v‖ ≤ T.normB f :=
  le_ciSup (f := fun v => ‖f v‖) (Set.finite_range _).bddAbove v

theorem increment_of_parent_eq_none (f : T.Family) {v : T.Node} (hp : T.parent v = none) :
    T.increment f v = f v := by
  rw [NormedForest.increment]
  split
  · rfl
  · rename_i w hw
    rw [hp] at hw
    exact absurd hw (by simp)

theorem increment_of_parent_eq_some (f : T.Family) {v w : T.Node} (hp : T.parent v = some w) :
    T.increment f v = f v - T.edge v w hp (f w) := by
  rw [NormedForest.increment]
  split
  · rename_i hw
    rw [hp] at hw
    exact absurd hw (by simp)
  · rename_i w' hw
    have e : w' = w := by
      rw [hp] at hw
      exact (Option.some.inj hw).symm
    subst e
    rfl

end General

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]

noncomputable def displacement (σ : Stratification 𝔤) (j : ℤ) (a b : CoordinateSpace 𝔤) :
    CoordinateSpace 𝔤 :=
  σ.coordinateDilation ((100 : ℝ) ^ j) (σ.coordinateMul (-a) b)

theorem coordinateDist_zero_displacement (σ : Stratification 𝔤) (h2 : 2 ≤ σ.step) (j : ℤ)
    (a b : CoordinateSpace 𝔤) :
    σ.coordinateDist 0 (displacement σ j a b) = (100 : ℝ) ^ j * σ.coordinateDist a b :=
  coordinateDist_zero_dilation_neg_mul σ h2 (zpow_pos (by norm_num) _) a b

theorem displacement_self (σ : Stratification 𝔤) (h2 : 2 ≤ σ.step) (j : ℤ)
    (a : CoordinateSpace 𝔤) : displacement σ j a a = 0 := by
  have h := σ.coordinateMul_neg_self h2 (-a)
  rw [neg_neg] at h
  rw [displacement, h, map_zero]

theorem coordinateMul_displacement (σ : Stratification 𝔤) (h2 : 2 ≤ σ.step) (j k : ℤ)
    (a b c : CoordinateSpace 𝔤) :
    σ.coordinateMul (displacement σ j a b)
        (σ.coordinateDilation ((100 : ℝ) ^ (j - k)) (displacement σ k b c)) =
      displacement σ j a c := by
  rw [displacement, displacement, coordinateDilation_dilation, ← zpow_add₀ (by norm_num),
    sub_add_cancel, σ.coordinateMul_coordinateDilation, coordinateMul_neg_mul_neg_mul σ h2,
    displacement]

structure NetTree (σ : Stratification 𝔤) where
  bottom : ℤ
  top : ℤ
  net : ℤ → Finset (CoordinateSpace 𝔤)
  parentPoint : ℤ → CoordinateSpace 𝔤 → CoordinateSpace 𝔤
  parentPoint_mem : ∀ j z, bottom < j → z ∈ net j → parentPoint j z ∈ net (j - 1)
  coordinateDist_parentPoint_lt : ∀ j z, bottom < j → z ∈ net j →
    σ.coordinateDist (parentPoint j z) z < scale (j - 1)

namespace NetTree

variable {σ : Stratification 𝔤} (N : NetTree σ)

noncomputable def nodes : Finset ((_ : ℤ) × CoordinateSpace 𝔤) :=
  (Finset.Icc N.bottom N.top).sigma N.net

abbrev Node : Type := {p // p ∈ N.nodes}

def level (v : N.Node) : ℤ := v.1.1

def point (v : N.Node) : CoordinateSpace 𝔤 := v.1.2

theorem bottom_le_level (v : N.Node) : N.bottom ≤ N.level v :=
  (Finset.mem_Icc.1 (Finset.mem_sigma.1 v.2).1).1

theorem level_le_top (v : N.Node) : N.level v ≤ N.top :=
  (Finset.mem_Icc.1 (Finset.mem_sigma.1 v.2).1).2

theorem point_mem (v : N.Node) : N.point v ∈ N.net (N.level v) :=
  (Finset.mem_sigma.1 v.2).2

theorem mem_nodes {j : ℤ} {z : CoordinateSpace 𝔤} (hj : N.bottom ≤ j) (hj' : j ≤ N.top)
    (hz : z ∈ N.net j) : (⟨j, z⟩ : (_ : ℤ) × CoordinateSpace 𝔤) ∈ N.nodes :=
  Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hj, hj'⟩, hz⟩

noncomputable def parentNode (v : N.Node) : Option N.Node :=
  if h : N.bottom < N.level v then
    some ⟨⟨N.level v - 1, N.parentPoint (N.level v) (N.point v)⟩,
      N.mem_nodes (by omega) (by have := N.level_le_top v; omega)
        (N.parentPoint_mem _ _ h (N.point_mem v))⟩
  else none

theorem parentNode_eq_none {v : N.Node} (h : N.level v = N.bottom) : N.parentNode v = none := by
  unfold parentNode
  split_ifs with h'
  · omega
  · rfl

theorem parentNode_eq_some {v : N.Node} (h : N.bottom < N.level v) :
    ∃ u, N.parentNode v = some u := by
  unfold parentNode
  split_ifs
  exact ⟨_, rfl⟩

theorem of_parentNode_eq_some {v u : N.Node} (h : N.parentNode v = some u) :
    N.bottom < N.level v ∧ N.level u = N.level v - 1 ∧
      N.point u = N.parentPoint (N.level v) (N.point v) := by
  unfold parentNode at h
  split_ifs at h with hv
  cases h
  exact ⟨hv, rfl, rfl⟩

theorem coordinateDist_point_parent_lt {v u : N.Node} (h : N.parentNode v = some u) :
    σ.coordinateDist (N.point u) (N.point v) < scale (N.level u) := by
  obtain ⟨hv, hl, hp⟩ := N.of_parentNode_eq_some h
  rw [hp, hl]
  exact N.coordinateDist_parentPoint_lt _ _ hv (N.point_mem v)

@[reducible] noncomputable def shape : ForestShape where
  Node := N.Node
  fintype := inferInstance
  decEq := Classical.decEq _
  parent := N.parentNode
  rank v := (N.level v - N.bottom).toNat
  rank_lt v u h := by
    obtain ⟨hv, hl, -⟩ := N.of_parentNode_eq_some h
    have := N.bottom_le_level u
    omega

@[reducible] noncomputable def normedForest (P : TaylorData σ) : NormedForest where
  toForestShape := N.shape
  X _ := EuclideanSpace ℝ (Fin P.K)
  edge v u _ := P.trans (displacement σ (N.level u) (N.point u) (N.point v)) (1 / 100)

noncomputable def forest (P : TaylorData σ) : HilbertForest where
  toForestShape := N.shape
  dim _ := P.K
  edge v u _ := P.trans (displacement σ (N.level u) (N.point u) (N.point v)) (1 / 100)

theorem forest_toNormed (P : TaylorData σ) : (N.forest P).toNormed = N.normedForest P := rfl

variable (P : TaylorData σ)

theorem forest_parent (v : N.Node) : (N.normedForest P).parent v = N.parentNode v := rfl

theorem forest_edge (v u : N.Node) (h : (N.normedForest P).parent v = some u) :
    (N.normedForest P).edge v u h =
      P.trans (displacement σ (N.level u) (N.point u) (N.point v)) (1 / 100) := rfl

section Transfer

variable {P} (hP : Auxiliary.TaylorEstimates P) (h2 : 2 ≤ σ.step)
include hP h2

theorem transfer_forest (n : ℕ) : ∀ v u : N.Node,
    (N.level v - N.bottom).toNat = n →
    (N.normedForest P).transfer v u = 0 ∨
      (N.level u ≤ N.level v ∧
        (N.normedForest P).transfer v u =
          P.trans (displacement σ (N.level u) (N.point u) (N.point v))
            ((100 : ℝ) ^ (N.level u - N.level v)) ∧
        σ.coordinateDist (N.point u) (N.point v) ≤
          100 / 99 * (scale (N.level u) - scale (N.level v))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v u hn
  by_cases huv : u = v
  · subst huv
    right
    refine ⟨le_rfl, ?_, ?_⟩
    · rw [transfer_self, displacement_self σ h2, sub_self, zpow_zero, trans_zero_one hP]
    · rw [coordinateDist_self, sub_self, mul_zero]
  · rcases hpar : (N.normedForest P).parent v with _ | w
    · left
      exact transfer_of_parent_eq_none _ huv hpar
    · have hw := N.of_parentNode_eq_some hpar
      have hwl := N.bottom_le_level w
      rcases ih (N.level w - N.bottom).toNat (by omega) w u rfl with h0 | ⟨hle, heq, hd⟩
      · left
        rw [transfer_of_parent_eq_some _ huv hpar, h0, ContinuousLinearMap.comp_zero]
      · right
        refine ⟨by omega, ?_, ?_⟩
        · rw [transfer_of_parent_eq_some _ huv hpar, heq]
          have key : P.trans (σ.coordinateMul (displacement σ (N.level u) (N.point u) (N.point w))
              (σ.coordinateDilation ((100 : ℝ) ^ (N.level u - N.level w))
                (displacement σ (N.level w) (N.point w) (N.point v))))
              (1 / 100 * (100 : ℝ) ^ (N.level u - N.level w)) =
              P.trans (displacement σ (N.level u) (N.point u) (N.point v))
                ((100 : ℝ) ^ (N.level u - N.level v)) := by
            rw [coordinateMul_displacement σ h2]
            congr 1
            rw [hw.2.1, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num),
              zpow_sub₀ (by norm_num), zpow_one]
            field_simp
          exact (trans_comp_trans hP _ _ (by norm_num) (zpow_pos (by norm_num) _)).trans key
        · have h1 := N.coordinateDist_point_parent_lt hpar
          have h3 := σ.coordinateDist_triangle h2 (N.point u) (N.point w) (N.point v)
          have h4 : scale (N.level v) = scale (N.level w) / 100 := by
            rw [hw.2.1, ← scale_add_one, sub_add_cancel]
          rw [h4]
          linarith

theorem norm_transfer_forest_le : (N.normedForest P).TransferLE 2 := by
  intro v u
  rcases N.transfer_forest hP h2 _ v u rfl with h0 | ⟨hle, heq, hd⟩
  · rw [h0, norm_zero]
    norm_num
  · rw [heq]
    refine norm_trans_le hP ?_ (zpow_pos (by norm_num) _)
      (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
    rw [coordinateDist_zero_displacement σ h2]
    have hs := scale_pos (N.level v)
    have hm := zpow_mul_scale (N.level u)
    have hp : (0 : ℝ) < (100 : ℝ) ^ N.level u := zpow_pos (by norm_num) _
    calc (100 : ℝ) ^ N.level u * σ.coordinateDist (N.point u) (N.point v)
        ≤ (100 : ℝ) ^ N.level u * (100 / 99 * (scale (N.level u) - scale (N.level v))) :=
          mul_le_mul_of_nonneg_left hd hp.le
      _ = 100 / 99 * (1 - (100 : ℝ) ^ N.level u * scale (N.level v)) := by
          rw [← hm]
          ring
      _ ≤ 100 / 99 := by nlinarith [mul_pos hp hs]

end Transfer

end NetTree

end B0206.Forest
