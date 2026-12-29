module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

noncomputable section

namespace B0183

open Filter Topology

universe u w

variable {G : Type u} [Group G] [TopologicalSpace G]

structure IsProPGroup (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : Prop where
  basis : ∀ s ∈ 𝓝 (1 : G), ∃ N : OpenNormalSubgroup G, (N : Set G) ⊆ s
  index : ∀ N : OpenNormalSubgroup G, ∃ e : ℕ, N.toSubgroup.index = p ^ e

structure FreeProPBasis (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] (X : Type w) where
  generators : X → G
  converges : ∀ U : OpenNormalSubgroup G, {i | generators i ∉ U}.Finite
  universal : ∀ (n : ℕ) [Group (Fin n)], (∃ e : ℕ, n = p ^ e) →
    ∀ f : X → Fin n, {i | f i ≠ 1}.Finite →
      ∃! h : G →* Fin n, IsOpen (h.ker : Set G) ∧ ∀ i, h (generators i) = f i

structure SeparatingChain (G : Type u) [Group G] [TopologicalSpace G] where
  subgroup : ℕ → OpenNormalSubgroup G
  decreasing : Antitone subgroup
  separates : ∀ g : G, (∀ n, g ∈ subgroup n) → g = 1

def CountablyBased (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ N : ℕ → OpenNormalSubgroup G, ∀ U, ∃ n, N n ≤ U

namespace SeparatingChain

variable [IsTopologicalGroup G] [CompactSpace G]

theorem exists_subset (c : SeparatingChain G) (s : Set G) (hs : s ∈ 𝓝 (1 : G)) :
    ∃ n, (c.subgroup n : Set G) ⊆ s := by
  let V := fun i => (c.subgroup i : Set G)
  have hc : ∀ i, IsClosed (V i) := fun i => (c.subgroup i).toOpenSubgroup.isClosed
  have hd : Directed (· ⊇ ·) V := fun i j =>
    ⟨max i j, c.decreasing (le_max_left _ _), c.decreasing (le_max_right _ _)⟩
  apply exists_subset_nhds_of_isCompact' hd (fun i => (hc i).isCompact) hc
  apply mem_nhdsSet_iff_forall.mpr
  intro g hg
  rw [c.separates g (Set.mem_iInter.mp hg)]
  exact hs

theorem cofinal (c : SeparatingChain G) (U : OpenNormalSubgroup G) :
    ∃ n, c.subgroup n ≤ U :=
  c.exists_subset U (U.toOpenSubgroup.isOpen.mem_nhds (one_mem U))

theorem tendsto_atBot (c : SeparatingChain G) : Tendsto c.subgroup atTop atBot := by
  refine Filter.tendsto_atBot.mpr fun U => ?_
  obtain ⟨n, hn⟩ := c.cofinal U
  exact (eventually_ge_atTop n).mono fun _ h => le_trans (c.decreasing h) hn

theorem countablyBased (c : SeparatingChain G) : CountablyBased G :=
  ⟨c.subgroup, c.cofinal⟩

end SeparatingChain

theorem IsProPGroup.exists_separatingChain [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    {p : ℕ} (h : IsProPGroup p G) (hb : CountablyBased G) : Nonempty (SeparatingChain G) := by
  obtain ⟨N, hN⟩ := hb
  let V : ℕ → OpenNormalSubgroup G := fun n =>
    Nat.rec (motive := fun _ => OpenNormalSubgroup G) (N 0) (fun k U => U ⊓ N (k + 1)) n
  have hv : ∀ n, V n ≤ N n := by
    rintro (_ | n)
    · exact le_rfl
    · exact inf_le_right
  refine ⟨V, antitone_nat_of_succ_le (fun n => show V n ⊓ N (n + 1) ≤ V n from inf_le_left),
    fun g hg => ?_⟩
  by_contra hn
  obtain ⟨U, hU⟩ := h.basis {g}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds
    (show (1 : G) ≠ g from Ne.symm hn))
  obtain ⟨n, hn'⟩ := hN U
  exact hU (hn' (hv n (hg n))) rfl

end B0183
