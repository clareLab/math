module

public import B0188.ProP.CountableBasis
public import B0188.ProP.KernelGenerators
public import B0188.Statements.Auxiliary

public section

namespace B0188

open B0183 Filter Topology

universe v

variable {G : Type v} [Group G] [TopologicalSpace G]

theorem chain_of_intersection (N : ℕ → OpenNormalSubgroup G)
    (h : ∀ g : G, (∀ n, g ∈ N n) → g = 1) : Nonempty (SeparatingChain G) := by
  let V : ℕ → OpenNormalSubgroup G := fun n =>
    Nat.rec (motive := fun _ => OpenNormalSubgroup G) (N 0) (fun k U => U ⊓ N (k + 1)) n
  have hv : ∀ n, V n ≤ N n := by
    rintro (_ | n)
    · exact le_rfl
    · exact inf_le_right
  exact ⟨⟨V, antitone_nat_of_succ_le (fun n => show V n ⊓ N (n + 1) ≤ V n from inf_le_left),
    fun g hg => h g fun i => hv i (hg i)⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {p : ℕ} [Fact p.Prime]

theorem chain_of_open (H : Subgroup G) [CompactSpace H] (ho : IsOpen (H : Set G))
    (ch : SeparatingChain H) : Nonempty (SeparatingChain G) := by
  choose U hu hv using fun n => exists_subgroupIntersection_le H ho (ch.subgroup n)
  apply chain_of_intersection U
  intro g hg
  let x : H := ⟨g, hu 0 (hg 0)⟩
  exact congrArg Subtype.val (ch.separates x fun n => hv n (show x ∈ subgroupIntersection H
    (U n) from hg n))

theorem chain_of_free_extension (hg : IsProPGroup p G) (h : FreeByPadicIntegers p G) :
    Nonempty (SeparatingChain G) := by
  obtain ⟨f, hf, _, X, hc, ⟨b⟩⟩ := h
  have hk : IsClosed (f.ker : Set G) := isClosed_eq hf continuous_const
  have : CompactSpace f.ker := isCompact_iff_compactSpace.mp hk.isCompact
  obtain ⟨ch⟩ := (FreeProPBasis.exists_chain_iff_countable
    (IsProPGroup.subgroup f.ker hg) b).mpr hc
  choose V hv using fun n => IsProPGroup.subgroup_basis f.ker hg (ch.subgroup n)
    ((ch.subgroup n).isOpen.mem_nhds (one_mem _))
  have hf' : Continuous (fun g => (f g).toAdd) := hf
  have hU (n : ℕ) : ∃ U : OpenNormalSubgroup G, (U : Set G) ⊆
      {g | ‖(f g).toAdd‖ < 1 / ((n : ℝ) + 1)} := by
    apply hg.basis
    exact hf'.norm.continuousAt.eventually (gt_mem_nhds (by
      change ‖(f 1).toAdd‖ < 1 / ((n : ℝ) + 1)
      rw [map_one, show (1 : Multiplicative ℤ_[p]).toAdd = 0 from rfl, norm_zero]
      positivity))
  choose U hu using hU
  apply chain_of_intersection (fun n => U n ⊓ V n)
  intro g hmem
  have hz : (f g).toAdd = 0 := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
    exact hn'.not_ge (le_of_lt (hu n (hmem n).1))
  let x : f.ker := ⟨g, Multiplicative.toAdd.injective hz⟩
  exact congrArg Subtype.val (ch.separates x fun n => hv n (show x ∈ subgroupIntersection f.ker
    (V n) from (hmem n).2))

theorem padicKernelGenerators : Statements.PadicKernelGenerators := by
  intro p _ G _ _ _ _ _ hG hfin f hf g hg
  obtain ⟨t, ht, he, ht1⟩ := exists_padic_section hG f hf g hg
  obtain ⟨T, y, hy, hx, hd⟩ := exists_dense_commutator_sequences f t hf ht he hfin
  let x := fun i n => (⟨y i n, hy i n⟩ : f.ker)
  rw [ht1] at hx
  exact ⟨t, ht, he, ht1, exists_kernel_homeomorph f t hf ht he, T, x, hx, hd,
    IsProPGroup.commutator_sequence_finite f.ker hG x (fun i j => ⟨g, hx i j⟩)⟩

end B0188
