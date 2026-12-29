module

public import B0187.Groups.JointEmbedding
public import Mathlib.Topology.Bases

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

universe u v

variable {k : Type v} [Field k]

def rankPair {G : Type u} [Group G] {n : ℕ} (f : G → GL (Fin n) k) (p : G × G) : ℝ × ℝ :=
  let X := fun g => (f g : Matrix (Fin n) (Fin n) k)
  (((X (p.1 * p.2) - X p.1 * X p.2).rank : ℝ) / n, ((X p.1 - X p.2).rank : ℝ) / n)

theorem exists_sequence_model {G : Type u} [Group G] {d : G → G → ℝ}
    (hc : Countable G) (hd : IsRankMetric k G d) (j : ℕ) :
    ∃ (m : ℕ → ℕ) (φ : G → (i : ℕ) → GL (Fin (m i)) k),
      (∀ i, 0 < m i) ∧ (∀ i, i < j → m i = 1) ∧ (∀ i, φ 1 i = 1) ∧
      (∀ g h, IsNegligible (hyperfilter ℕ)
        (modelMatrix φ (g * h) - modelMatrix φ g * modelMatrix φ h)) ∧
      ∀ g h, Tendsto (expandedRank (modelMatrix φ g - modelMatrix φ h))
        (hyperfilter ℕ) (𝓝 (d g h)) := by
  obtain ⟨_, ω, n, θ, hn, h1, hm, ht⟩ := hd
  let F := fun i => rankPair (fun g : G => θ g i)
  let L : G × G → ℝ × ℝ := fun p => (0, d p.1 p.2)
  have hF : Tendsto F (ω : Filter ℕ) (𝓝 L) :=
    tendsto_pi_nhds.mpr fun p => (hm p.1 p.2).prodMk_nhds (ht p.1 p.2)
  have hcl : MapClusterPt L (⊤ : Filter ℕ) F := hF.mapClusterPt.mono le_top
  obtain ⟨s, hs, _⟩ := hcl.exists_seq_tendsto
  have hex (i : ℕ) : ∃ (m : ℕ) (f : G → GL (Fin m) k),
      0 < m ∧ (i < j → m = 1) ∧ f 1 = 1 ∧ (j ≤ i → rankPair f = F (s i)) := by
    by_cases h : j ≤ i
    · exact ⟨n (s i), fun g => θ g (s i), hn _, fun h' => (h'.not_ge h).elim, h1 _, fun _ => rfl⟩
    · exact ⟨1, fun _ => 1, Nat.one_pos, fun _ => rfl, rfl, fun h' => (h h').elim⟩
  choose m f hm hj hf he using hex
  have hlim : Tendsto (fun i => rankPair (f i)) (hyperfilter ℕ) (𝓝 L) := by
    apply (hs.mono_left Nat.hyperfilter_le_atTop).congr'
    filter_upwards [(eventually_ge_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact (he i hi).symm
  exact ⟨m, fun g i => f i g, hm, hj, hf, fun g h => (tendsto_pi_nhds.mp hlim (g, h)).fst_nhds,
    fun g h => (tendsto_pi_nhds.mp hlim (g, h)).snd_nhds⟩

theorem exists_countable_joint_embedding (G : ℕ → Type u) [∀ j, Group (G j)]
    (d : ∀ j, G j → G j → ℝ) (hc : ∀ j, Countable (G j)) (hd : ∀ j, IsRankMetric k (G j) (d j)) :
    ∃ (L : Type v) (_ : Group L) (r : L → L → ℝ) (ι : ∀ j, G j →* L),
      Countable L ∧ IsRankMetric k L r ∧
      ∀ j, Function.Injective (ι j) ∧ ∀ x y, r (ι j x) (ι j y) = d j x y := by
  choose m φ hm hj h1 hmul ht using fun j => exists_sequence_model (hc j) (hd j) j
  let N := fun i => ∏ j ∈ Finset.range (i + 1), m j i
  have hN (i) : 0 < N i := Finset.prod_pos fun j _ => hm j i
  have hdiv (j i) : m j i ∣ N i := by
    by_cases h : j ≤ i
    · exact Finset.dvd_prod_of_mem (fun j => m j i) (Finset.mem_range.mpr (by omega))
    · rw [hj j i (by omega)]
      exact one_dvd _
  choose f hf he using fun j => exists_isometric_unit_hom (φ j) (hm j) (h1 j) (hmul j)
    (ht j) (hd j).1 id (tendsto_id (x := (hyperfilter ℕ : Filter ℕ))) hN (hdiv j)
  let B := Subgroup.closure (⋃ j, Set.range (f j))
  let ι := fun j => (f j).codRestrict B fun x =>
    Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨j, x, rfl⟩)
  have hB : Countable B := countable_subgroup_closure
    (Set.countable_iUnion fun j => Set.countable_range (f j))
  refine ⟨B, inferInstance, unitMetric B.subtype, ι, hB,
    isRankMetric_of_unit_hom hN _ Subtype.val_injective, fun j => ⟨?_, ?_⟩⟩
  · exact fun _ _ h => hf j (congrArg Subtype.val h)
  · exact fun x y => congrFun (congrFun (he j) x) y

end

end B0187
