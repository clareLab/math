module

public import B0207.Divergence.HeadRemoval
public import B0207.Lifts.Minimal

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology Statements
open scoped RealInnerProductSpace

structure TailSystem (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) where
  r : ℕ → ℕ
  f : ∀ m, ℝ × ℝ × ℝ → TailSpace Nk Dk m (r m)
  K : ℕ → Finset (ℝ × ℝ × ℝ)
  c : ℝ
  c_pos : 0 < c
  zero_mem : ∀ m, (0 : ℝ × ℝ × ℝ) ∈ K m
  exhaust : ∀ g ∈ dyadicPoints, ∀ᶠ m in atTop, g ∈ K m
  lipschitz : ∀ m, ∀ u ∈ foelnerSet m, ∀ g ∈ K m, ∀ h ∈ K m,
    ‖f m (similarityAct u g) - f m (similarityAct u h)‖ ≤
      heisenbergDist (similarityAct u g) (similarityAct u h)
  lower : ∀ m, ∀ u ∈ foelnerSet m, ∀ g ∈ K m, ∀ h ∈ K m, g.1 = h.1 → g.2.1 = h.2.1 →
    c * heisenbergDist (similarityAct u g) (similarityAct u h) ≤
      ‖f m (similarityAct u g) - f m (similarityAct u h)‖

variable {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}

theorem exists_tailSystem {L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (hX : ∀ N, BallEmbedsWith (lp (blockSequence Nk Dk).E 2) N L₀) :
    ∃ S : TailSystem Nk Dk, S.c = 1 / (24 * L₀) := by
  classical
  obtain ⟨e, he⟩ := dyadicPoints_countable.exists_eq_range ⟨0, zero_mem_dyadicPoints⟩
  set Kx : ℕ → Finset (ℝ × ℝ × ℝ) := fun m => insert 0 ((Finset.range m).image e)
  have hKx : ∀ m, ∀ g ∈ Kx m, g ∈ dyadicPoints := by
    intro m g hg
    simp only [Kx, Finset.mem_insert, Finset.mem_image] at hg
    rcases hg with rfl | ⟨j, -, rfl⟩
    · exact zero_mem_dyadicPoints
    · rw [he]
      exact Set.mem_range_self j
  set K2 : ℕ → Finset (ℝ × ℝ × ℝ) := fun m =>
    (foelnerSet m).biUnion fun u => (Kx m).image (similarityAct u)
  have hK2 : ∀ m, ∀ g ∈ K2 m, g ∈ dyadicPoints := by
    intro m g hg
    simp only [K2, Finset.mem_biUnion, Finset.mem_image] at hg
    obtain ⟨u, hu, x, hx, rfl⟩ := hg
    exact similarityAct_mem_dyadicPoints (mem_foelnerSet_dyadic hu).1 (hKx m x hx)
  have hmem : ∀ m, ∀ u ∈ foelnerSet m, ∀ g ∈ Kx m, similarityAct u g ∈ K2 m := by
    intro m u hu g hg
    simp only [K2, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨u, hu, g, hg, rfl⟩
  choose r f hf using fun m => exists_tail_map hL₀ hX m (K2 m) (hK2 m)
  have hL : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
  refine ⟨{ r := r
            f := f
            K := Kx
            c := 1 / (24 * L₀)
            c_pos := by positivity
            zero_mem := fun m => Finset.mem_insert_self _ _
            exhaust := ?_
            lipschitz := ?_
            lower := ?_ }, rfl⟩
  · intro g hg
    rw [he] at hg
    obtain ⟨j, rfl⟩ := hg
    filter_upwards [eventually_gt_atTop j] with m hm
    simp only [Kx, Finset.mem_insert, Finset.mem_image]
    exact Or.inr ⟨j, Finset.mem_range.mpr hm, rfl⟩
  · intro m u hu g hg h hh
    exact (hf m _ (hmem m u hu g hg) _ (hmem m u hu h hh)).1
  · intro m u hu g hg h hh h1 h2
    have hc := (hf m _ (hmem m u hu g hg) _ (hmem m u hu h hh)).2 (by
      simp [similarityAct, heisenbergMul, dilation, h1]) (by
      simp [similarityAct, heisenbergMul, dilation, h2])
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith

namespace TailSystem

variable (S : TailSystem Nk Dk)

def scaleCount : ∀ m, Fin (S.r m) → ℕ := fun m j => Nk (m + j)

def weight : ∀ m, Fin (S.r m) → ℝ := fun m j => Dk (m + j)

def averaging : AveragingData (fun m => Fin (S.r m))
    (fun m j => BlockSpace (S.scaleCount m j) (S.weight m j)) where
  f := S.f
  K := S.K
  L := 1
  L_nonneg := zero_le_one
  zero_mem := S.zero_mem
  exhaust := S.exhaust
  lipschitz m u hu g hg h hh := by
    rw [one_mul]
    exact S.lipschitz m u hu g hg h hh

def equivariantData : EquivariantMapData (BlockUltra S.scaleCount S.weight)
    (PairUltra S.scaleCount) where
  b := S.averaging.map
  R := minimalPair S.weight
  T := AveragingData.transport (fun m j => BlockSpace (S.scaleCount m j) (S.weight m j))
  T' := pairTransport S.scaleCount
  L := 1
  lipschitz g hg h hh := S.averaging.norm_map_sub_le hg hh
  equivariant σ hσ g hg h hh := S.averaging.map_equivariant hσ hg hh
  norm_T σ y := norm_ultraMap _ y
  norm_R y := norm_minimalPair S.weight y
  R_add y y' h := minimalPair_add S.weight h
  R_smul c hc y := minimalPair_smul S.weight hc y
  R_T σ y := minimalPair_transport S.weight σ y
  T'_smul σ c p := ultraMap_smul _ c p
  norm_T'_sub σ p q := by
    simp only [pairTransport]
    rw [← ultraMap_sub, norm_ultraMap]
  R_continuous := continuous_minimalPair S.weight

theorem le_norm_map_sub {g h : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints) (hh : h ∈ dyadicPoints)
    (h1 : g.1 = h.1) (h2 : g.2.1 = h.2.1) :
    S.c * heisenbergDist g h ≤ ‖S.averaging.map g - S.averaging.map h‖ := by
  refine S.averaging.le_norm_map_sub hg hh S.c_pos.le ?_
  filter_upwards [S.exhaust g hg, S.exhaust h hh] with m hgm hhm
  intro u hu
  exact S.lower m u hu g hgm h hhm h1 h2

end TailSystem

end

end B0207
