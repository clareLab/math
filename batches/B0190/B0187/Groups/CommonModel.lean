module

public import B0187.Groups.UnitMetric

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology

theorem exists_common_ultrafilter (ω ν : Ultrafilter ℕ) :
    ∃ (μ : Ultrafilter ℕ) (s t : ℕ → ℕ), Tendsto s μ ω ∧ Tendsto t μ ν := by
  let η := ω.bind fun i => ν.map (Prod.mk i)
  let μ := η.map fun p => Nat.pair p.1 p.2
  refine ⟨μ, fun i => (Nat.unpair i).1, fun i => (Nat.unpair i).2, ?_, ?_⟩
  · unfold μ
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    intro S hS
    rw [Filter.mem_map]
    have he : (η : Filter (ℕ × ℕ)) = Filter.bind (ω : Filter ℕ)
        (fun i => (ν.map (Prod.mk i) : Filter (ℕ × ℕ))) := rfl
    rw [he]
    refine Filter.mem_bind'.mpr ?_
    filter_upwards [hS] with i hi
    rw [Ultrafilter.coe_map, Filter.mem_map]
    exact Eventually.of_forall fun j => by simpa using hi
  · unfold μ
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    intro S hS
    rw [Filter.mem_map]
    have he : (η : Filter (ℕ × ℕ)) = Filter.bind (ω : Filter ℕ)
        (fun i => (ν.map (Prod.mk i) : Filter (ℕ × ℕ))) := rfl
    rw [he]
    refine Filter.mem_bind'.mpr (Eventually.of_forall fun i => ?_)
    rw [Ultrafilter.coe_map, Filter.mem_map]
    filter_upwards [hS] with j hj
    simpa using hj

variable {k G H : Type*} [Field k] [Group G] [Group H]

theorem exists_amplification (k : Type*) [Field k] {m n : ℕ} (_hm : 0 < m) (hn : 0 < n)
    (h : m ∣ n) :
    ∃ f : Matrix (Fin m) (Fin m) k →+* Matrix (Fin n) (Fin n) k,
      ∀ X, ((f X).rank : ℝ) / n = (X.rank : ℝ) / m := by
  obtain ⟨q, hq⟩ := h
  rw [mul_comm] at hq
  subst n
  have hp : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_mul_pos_right hn
  refine ⟨diagonalAmplification q, fun X => ?_⟩
  rw [rank_diagonalAmplification, Nat.cast_mul, mul_div_mul_left _ _ hp.ne']

theorem exists_isometric_unit_hom {d : G → G → ℝ} {n N : ℕ → ℕ} {ω μ : Ultrafilter ℕ}
    (θ : G → (i : ℕ) → GL (Fin (n i)) k)
    (hn : ∀ i, 0 < n i) (h1 : ∀ i, θ 1 i = 1)
    (hm : ∀ g h, IsNegligible ω
      (modelMatrix θ (g * h) - modelMatrix θ g * modelMatrix θ h))
    (ht : ∀ g h, Tendsto (expandedRank (modelMatrix θ g - modelMatrix θ h)) ω (𝓝 (d g h)))
    (hd : ∀ g h, g ≠ h → 0 < d g h)
    (s : ℕ → ℕ) (hs : Tendsto s μ ω) (hN : ∀ i, 0 < N i) (hdiv : ∀ i, n (s i) ∣ N i) :
    ∃ f : G →* (RankUltraproduct k N μ)ˣ, Function.Injective f ∧ unitMetric f = d := by
  choose F hF using fun i => exists_amplification k (hn (s i)) (hN i) (hdiv i)
  let T (X : MatrixSequence k n) : MatrixSequence k N := fun i => F i (X (s i))
  have he (X : MatrixSequence k n) : expandedRank (T X) = expandedRank X ∘ s :=
    funext fun i => hF i _
  let M := fun g => T (modelMatrix θ g)
  let f : G →* RankUltraproduct k N μ :=
    { toFun := fun g => projection k N μ (M g)
      map_one' := by
        have h : M 1 = 1 := funext fun i => by simp [M, T, modelMatrix, h1]
        rw [h, map_one]
      map_mul' := fun g h => by
        have hh : M (g * h) - M g * M h = T
            (modelMatrix θ (g * h) - modelMatrix θ g * modelMatrix θ h) := by
          funext i
          simp [M, T]
        rw [← map_mul, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff, hh, IsNegligible, he]
        exact Tendsto.comp (hm g h) hs }
  let u := f.toHomUnits
  have hu : unitMetric u = d := by
    funext g h
    have hh := entryRank_projection (ω := μ) (M g - M h) hN
    rw [map_sub] at hh
    refine tendsto_nhds_unique hh ?_
    rw [show M g - M h = T (modelMatrix θ g - modelMatrix θ h) by
      funext i; simp [M, T], he]
    exact (ht g h).comp hs
  refine ⟨u, fun g h heq => ?_, hu⟩
  by_contra hne
  have hp := hd g h hne
  rw [← hu, unitMetric, heq, sub_self, (isSylvesterRank_quotientRank hN).entryRank_zero] at hp
  exact lt_irrefl _ hp

end

end B0187
