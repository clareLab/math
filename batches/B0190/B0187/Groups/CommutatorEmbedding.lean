module

public import B0187.Groups.Diagonal

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology
open scoped commutatorElement

variable {k G : Type*} [Field k] [Group G] {d : G → G → ℝ}
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem isNegligible_of_rank_le (hn : ∀ i, 0 < n i) {X : MatrixSequence k (pairedSize n)}
    (h : ∀ j, ((X j).rank : ℝ) ≤ n (Nat.unpair j).2) :
    IsNegligible (pairedUltrafilter ω) X := by
  let G := fun p : ℕ × ℕ => expandedRank X (Nat.pair p.1 p.2)
  have he : expandedRank X = fun j => G (Nat.unpair j) := by
    funext j
    simp [G]
  rw [IsNegligible, he]
  refine tendsto_pairedUltrafilter (G := G) (tendsto_zero_of_levels
    (fun p => expandedRank_nonneg _ _) 1 fun m _ => ?_)
  refine ⟨fun _ => 1 / 2 ^ m, _, fun i => ?_, tendsto_const_nhds, le_rfl⟩
  have hh := h (Nat.pair m i)
  rw [Nat.unpair_pair] at hh
  have hi : (0 : ℝ) < n i := by exact_mod_cast hn i
  simp only [G, expandedRank, pairedSize, Nat.unpair_pair, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp
  exact hh

theorem exists_commutator_projection (hn : ∀ i, 0 < n i) :
    ∃ b : (RankUltraproduct k (pairedSize n) (pairedUltrafilter ω))ˣ,
      ∀ u : (i : ℕ) → GL (Fin (n i)) k,
      ∃ a : (RankUltraproduct k (pairedSize n) (pairedUltrafilter ω))ˣ,
      (⁅a, b⁆ : (RankUltraproduct k (pairedSize n) (pairedUltrafilter ω))ˣ).val =
        projection k (pairedSize n) (pairedUltrafilter ω) (repeatedMatrix fun i => (u i).val) := by
  choose B hB using fun j : ℕ =>
    exists_commutator_diagonalAmplification (m := n (Nat.unpair j).2) (k := k)
      (2 ^ (Nat.unpair j).1)
  refine ⟨projectedUnit _ (n := pairedSize n) B, fun u => ?_⟩
  choose A hab using fun j => hB j (u (Nat.unpair j).2)
  refine ⟨projectedUnit _ (n := pairedSize n) A, ?_⟩
  refine (projectedUnit_commutator (n := pairedSize n) A B).trans ?_
  rw [eq_comm, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff]
  exact isNegligible_of_rank_le hn hab

theorem exists_commutator_embedding (h : IsRankMetric k G d) :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : G →* (RankUltraproduct k n ω)ˣ),
      (∀ i, 0 < n i) ∧ Function.Injective f ∧
        (∀ g h, entryRank (quotientRank k n ω) (↑(f g) - ↑(f h)) = d g h) ∧
        ∃ b : (RankUltraproduct k n ω)ˣ, ∀ g, ∃ a : (RankUltraproduct k n ω)ˣ, ⁅a, b⁆ = f g := by
  obtain ⟨hd, ω, n, θ, hn, h1, hm, ht⟩ := h
  let N := pairedSize n
  let Ω := pairedUltrafilter ω
  let M := fun g => repeatedMatrix (modelMatrix θ g)
  have hn' (j : ℕ) : 0 < N j := Nat.mul_pos (Nat.two_pow_pos _) (hn _)
  have hadd (g h : G) : M g - M h = repeatedMatrix (modelMatrix θ g - modelMatrix θ h) := by
    funext j
    simp [M, repeatedMatrix]; rfl
  let f : G →* RankUltraproduct k N Ω :=
    { toFun := fun g => projection k N Ω (M g)
      map_one' := by
        have h : M 1 = 1 := funext fun j => by
          simp [M, repeatedMatrix, modelMatrix, h1]
          rfl
        rw [h, map_one]
      map_mul' := fun g h => by
        have he : M (g * h) - M g * M h = repeatedMatrix
            (modelMatrix θ (g * h) - modelMatrix θ g * modelMatrix θ h) := by
          funext j
          simp [M, repeatedMatrix]; rfl
        rw [← map_mul, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff, he]
        exact tendsto_repeatedMatrix (hm g h) }
  let u := f.toHomUnits
  have he (g h : G) : entryRank (quotientRank k N Ω) (↑(u g) - ↑(u h)) = d g h := by
    have hh := entryRank_projection (ω := Ω) (M g - M h) hn'
    rw [map_sub] at hh
    refine tendsto_nhds_unique hh ?_
    rw [hadd]
    exact tendsto_repeatedMatrix (ht g h)
  obtain ⟨b, hb⟩ := exists_commutator_projection (k := k) (ω := ω) hn
  refine ⟨Ω, N, u, hn', ?_, he, b, fun g => ?_⟩
  · intro g h hgh
    by_contra hne
    have hp := hd g h hne
    rw [← he, hgh, sub_self] at hp
    have hz : entryRank (quotientRank k N Ω) 0 = 0 :=
      (isSylvesterRank_quotientRank hn').zero _ _
    exact hp.ne hz.symm
  · obtain ⟨a, hab⟩ := hb (θ g)
    exact ⟨a, Units.ext hab⟩

end

end B0187
