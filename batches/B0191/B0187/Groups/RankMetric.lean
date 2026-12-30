module

public import B0187.Rank.Model
public import B0187.Rank.Entry

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology
open B0062.Statements (IsLinearSofic)

variable {k G : Type*} [Field k] [Group G] {d : G → G → ℝ}
  {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

theorem isLinearSofic_of_isRankMetric (h : IsRankMetric k G d) : IsLinearSofic k G := by
  obtain ⟨hd, ω, n, θ, hn, h1, hm, ht⟩ := h
  refine ⟨fun g => d g 1 / 2, fun g hg => half_pos (hd g 1 hg), fun F ε hε => ?_⟩
  have he : ∀ᶠ i in ω, ∀ g ∈ F, ∀ h ∈ F,
      (((θ (g * h) i : Matrix (Fin (n i)) (Fin (n i)) k) -
        (θ g i : Matrix (Fin (n i)) (Fin (n i)) k) * (θ h i : Matrix (Fin (n i)) (Fin (n i)) k)
        ).rank : ℝ) ≤ ε * n i := by
    refine (eventually_all_finset F).mpr fun g _ => (eventually_all_finset F).mpr fun h _ => ?_
    filter_upwards [(hm g h).eventually_lt_const hε] with i hi
    exact (div_lt_iff₀ (by exact_mod_cast hn i)).mp hi |>.le
  have hs : ∀ᶠ i in ω, ∀ g ∈ F, g ≠ 1 → d g 1 / 2 * n i ≤
      (((θ g i : Matrix (Fin (n i)) (Fin (n i)) k) - 1).rank : ℝ) := by
    refine (eventually_all_finset F).mpr fun g _ => ?_
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ h => (h hg).elim
    filter_upwards [(ht g 1).eventually_const_lt (half_lt_self (hd g 1 hg))] with i hi
    rw [h1, Units.val_one] at hi
    exact fun _ => ((lt_div_iff₀ (by exact_mod_cast hn i)).mp hi).le
  obtain ⟨i, hi, hi'⟩ := (he.and hs).exists
  exact ⟨n i, fun g => θ g i, hn i, h1 i, hi, hi'⟩

theorem entryRank_projection (X : MatrixSequence k n) (hn : ∀ i, 0 < n i) :
    Tendsto (expandedRank X) ω (𝓝 (entryRank (quotientRank k n ω) (projection k n ω X))) := by
  let Y := representative (projection k n ω X)
  have he (_x : ℤ) : IsNegligible ω (Y - X) := by
    unfold Y
    rw [← projection_eq_zero_iff, map_sub, projection_representative, sub_self]
  let M : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ => 0
  have e : ultraRank ω (fun _ : ℤ => X) 1 1 M = ultraRank ω (fun _ : ℤ => Y) 1 1 M :=
    le_antisymm (ultraRank_le_of_negligible hn
      (fun x => (he x).neg.congr fun i => neg_sub _ _) M)
      (ultraRank_le_of_negligible hn he M)
  have ht := tendsto_ultraRank (θ := fun _ : ℤ => X) (ω := ω) hn M
  rw [e] at ht
  change Tendsto _ _ (𝓝 (ultraRank ω (fun _ : ℤ => Y) 1 1 M))
  exact ht.congr (fun i => by simp [M, normalizedRank, rank_expandMatrix_single, expandedRank])

theorem exists_isometric_embedding (h : IsRankMetric k G d) :
    ∃ (ω : Ultrafilter ℕ) (n : ℕ → ℕ) (f : G →* (RankUltraproduct k n ω)ˣ),
      (∀ i, 0 < n i) ∧ Function.Injective f ∧
        ∀ g h, entryRank (quotientRank k n ω) (↑(f g) - ↑(f h)) = d g h := by
  obtain ⟨hd, ω, n, θ, hn, h1, hm, ht⟩ := h
  let M : G → MatrixSequence k n := fun g i => θ g i
  let f : G →* RankUltraproduct k n ω :=
    { toFun := fun g => projection k n ω (M g)
      map_one' := by
        have h : M 1 = 1 := funext fun i => by simp [M, h1]
        rw [h, map_one]
      map_mul' := fun g h => by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff]
        exact hm g h }
  let u := f.toHomUnits
  have he (g h : G) : entryRank (quotientRank k n ω) (↑(u g) - ↑(u h)) = d g h := by
    have hh := entryRank_projection (ω := ω) (M g - M h) hn
    rw [map_sub] at hh
    exact tendsto_nhds_unique hh (ht g h)
  refine ⟨ω, n, u, hn, ?_, he⟩
  intro g h hgh
  by_contra hne
  have hp := hd g h hne
  rw [← he, hgh, sub_self] at hp
  have hz : entryRank (quotientRank k n ω) 0 = 0 :=
    (isSylvesterRank_quotientRank hn).zero _ _
  exact hp.ne hz.symm

end

end B0187
