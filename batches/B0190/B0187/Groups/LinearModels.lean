module

public import B0187.Groups.RankMetric
public import B0187.Groups.UniformSeparation
public import B0187.Envelope.Extension
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

namespace B0187

noncomputable section

open Statements Filter Topology
open B0062.Statements (IsLinearSofic)

variable {k G : Type*} [Field k] [Group G] {n : ℕ → ℕ} {ω : Ultrafilter ℕ}

def modelMatrix (θ : G → (i : ℕ) → GL (Fin (n i)) k) (g : G) : MatrixSequence k n :=
  fun i => θ g i

def modelMetric (ω : Ultrafilter ℕ) (θ : G → (i : ℕ) → GL (Fin (n i)) k) (g h : G) : ℝ :=
  entryRank (quotientRank k n ω) (projection k n ω (modelMatrix θ g - modelMatrix θ h))

theorem isRankMetric_of_model (θ : G → (i : ℕ) → GL (Fin (n i)) k) (hn : ∀ i, 0 < n i)
    (h1 : ∀ i, θ 1 i = 1)
    (hm : ∀ g h, IsNegligible ω
      (modelMatrix θ (g * h) - modelMatrix θ g * modelMatrix θ h))
    (hs : ∀ g, g ≠ 1 → 0 < modelMetric ω θ g 1) :
    IsRankMetric k G (modelMetric ω θ) := by
  let f : G →* RankUltraproduct k n ω :=
    { toFun := fun g => projection k n ω (modelMatrix θ g)
      map_one' := by
        have h : modelMatrix θ 1 = 1 := funext fun i => by simp [modelMatrix, h1]
        rw [h, map_one]
      map_mul' := fun g h => by
        rw [← map_mul, ← sub_eq_zero, ← map_sub, projection_eq_zero_iff]
        exact hm g h }
  have he (g h : G) :
      modelMetric ω θ g h = entryRank (quotientRank k n ω) (f g - f h) := by
    rw [modelMetric, map_sub]
    rfl
  have hz : entryRank (quotientRank k n ω) 0 = 0 :=
    (isSylvesterRank_quotientRank hn).zero _ _
  refine ⟨fun g h hgh => ?_, ω, n, θ, hn, h1, hm,
    fun g h => entryRank_projection (modelMatrix θ g - modelMatrix θ h) hn⟩
  rw [he]
  refine lt_of_le_of_ne ((isSylvesterRank_quotientRank hn).entryRank_nonneg _) fun h0 => ?_
  have hfg := sub_eq_zero.mp (isFaithful_quotientRank hn _ h0.symm)
  have heq : f (g * h⁻¹) = f 1 := by rw [map_mul, hfg, ← map_mul, mul_inv_cancel]
  have hp := hs (g * h⁻¹) (fun h => hgh (mul_inv_eq_one.mp h))
  rw [he, heq, sub_self, hz] at hp
  exact lt_irrefl _ hp

theorem exists_rankMetric_of_isLinearSofic (hc : Countable G) (h : IsLinearSofic k G) :
    ∃ d : G → G → ℝ, IsRankMetric k G d ∧ ∀ g, g ≠ 1 → 1 / 3 ≤ d g 1 := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let F := fun i => (Finset.range i).image e
  have he' (g : G) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), g ∈ F i := by
    obtain ⟨j, rfl⟩ := he g
    filter_upwards [(eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
  choose n θ hn h1 hm hs using fun i =>
    uniformRankSeparation k G h (F i) (1 / 2 ^ i) (by positivity)
  let φ : G → (i : ℕ) → GL (Fin (n i)) k := fun g i => θ i g
  let ω := hyperfilter ℕ
  have hu : ∀ g, g ≠ 1 → 1 / 3 ≤ modelMetric ω φ g 1 := by
    intro g hg
    have hl := tendsto_const_nhds (x := (1 / 3 : ℝ)) |>.sub (tendsto_div_two_pow 1)
    rw [sub_zero] at hl
    apply le_of_tendsto_of_tendsto hl
      (entryRank_projection (ω := ω) (modelMatrix φ g - modelMatrix φ 1) hn)
    filter_upwards [he' g] with i hi
    rw [expandedRank, le_div_iff₀ (by exact_mod_cast hn i)]
    simp only [Pi.sub_apply, modelMatrix, φ, h1, Units.val_one]
    exact hs i g hi hg
  refine ⟨modelMetric ω φ, isRankMetric_of_model φ hn (fun i => h1 i) ?_
    (fun g hg => lt_of_lt_of_le (by norm_num) (hu g hg)), hu⟩
  intro g h
  refine squeeze_zero' (Eventually.of_forall (expandedRank_nonneg _)) ?_ (tendsto_div_two_pow 1)
  filter_upwards [he' g, he' h] with i hi hj
  rw [expandedRank, div_le_iff₀ (by exact_mod_cast hn i)]
  exact hm i g hi h hj

end

end B0187
