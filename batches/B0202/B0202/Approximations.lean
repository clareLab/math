module

public import B0202.RelativeEstimate

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements Filter Topology

def GapPairImprovement : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G) (κ : ℝ), IsGapPair S κ →
    ∀ α ε η : ℝ, 0 < α → 0 < ε → 0 < η →
      ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
        ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
        (∀ g ∈ F, ∀ h ∈ F,
          ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
        HasImprovement (fun s : S => U s) κ α ε (2 + η)

theorem gapPairImprovement : GapPairImprovement := by
  classical
  intro G _ S κ hgap α ε η hα hε hη
  have := hgap.countable
  have : Nonempty S := hgap.1.to_subtype
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * α ^ 2 * (η / (8 + 4 * η)) ^ 3))
  have hm' : 1 / (2 * α ^ 2 * (η / (8 + 4 * η)) ^ 3) < 2 * (m : ℝ) + 1 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  by_contra hn
  push Not at hn
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let F (i : ℕ) := (Finset.range i).image e
  have he' (g : G) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), g ∈ F i := by
    obtain ⟨j, rfl⟩ := he g
    filter_upwards [(eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
  choose d hd U h₁ hmul ht using fun i => hn (F i) (1 / 2 ^ i) (by positivity)
  have hc : Tendsto (fun i : ℕ => 1 / (2 : ℝ) ^ i) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mono_left
      Nat.hyperfilter_le_atTop
  have hmodel : ∀ g h : G, Tendsto (fun n =>
      ‖matrixVector ((U n (g * h)).val - (U n g).val * (U n h).val)‖)
      (hyperfilter ℕ) (𝓝 0) := by
    intro g k
    have hh := hc.sqrt
    rw [Real.sqrt_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [he' g, he' k] with i hg hk
    exact Real.le_sqrt_of_sq_le (hmul i g hg k hk)
  let M : UnitaryModel G := ⟨d, U, hd, h₁, hmodel⟩
  obtain ⟨i, hi⟩ := (eventually_family_bound M S hgap m
    (by positivity : (0 : ℝ) < α * η / 8 * ε)).exists
  exact ht i (hasImprovement_of_orthogonal_bound (fun s : S => U i s) (hd i) hgap.2.1 hα hη
    hm' hi)

def KazhdanPairImprovement : Prop :=
  ∀ (G : Type) [Group G] (S : Finset G), S.Nonempty →
    ∀ Q : SoficGroups.KazhdanPair.{0,0} G, Q.generators ⊆ S →
    ∀ α ε η : ℝ, 0 < α → 0 < ε → 0 < η →
      ∃ (F : Finset G) (δ : ℝ), 0 < δ ∧
        ∀ (d : ℕ), 0 < d → ∀ (U : G → UnitaryMatrix d), U 1 = 1 →
        (∀ g ∈ F, ∀ h ∈ F,
          ‖matrixVector ((U (g * h)).val - (U g).val * (U h).val)‖ ^ 2 ≤ δ) →
        HasImprovement (fun s : S => U s) (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε
          (2 + η)

theorem kazhdanPairImprovement : KazhdanPairImprovement := by
  intro G _ S hS Q hq α ε η hα hε hη
  exact gapPairImprovement G S _ (isGapPair_of_kazhdanPair S Q hS hq) α ε η hα hε hη

end

end B0202
