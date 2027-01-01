module

public import B0191.Hyperlinear.MatrixVectors
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology Statements
open scoped InnerProductSpace

variable {G : Type*} [Group G]

structure UnitaryModel (G : Type*) [Group G] where
  size : ℕ → ℕ
  unitary : ∀ n, G → UnitaryMatrix (size n)
  positive : ∀ n, 0 < size n
  identity : ∀ n, unitary n 1 = 1
  multiplicative : ∀ g h : G, Tendsto (fun n =>
    ‖matrixVector ((unitary n (g * h)).val - (unitary n g).val * (unitary n h).val)‖)
    (hyperfilter ℕ) (𝓝 0)

def UnitaryModel.TraceZero (U : UnitaryModel G) : Prop :=
  ∀ g : G, g ≠ 1 → Tendsto (fun n => ‖(U.unitary n g).val.trace‖ / U.size n)
    (hyperfilter ℕ) (𝓝 0)

theorem exists_unitary_model [Countable G] (h : IsHyperlinear G) :
    ∃ U : UnitaryModel G, U.TraceZero := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let F (i : ℕ) := (Finset.range i).image e
  have he' (g : G) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), g ∈ F i := by
    obtain ⟨j, rfl⟩ := he g
    filter_upwards [(eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
    exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
  choose d U hd h₁ hm ht using fun i => h (F i) (1 / 2 ^ i) (by positivity)
  have hc : Tendsto (fun i : ℕ => 1 / (2 : ℝ) ^ i) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mono_left
      Nat.hyperfilter_le_atTop
  refine ⟨⟨d, U, hd, h₁, ?_⟩, ?_⟩
  · intro g k
    have hh := hc.sqrt
    rw [Real.sqrt_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
    filter_upwards [he' g, he' k] with i hg hk
    apply Real.le_sqrt_of_sq_le
    rw [matrixVector_norm_sq, div_le_iff₀ (by exact_mod_cast hd i)]
    exact hm i g hg k hk
  · intro g hg
    refine squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
      (norm_nonneg _) (Nat.cast_nonneg _)) ?_ hc
    filter_upwards [he' g] with i hi
    exact (div_le_iff₀ (by exact_mod_cast hd i)).mpr (ht i g hi hg)

theorem UnitaryModel.TraceZero.separation {U : UnitaryModel G} (h : U.TraceZero)
    {g : G} (hg : g ≠ 1) :
    Tendsto (fun n => ‖matrixVector ((U.unitary n g).val - 1)‖ ^ 2)
      (hyperfilter ℕ) (𝓝 2) := by
  have he : Tendsto (fun n => (U.unitary n g).val.trace / U.size n)
      (hyperfilter ℕ) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_div, Complex.norm_natCast]
    exact h g hg
  have hh := (tendsto_const_nhds (x := (2 : ℝ))).sub
    (((Complex.continuous_re.tendsto 0).comp he).const_mul 2)
  rw [Complex.zero_re, mul_zero, sub_zero] at hh
  refine hh.congr fun n => ?_
  have h₁ := matrixVector_unitary_norm (U.positive n) (U.unitary n g)
  have h₂ : ‖matrixVector (1 : ComplexMatrix (U.size n))‖ = 1 :=
    matrixVector_unitary_norm (U.positive n) 1
  rw [matrixVector_sub, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), h₁, h₂,
    matrixVector_inner, star_one, one_mul]
  simp
  ring

end

end B0191
