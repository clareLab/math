module

public import B0191.Statements.Main
public import B0191.Hyperlinear.KazhdanFamily
public import B0187.Groups.JointEmbedding
public import B0191.Hyperlinear.UnitaryApproximation

public section

namespace B0191

open Filter Topology Statements

theorem unitaryApproximation : UnitaryApproximation := by
  classical
  intro G _ S hs Q hq κ
  have hgen : Subgroup.closure (S : Set G) = ⊤ :=
    top_unique ((closure_kazhdanPair Q).symm.le.trans (Subgroup.closure_mono hq))
  have : Countable G := by
    have hc := B0187.countable_subgroup_closure S.finite_toSet.countable
    rw [hgen] at hc
    let f : G → ↥(⊤ : Subgroup G) := fun x => ⟨x, Subgroup.mem_top _⟩
    have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
    exact hf.countable
  refine ⟨closure_kazhdanPair Q, ?_, ?_⟩
  · intro α ε η hα hε hη
    by_contra hn
    push Not at hn
    obtain ⟨e, he⟩ := exists_surjective_nat G
    let F (i : ℕ) := (Finset.range i).image e
    have he' (g : G) : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), g ∈ F i := by
      obtain ⟨j, rfl⟩ := he g
      filter_upwards [(eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop] with i hi
      exact Finset.mem_image_of_mem e (Finset.mem_range.mpr hi)
    choose d hd U h₁ hm ht using fun i => hn (F i) (1 / 2 ^ i) (by positivity)
    have hc : Tendsto (fun i : ℕ => 1 / (2 : ℝ) ^ i) (hyperfilter ℕ) (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).mono_left
        Nat.hyperfilter_le_atTop
    have hmul : ∀ g h : G, Tendsto (fun n =>
        ‖matrixVector ((U n (g * h)).val - (U n g).val * (U n h).val)‖)
        (hyperfilter ℕ) (𝓝 0) := by
      intro g k
      have hh := hc.sqrt
      rw [Real.sqrt_zero] at hh
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
      filter_upwards [he' g, he' k] with i hg hk
      exact Real.le_sqrt_of_sq_le (hm i g hg k hk)
    let M : UnitaryModel G := ⟨d, U, hd, h₁, hmul⟩
    obtain ⟨i, hi, hj⟩ := ((M.eventually_uniform S hs Q hq hα hε hη).and
      (M.eventually_cornerFamily S hs Q hq hε)).exists
    exact (ht i hi).false hj.some
  · intro hH a ha F ε hε
    obtain ⟨M, hm, hm'⟩ := exists_cornerModel_for_pair hH S hs Q hq a ha
    obtain ⟨L⟩ := exists_cornerLift M
    obtain ⟨i, ht, hu, hv⟩ := L.finite_tests F hε
    unfold κ
    rw [← hm']
    rw [← hm]
    exact ⟨L.size i, L.unitary i, L.positive i, L.identity i, ht, hu, hv, L.scalar_gap i⟩

end B0191
