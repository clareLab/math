module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace B0060

open scoped ENNReal InnerProductSpace

variable {J : Type*}

theorem sum_norm_comp_le {g : J → J} (hg : Function.Injective g) (η : lp (fun _ : J => ℂ) 2)
    (s : Finset J) :
    ∑ i ∈ s, ‖η (g i)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖η‖ ^ (2 : ℝ≥0∞).toReal :=
  calc ∑ i ∈ s, ‖η (g i)‖ ^ (2 : ℝ≥0∞).toReal =
        ∑ j ∈ s.map ⟨g, hg⟩, ‖η j‖ ^ (2 : ℝ≥0∞).toReal :=
        (Finset.sum_map s ⟨g, hg⟩ fun j => ‖η j‖ ^ (2 : ℝ≥0∞).toReal).symm
    _ ≤ ‖η‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) η _

noncomputable def pullbackL (g : J → J) (hg : Function.Injective g) :
    lp (fun _ : J => ℂ) 2 →ₗ[ℂ] lp (fun _ : J => ℂ) 2 where
  toFun η := ⟨fun n => η (g n), memℓp_gen' (sum_norm_comp_le hg η)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pullback (g : J → J) (hg : Function.Injective g) :
    lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2 :=
  (pullbackL g hg).mkContinuous 1 fun η => by
    rw [one_mul]
    exact lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _) (sum_norm_comp_le hg η)

theorem pullback_apply (g : J → J) (hg : Function.Injective g) (η : lp (fun _ : J => ℂ) 2)
    (n : J) : pullback g hg η n = η (g n) := rfl

theorem star_pullback_apply (g : J → J) (hg : Function.Injective g)
    (ξ : lp (fun _ : J => ℂ) 2) (n : J) : (star (pullback g hg) ξ) (g n) = ξ n := by
  classical
  have h1 : pullback g hg (lp.single 2 (g n) (1 : ℂ)) = lp.single 2 n 1 := by
    refine lp.ext (funext fun m => ?_)
    rw [pullback_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply,
      hg.eq_iff]
  have h2 := ContinuousLinearMap.adjoint_inner_right (pullback g hg)
    (lp.single 2 (g n) (1 : ℂ)) ξ
  rw [h1, lp.inner_single_left, lp.inner_single_left,
    ← ContinuousLinearMap.star_eq_adjoint] at h2
  simpa using h2

theorem star_pullback_apply_of_ne (g : J → J) (hg : Function.Injective g)
    (ξ : lp (fun _ : J => ℂ) 2) (j : J) (hj : ∀ n, g n ≠ j) :
    (star (pullback g hg) ξ) j = 0 := by
  classical
  have h1 : pullback g hg (lp.single 2 j (1 : ℂ)) = 0 := by
    refine lp.ext (funext fun m => ?_)
    rw [pullback_apply, lp.single_apply, Pi.single_eq_of_ne (hj m)]
    rfl
  have h2 := ContinuousLinearMap.adjoint_inner_right (pullback g hg) (lp.single 2 j (1 : ℂ)) ξ
  rw [h1, inner_zero_left, lp.inner_single_left, ← ContinuousLinearMap.star_eq_adjoint] at h2
  simpa using h2

variable (e : J ⊕ J ≃ J)

def cuntzMap (a : Bool) : J → J := fun n => e (cond a (Sum.inr n) (Sum.inl n))

theorem cuntzMap_injective (a : Bool) : Function.Injective (cuntzMap e a) := by
  intro n m h
  cases a
  · exact Sum.inl_injective (e.injective h)
  · exact Sum.inr_injective (e.injective h)

theorem cuntzMap_ne (n m : J) : cuntzMap e true n ≠ cuntzMap e false m := fun h => by
  have h' := e.injective h
  cases h'

noncomputable def cuntzT (a : Bool) : lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2 :=
  pullback (cuntzMap e a) (cuntzMap_injective e a)

theorem cuntzT_mul_star (a : Bool) : cuntzT e a * star (cuntzT e a) = 1 := by
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => ?_)
  show (star (pullback (cuntzMap e a) (cuntzMap_injective e a)) ξ) (cuntzMap e a n) = ξ n
  exact star_pullback_apply _ _ ξ n

theorem cuntzT_mul_star_true : cuntzT e false * star (cuntzT e true) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => ?_)
  show (star (pullback (cuntzMap e true) (cuntzMap_injective e true)) ξ) (cuntzMap e false n) =
    0
  exact star_pullback_apply_of_ne _ _ ξ _ fun m => cuntzMap_ne e m n

theorem cuntzT_mul_star_false : cuntzT e true * star (cuntzT e false) = 0 := by
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun n => ?_)
  show (star (pullback (cuntzMap e false) (cuntzMap_injective e false)) ξ) (cuntzMap e true n) =
    0
  exact star_pullback_apply_of_ne _ _ ξ _ fun m => (cuntzMap_ne e n m).symm

theorem cuntzT_sum :
    star (cuntzT e false) * cuntzT e false + star (cuntzT e true) * cuntzT e true = 1 := by
  refine ContinuousLinearMap.ext fun ξ => lp.ext (funext fun j => ?_)
  show (star (cuntzT e false) (cuntzT e false ξ)) j +
    (star (cuntzT e true) (cuntzT e true ξ)) j = ξ j
  obtain ⟨s, rfl⟩ := e.surjective j
  cases s with
  | inl n =>
    have h0 : (star (cuntzT e false) (cuntzT e false ξ)) (cuntzMap e false n) =
        (cuntzT e false ξ) n := star_pullback_apply _ _ _ n
    have h1 : (star (cuntzT e true) (cuntzT e true ξ)) (cuntzMap e false n) = 0 :=
      star_pullback_apply_of_ne _ _ _ _ fun m => cuntzMap_ne e m n
    calc _ = (cuntzT e false ξ) n + 0 := congrArg₂ (· + ·) h0 h1
      _ = ξ (e (Sum.inl n)) := add_zero _
  | inr n =>
    have h0 : (star (cuntzT e false) (cuntzT e false ξ)) (cuntzMap e true n) = 0 :=
      star_pullback_apply_of_ne _ _ _ _ fun m => (cuntzMap_ne e n m).symm
    have h1 : (star (cuntzT e true) (cuntzT e true ξ)) (cuntzMap e true n) =
        (cuntzT e true ξ) n := star_pullback_apply _ _ _ n
    calc _ = 0 + (cuntzT e true ξ) n := congrArg₂ (· + ·) h0 h1
      _ = ξ (e (Sum.inr n)) := zero_add _

end B0060
