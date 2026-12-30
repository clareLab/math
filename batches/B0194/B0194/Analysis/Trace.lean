module

public import B0194.Analysis.Translation

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct ComplexConjugate

theorem inner_single_one_left {α : Type*} {inst : DecidableEq α} (p : α) (u : L2 α) :
    ⟪lp.single 2 p (1 : ℂ), u⟫_ℂ = (u : α → ℂ) p := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem hasSum_apply_single {β : Type*} {inst : DecidableEq β} (x : L2 β) (φ : L2 β →L[ℂ] ℂ) :
    HasSum (fun q => (x : β → ℂ) q * φ (lp.single 2 q 1)) (φ x) := by
  have h := φ.hasSum (lp.hasSum_single (p := 2) (by simp) x)
  have hq : ∀ q, φ (lp.single 2 q ((x : β → ℂ) q)) = (x : β → ℂ) q * φ (lp.single 2 q 1) := by
    intro q
    rw [← smul_eq_mul, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]
  simpa only [hq] using h

variable {ι κ G : Type*} [Group G]

theorem apply_single_translate {inst : DecidableEq (κ × G)} {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) (i : ι) (j : κ) (g : G) :
    (T (lp.single 2 (j, g) 1) : ι × G → ℂ) (i, 1) =
      (T (lp.single 2 (j, 1) 1) : ι × G → ℂ) (i, g⁻¹) := by
  have h1 : lp.single 2 (j, g) (1 : ℂ) = rightTranslate g⁻¹ (lp.single 2 (j, (1 : G)) 1) := by
    rw [rightTranslate_single, inv_inv, one_mul]
  rw [h1, hT, rightTranslate_apply, one_mul]

theorem apply_translate_single {inst : DecidableEq (κ × G)} {T : L2 (κ × G) →L[ℂ] L2 (ι × G)}
    (hT : CommutesWithRightTranslations T) (i : ι) (j : κ) (g : G) :
    (T (lp.single 2 (j, 1) 1) : ι × G → ℂ) (i, g) =
      (T (lp.single 2 (j, g⁻¹) 1) : ι × G → ℂ) (i, 1) := by
  have h1 : lp.single 2 (j, g⁻¹) (1 : ℂ) = rightTranslate g (lp.single 2 (j, (1 : G)) 1) := by
    rw [rightTranslate_single, one_mul]
  rw [h1, hT, rightTranslate_apply, one_mul]

theorem sum_inner_single_comp [Fintype ι] [Fintype κ] {inst : DecidableEq (ι × G)}
    {inst' : DecidableEq (κ × G)} (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (Y : L2 (ι × G) →L[ℂ] L2 (κ × G)) (hT : CommutesWithRightTranslations T)
    (hY : CommutesWithRightTranslations Y) :
    ∑ i : ι, ⟪lp.single 2 (i, (1 : G)) (1 : ℂ), T (Y (lp.single 2 (i, 1) 1))⟫_ℂ =
      ∑ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ), Y (T (lp.single 2 (j, 1) 1))⟫_ℂ := by
  let F : ι → κ → G → ℂ := fun i j g =>
    (Y (lp.single 2 (i, g) 1) : κ × G → ℂ) (j, 1) *
      (T (lp.single 2 (j, 1) 1) : ι × G → ℂ) (i, g)
  have hL : ∀ i : ι, HasSum (fun q : κ × G => F i q.1 q.2)
      ⟪lp.single 2 (i, (1 : G)) (1 : ℂ), T (Y (lp.single 2 (i, 1) 1))⟫_ℂ := by
    intro i
    have h := hasSum_apply_single (inst := inst') (Y (lp.single 2 (i, (1 : G)) 1))
      ((innerSL ℂ (lp.single 2 (i, (1 : G)) (1 : ℂ))).comp T)
    have h2 : HasSum (fun q : κ × G => F i q.1 q.2⁻¹)
        ⟪lp.single 2 (i, (1 : G)) (1 : ℂ), T (Y (lp.single 2 (i, 1) 1))⟫_ℂ := by
      convert h using 1
      · funext q
        obtain ⟨j, g⟩ := q
        simp only [F, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_single_one_left]
        rw [apply_single_translate hT, apply_translate_single hY]
      · simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (Equiv.hasSum_iff (f := fun q : κ × G => F i q.1 q.2)
      ((Equiv.refl κ).prodCongr (Equiv.inv G))).1 h2
  have hR : ∀ j : κ, HasSum (fun p : ι × G => F p.1 j p.2)
      ⟪lp.single 2 (j, (1 : G)) (1 : ℂ), Y (T (lp.single 2 (j, 1) 1))⟫_ℂ := by
    intro j
    have h := hasSum_apply_single (inst := inst) (T (lp.single 2 (j, (1 : G)) 1))
      ((innerSL ℂ (lp.single 2 (j, (1 : G)) (1 : ℂ))).comp Y)
    convert h using 1
    · funext p
      obtain ⟨i, g⟩ := p
      simp only [F, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_single_one_left]
      exact mul_comm _ _
    · simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hL' : ∀ i : ι, ⟪lp.single 2 (i, (1 : G)) (1 : ℂ), T (Y (lp.single 2 (i, 1) 1))⟫_ℂ =
      ∑ j, ∑' g, F i j g := by
    intro i
    rw [← (hL i).tsum_eq, (hL i).summable.tsum_prod' fun j => (hL i).summable.prod_factor j,
      tsum_fintype]
  have hR' : ∀ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ), Y (T (lp.single 2 (j, 1) 1))⟫_ℂ =
      ∑ i, ∑' g, F i j g := by
    intro j
    rw [← (hR j).tsum_eq, (hR j).summable.tsum_prod' fun i => (hR j).summable.prod_factor i,
      tsum_fintype]
  rw [Finset.sum_congr rfl fun i _ => hL' i, Finset.sum_congr rfl fun j _ => hR' j,
    Finset.sum_comm]

end B0194
