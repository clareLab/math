module

public import B0061.KroneckerPower

@[expose] public section

namespace B0139

open Finset B0061

section Polymatroid

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

structure IsPolymatroid (f : Finset κ → ℝ) (H : ℝ) : Prop where
  submodular : Submodular f
  monotone : Monotone f
  empty_eq : f ∅ = 0
  univ_eq : f univ = Fintype.card κ * H
  grad_le_one : ∀ x S, grad f x S ≤ 1

noncomputable def meanValue (f : Finset κ → ℝ) (s : ℝ) : ℝ :=
  bern s univ f / Fintype.card κ

noncomputable def meanGradient (f : Finset κ → ℝ) (s : ℝ) : ℝ :=
  (∑ x, bern s univ (grad f x)) / Fintype.card κ

noncomputable def meanGradientCubic (f : Finset κ → ℝ) (s : ℝ) : ℝ :=
  (∑ x, bern s univ fun S => grad f x S ^ 2 * (1 - grad f x S)) / Fintype.card κ

noncomputable def gradientVariance (f : Finset κ → ℝ) (s : ℝ) : ℝ :=
  (∑ x, bern s univ fun S => grad f x S ^ 2) / Fintype.card κ - meanGradient f s ^ 2

variable {f : Finset κ → ℝ} {H : ℝ}

theorem IsPolymatroid.grad_nonneg (hf : IsPolymatroid f H) (x : κ) (S : Finset κ) :
    0 ≤ grad f x S :=
  sub_nonneg.mpr (hf.monotone fun _ ha => mem_insert_of_mem (mem_of_mem_erase ha))

theorem continuous_meanValue (f : Finset κ → ℝ) : Continuous (meanValue f) :=
  (continuous_bern univ f).div_const _

theorem continuous_meanGradient (f : Finset κ → ℝ) : Continuous (meanGradient f) :=
  (continuous_finsetSum _ fun _ _ => continuous_bern univ _).div_const _

theorem continuous_meanGradientCubic (f : Finset κ → ℝ) : Continuous (meanGradientCubic f) :=
  (continuous_finsetSum _ fun _ _ => continuous_bern univ _).div_const _

theorem continuous_gradientVariance (f : Finset κ → ℝ) : Continuous (gradientVariance f) :=
  ((continuous_finsetSum _ fun _ _ => continuous_bern univ _).div_const _).sub
    ((continuous_meanGradient f).pow 2)

theorem hasDerivAt_meanValue (f : Finset κ → ℝ) (s : ℝ) :
    HasDerivAt (meanValue f) (meanGradient f s) s :=
  (hasDerivAt_bern univ f s).div_const _

theorem bern_grad_mem_Icc (hf : IsPolymatroid f H) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (x : κ) : bern s univ (grad f x) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨bern_nonneg hs0 hs1 fun S _ => hf.grad_nonneg x S,
    (bern_mono hs0 hs1 fun S _ => hf.grad_le_one x S).trans_eq (bern_const s univ 1)⟩

theorem meanGradient_mem_Icc (hf : IsPolymatroid f H) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    meanGradient f s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meanGradient
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => (bern_grad_mem_Icc hf hs0 hs1 x).1)
      (Nat.cast_nonneg _)
  · refine div_le_of_le_mul₀ (Nat.cast_nonneg _) zero_le_one ?_
    calc ∑ x, bern s univ (grad f x) ≤ ∑ _x : κ, (1 : ℝ) :=
          sum_le_sum fun x _ => (bern_grad_mem_Icc hf hs0 hs1 x).2
      _ = 1 * Fintype.card κ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem meanGradient_antitoneOn (hf : IsPolymatroid f H) :
    AntitoneOn (meanGradient f) (Set.Icc 0 1) := by
  intro s hs s' hs' hss'
  show (∑ x, bern s' univ (grad f x)) / Fintype.card κ ≤
    (∑ x, bern s univ (grad f x)) / Fintype.card κ
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
  exact bern_antitoneOn (Ω := univ) (φ := grad f x)
    (fun _ _ hSS' _ => hf.submodular.grad_antitone x hSS') hs hs' hss'

theorem meanValue_zero (hf : IsPolymatroid f H) : meanValue f 0 = 0 := by
  rw [meanValue, bern_zero, hf.empty_eq, zero_div]

theorem meanValue_one [Nonempty κ] (hf : IsPolymatroid f H) : meanValue f 1 = H := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [meanValue, bern_one, hf.univ_eq, mul_div_cancel_left₀ _ hn]

theorem meanValue_eq_integral (hf : IsPolymatroid f H) (s : ℝ) :
    meanValue f s = ∫ u in (0 : ℝ)..s, meanGradient f u := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_meanValue f u)
    ((continuous_meanGradient f).intervalIntegrable 0 s), meanValue_zero hf, sub_zero]

theorem integral_meanGradient [Nonempty κ] (hf : IsPolymatroid f H) :
    ∫ u in (0 : ℝ)..1, meanGradient f u = H := by
  rw [← meanValue_eq_integral hf, meanValue_one hf]

theorem cubic_le_four_div_twentySeven {z : ℝ} (hz0 : 0 ≤ z) :
    z ^ 2 * (1 - z) ≤ 4 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (z - 2 / 3)) (show 0 ≤ z + 1 / 3 by linarith)]

theorem meanGradientCubic_mem_Icc (hf : IsPolymatroid f H) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : meanGradientCubic f s ∈ Set.Icc (0 : ℝ) (4 / 27) := by
  have hz : ∀ x S, grad f x S ^ 2 * (1 - grad f x S) ∈ Set.Icc (0 : ℝ) (4 / 27) := fun x S =>
    ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hf.grad_le_one x S)),
      cubic_le_four_div_twentySeven (hf.grad_nonneg x S)⟩
  have hb : ∀ x, bern s univ (fun S => grad f x S ^ 2 * (1 - grad f x S)) ∈
      Set.Icc (0 : ℝ) (4 / 27) := fun x =>
    ⟨bern_nonneg hs0 hs1 fun S _ => (hz x S).1,
      (bern_mono hs0 hs1 fun S _ => (hz x S).2).trans_eq (bern_const s univ _)⟩
  unfold meanGradientCubic
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => (hb x).1) (Nat.cast_nonneg _)
  · refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
    calc ∑ x, bern s univ (fun S => grad f x S ^ 2 * (1 - grad f x S)) ≤
        ∑ _x : κ, (4 / 27 : ℝ) := sum_le_sum fun x _ => (hb x).2
      _ = 4 / 27 * Fintype.card κ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

theorem mul_one_sub_le_cubic {z ε : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hε : 0 < ε) :
    z * (1 - z) ≤ ε + z ^ 2 * (1 - z) / ε := by
  rw [← sub_nonneg]
  have e : ε + z ^ 2 * (1 - z) / ε - z * (1 - z) = ((1 - z) * z * (z - ε) + ε ^ 2) / ε := by
    field_simp
    ring
  rw [e]
  refine div_nonneg ?_ hε.le
  rcases le_total ε z with h | h
  · have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) hz0) (sub_nonneg.mpr h)
    positivity
  · nlinarith [mul_nonneg (sub_nonneg.mpr hz1) hz0, mul_nonneg hz0 (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hz1) hz0) (sub_nonneg.mpr h)]

theorem meanGradient_mul_one_sub_le [Nonempty κ] (hf : IsPolymatroid f H) {s ε : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hε : 0 < ε) :
    meanGradient f s * (1 - meanGradient f s) ≤
      ε + meanGradientCubic f s / ε + gradientVariance f s := by
  have hn : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : meanGradient f s * (1 - meanGradient f s) - gradientVariance f s =
      (∑ x, bern s univ fun S => grad f x S * (1 - grad f x S)) / Fintype.card κ := by
    unfold gradientVariance
    rw [show meanGradient f s * (1 - meanGradient f s) -
        ((∑ x, bern s univ fun S => grad f x S ^ 2) / Fintype.card κ - meanGradient f s ^ 2) =
        meanGradient f s - (∑ x, bern s univ fun S => grad f x S ^ 2) / Fintype.card κ by ring]
    unfold meanGradient
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← bern_sub]
    exact bern_congr fun S _ => by ring
  have h2 : (∑ x, bern s univ fun S => grad f x S * (1 - grad f x S)) ≤
      ∑ x, bern s univ fun S => ε + grad f x S ^ 2 * (1 - grad f x S) / ε :=
    sum_le_sum fun x _ => bern_mono hs0 hs1 fun S _ =>
      mul_one_sub_le_cubic (hf.grad_nonneg x S) (hf.grad_le_one x S) hε
  have h3x : ∀ x, bern s univ (fun S => ε + grad f x S ^ 2 * (1 - grad f x S) / ε) =
      ε + bern s univ (fun S => grad f x S ^ 2 * (1 - grad f x S)) / ε := fun x => by
    rw [bern_add, bern_const, bern_div_const]
  have h3 : (∑ x, bern s univ fun S => ε + grad f x S ^ 2 * (1 - grad f x S) / ε) /
      Fintype.card κ = ε + meanGradientCubic f s / ε := by
    rw [sum_congr rfl fun x _ => h3x x, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_div]
    unfold meanGradientCubic
    rw [add_div, mul_div_cancel_left₀ _ hn.ne', div_right_comm]
  have h4 := div_le_div_of_nonneg_right h2 hn.le
  rw [h3, ← h1] at h4
  linarith

end Polymatroid

section Step

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}

theorem meanValue_le_of_block {f : Finset κ → ℝ} {G : Finset (Fin d × κ) → ℝ}
    (hG : Submodular G) (hGf : ∀ S', G ((univ : Finset (Fin d)) ×ˢ S') = d * f S') (hd : 0 < d)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : meanValue f s ≤ meanValue G s := by
  have h := interpMean_mono (F := G) hG hs0 hs1 (empty_subset univ)
  rw [interpMean_empty, interpMean_univ] at h
  simp only [hGf] at h
  rw [bern_const_mul] at h
  unfold meanValue
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hκ | hκ
  · rw [hκ]
    simp
  · have hnR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hκ
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [div_le_div_iff₀ hnR (mul_pos hdR hnR)]
    nlinarith [mul_le_mul_of_nonneg_right h hnR.le]

theorem meanValue_block_sub_ge {f : Finset κ → ℝ}
    {G : Finset (Fin d × κ) → ℝ} (hG : Submodular G)
    (hGf : ∀ S', G ((univ : Finset (Fin d)) ×ˢ S') = d * f S') (hd : 0 < d) {c : ℝ}
    (hgain : ∀ s, 0 ≤ s → s ≤ 1 → ∀ y S'', y ∉ S'' →
      c * (s * (1 - s) ^ (d - 1)) * (grad f y S'' ^ 2 * (1 - grad f y S'')) ≤
        defect G s y ((univ : Finset (Fin d)) ×ˢ S''))
    {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ / d * (s * (1 - s) ^ (d - 1)) * c * meanGradientCubic f ((1 - δ) * s) -
        δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ)) ≤
      meanValue G s - meanValue f s := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hn | hn
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hn
    simp [meanGradientCubic, meanGradient, meanValue]
  have hnR : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr hn
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (Fintype.card κ : ℝ) ≠ 0 := hnR.ne'
  have hdn : (d : ℝ) * Fintype.card κ ≠ 0 := (mul_pos hdR hnR).ne'
  have hsm0 : 0 ≤ (1 - δ) * s := mul_nonneg (sub_nonneg.mpr hδ1) hs0
  have hsm1 : (1 - δ) * s ≤ 1 := by nlinarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = c * (s * (1 - s) ^ (d - 1)) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : κ → Finset κ → ℝ, ∀ x S, v x S = grad f x S ^ 2 * (1 - grad f x S) :=
    ⟨fun x S => grad f x S ^ 2 * (1 - grad f x S), fun _ _ => rfl⟩
  have hvx : ∀ x, v x = fun S => grad f x S ^ 2 * (1 - grad f x S) := fun x => funext (hv x)
  have hzig : ∀ (x' : κ) (S : Finset κ), grad f x' (S.erase x') = grad f x' S :=
    fun x' S => grad_erase _ _ _
  have hjump : ∀ (x' : κ) (S'' : Finset κ), x' ∉ S'' →
      jump G x' ((univ : Finset (Fin d)) ×ˢ S'') = d * grad f x' S'' := fun x' S'' hx => by
    have e : (univ : Finset (Fin d)) ×ˢ S'' ∪ (univ : Finset (Fin d)) ×ˢ {x'} =
        (univ : Finset (Fin d)) ×ˢ insert x' S'' := by
      rw [← product_union, union_comm, ← insert_eq]
    unfold jump
    rw [e, hGf, hGf, grad, erase_eq_of_notMem hx]
    ring
  have hterm : ∀ x' : κ,
      w * bern ((1 - δ) * s) univ (v x') - d * bern ((1 - δ) * s) univ (grad f x') +
          d * bern ((1 - δ) * s + δ) univ (grad f x') ≤
        bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
            defect G s x' ((univ : Finset (Fin d)) ×ˢ S'') -
              jump G x' ((univ : Finset (Fin d)) ×ˢ S'')) +
          bern ((1 - δ) * s + δ) (univ.erase x')
            (fun S'' => jump G x' ((univ : Finset (Fin d)) ×ˢ S'')) := by
    intro x'
    have hx' : x' ∈ (univ : Finset κ) := mem_univ x'
    have hout : ∀ S'' ⊆ univ.erase x', x' ∉ S'' :=
      fun S'' hS h => notMem_erase x' univ (hS h)
    have hm1 : bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          w * v x' S'' - d * grad f x' S'') ≤
        bern ((1 - δ) * s) (univ.erase x') (fun S'' =>
          defect G s x' ((univ : Finset (Fin d)) ×ˢ S'') -
            jump G x' ((univ : Finset (Fin d)) ×ˢ S'')) :=
      bern_mono hsm0 hsm1 fun S'' hS => by
        rw [hjump x' S'' (hout S'' hS)]
        have hg := hgain s hs0 hs1 x' S'' (hout S'' hS)
        rw [← hw, ← hv] at hg
        linarith
    have hm2 : bern ((1 - δ) * s + δ) (univ.erase x')
          (fun S'' => jump G x' ((univ : Finset (Fin d)) ×ˢ S'')) =
        bern ((1 - δ) * s + δ) (univ.erase x') (fun S'' => d * grad f x' S'') :=
      bern_congr fun S'' hS => hjump x' S'' (hout S'' hS)
    have hm3 : bern ((1 - δ) * s) (univ.erase x') (fun S'' => w * v x' S'' - d * grad f x' S'') =
        w * bern ((1 - δ) * s) univ (v x') - d * bern ((1 - δ) * s) univ (grad f x') := by
      rw [← (bern_of_erase_eq hx' (φ := fun S'' => w * v x' S'' - d * grad f x' S'')
          (fun S => by simp only [hv, hzig]) _).1, bern_sub, bern_const_mul, bern_const_mul]
    have hm4 : bern ((1 - δ) * s + δ) (univ.erase x') (fun S'' => d * grad f x' S'') =
        d * bern ((1 - δ) * s + δ) univ (grad f x') := by
      rw [← (bern_of_erase_eq hx' (φ := fun S'' => (d : ℝ) * grad f x' S'')
        (fun S => by simp only [hzig]) _).1, bern_const_mul]
    rw [hm2, hm4]
    rw [hm3] at hm1
    linarith
  have hsum := sum_le_sum fun x' (_ : x' ∈ (univ : Finset κ)) => hterm x'
  have hvv : ∑ x' : κ, bern ((1 - δ) * s) univ (v x') =
      Fintype.card κ * meanGradientCubic f ((1 - δ) * s) := by
    unfold meanGradientCubic
    simp only [hvx]
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have hbm : ∑ x' : κ, bern ((1 - δ) * s) univ (grad f x') =
      Fintype.card κ * meanGradient f ((1 - δ) * s) := by
    unfold meanGradient
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have hbp : ∑ x' : κ, bern ((1 - δ) * s + δ) univ (grad f x') =
      Fintype.card κ * meanGradient f ((1 - δ) * s + δ) := by
    unfold meanGradient
    rw [mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have h5 : ∑ x' : κ, (w * bern ((1 - δ) * s) univ (v x') -
        d * bern ((1 - δ) * s) univ (grad f x') + d * bern ((1 - δ) * s + δ) univ (grad f x')) =
      Fintype.card κ * (w * meanGradientCubic f ((1 - δ) * s) -
        d * meanGradient f ((1 - δ) * s) + d * meanGradient f ((1 - δ) * s + δ)) := by
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hvv, hbm, hbp]
    ring
  have hsg := defect_sum_le (F := G) hG hs0 hs1 hδ0 hδ1
  have hRA : bern s univ G = d * Fintype.card κ * meanValue G s := by
    unfold meanValue
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      mul_comm ((d : ℝ) * Fintype.card κ), div_mul_cancel₀ _ hdn]
  have hRQ : bern s univ (fun S' => G ((univ : Finset (Fin d)) ×ˢ S')) =
      d * Fintype.card κ * meanValue f s := by
    simp only [hGf]
    rw [bern_const_mul]
    unfold meanValue
    rw [mul_assoc, mul_comm (Fintype.card κ : ℝ), div_mul_cancel₀ _ hn']
  have key : δ * (Fintype.card κ * (w * meanGradientCubic f ((1 - δ) * s) -
        d * meanGradient f ((1 - δ) * s) + d * meanGradient f ((1 - δ) * s + δ))) ≤
      d * Fintype.card κ * meanValue G s - d * Fintype.card κ * meanValue f s := by
    rw [← h5, ← hRA, ← hRQ]
    exact (mul_le_mul_of_nonneg_left hsum hδ0).trans hsg
  have hdd : δ / (d : ℝ) * d = δ := div_mul_cancel₀ δ hdR.ne'
  have hfinal : (δ / d * (s * (1 - s) ^ (d - 1)) * c * meanGradientCubic f ((1 - δ) * s) -
        δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ))) *
          (d * Fintype.card κ) ≤
      (meanValue G s - meanValue f s) * (d * Fintype.card κ) := by
    calc (δ / d * (s * (1 - s) ^ (d - 1)) * c * meanGradientCubic f ((1 - δ) * s) -
          δ * (meanGradient f ((1 - δ) * s) - meanGradient f ((1 - δ) * s + δ))) *
            (d * Fintype.card κ)
        = δ / d * d * (Fintype.card κ * (w * meanGradientCubic f ((1 - δ) * s))) -
            δ * (Fintype.card κ * (d * meanGradient f ((1 - δ) * s) - d * meanGradient f
                ((1 - δ) * s + δ))) := by
          rw [hw]
          ring
      _ = δ * (Fintype.card κ * (w * meanGradientCubic f ((1 - δ) * s) -
            d * meanGradient f ((1 - δ) * s) + d * meanGradient f ((1 - δ) * s + δ))) := by
          rw [hdd]
          ring
      _ ≤ d * Fintype.card κ * meanValue G s - d * Fintype.card κ * meanValue f s := key
      _ = (meanValue G s - meanValue f s) * (d * Fintype.card κ) := by ring
  exact le_of_mul_le_mul_right hfinal (mul_pos hdR hnR)

end Step

end B0139
