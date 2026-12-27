module

public import B0165.Spectral.Interpolation
public import B0165.Information.Uniform
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

theorem sum_rpow_two_thirds_le {ι : Type} [Fintype ι] (s : ι → ℝ) (hs : ∀ x, 0 ≤ s x)
    (hs1 : ∑ x, s x = 1) : ∑ x, s x ^ (2 / 3 : ℝ) ≤ (Fintype.card ι : ℝ) ^ (1 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    simp at hs1
  · set m : ℝ := (Fintype.card ι : ℝ) with hmdef
    have hm : 0 < m := by rw [hmdef]; exact_mod_cast hpos
    have key : ∀ x, s x ^ (2 / 3 : ℝ) * (1 / m) ^ (1 / 3 : ℝ) ≤
        2 / 3 * s x + 1 / 3 * (1 / m) := fun x =>
      geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) (hs x) (by positivity)
        (by norm_num)
    have hsum := sum_le_sum fun x (_ : x ∈ univ) => key x
    rw [← sum_mul, sum_add_distrib, ← mul_sum, hs1, sum_const, card_univ, nsmul_eq_mul,
      ← hmdef] at hsum
    have hpow : (1 / m) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) = 1 := by
      rw [← mul_rpow (by positivity) hm.le, one_div_mul_cancel hm.ne', one_rpow]
    have h1 : (∑ x, s x ^ (2 / 3 : ℝ)) * (1 / m) ^ (1 / 3 : ℝ) ≤ 1 := by
      have : m * (1 / 3 * (1 / m)) = 1 / 3 := by field_simp
      linarith
    calc ∑ x, s x ^ (2 / 3 : ℝ)
        = (∑ x, s x ^ (2 / 3 : ℝ)) * (1 / m) ^ (1 / 3 : ℝ) * m ^ (1 / 3 : ℝ) := by
          rw [mul_assoc, hpow, mul_one]
      _ ≤ 1 * m ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = m ^ (1 / 3 : ℝ) := one_mul _

variable {L R : Type} [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}

def shapeBound (E : L → R → Prop) (d₂ : ℕ) : ℝ :=
  d₂ / Fintype.card L * (Fintype.card L : ℝ) ^ (1 / 3 : ℝ) * (Fintype.card R : ℝ) ^ (1 / 3 : ℝ) +
    singularValue E 1 ^ (2 / 3 : ℝ)

theorem sum_biadjacency_rpow_le (hb : IsBiregular E d₁ d₂) (s : L → ℝ) (t : R → ℝ)
    (hs : ∀ x, 0 ≤ s x) (hs1 : ∑ x, s x = 1) (ht : ∀ y, 0 ≤ t y) (ht1 : ∑ y, t y = 1) :
    ∑ x, ∑ y, biadjacency E x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ) ≤ shapeBound E d₂ := by
  have h1 := abs_centered_rpow_le hb s t hs hs1 ht ht1
  have e : ∀ x y, biadjacency E x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ) =
      centered E d₂ x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ) +
        d₂ / Fintype.card L * (s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ)) := by
    intro x y
    unfold centered
    ring
  have e2 : ∑ x, ∑ y, (d₂ : ℝ) / Fintype.card L * (s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ)) =
      d₂ / Fintype.card L * ((∑ x, s x ^ (2 / 3 : ℝ)) * ∑ y, t y ^ (2 / 3 : ℝ)) := by
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
  simp only [e, sum_add_distrib]
  rw [e2]
  have hS := sum_rpow_two_thirds_le s hs hs1
  have hT := sum_rpow_two_thirds_le t ht ht1
  have hc : 0 ≤ (d₂ : ℝ) / Fintype.card L := by positivity
  have h2 : (d₂ : ℝ) / Fintype.card L * ((∑ x, s x ^ (2 / 3 : ℝ)) * ∑ y, t y ^ (2 / 3 : ℝ)) ≤
      d₂ / Fintype.card L * ((Fintype.card L : ℝ) ^ (1 / 3 : ℝ) *
        (Fintype.card R : ℝ) ^ (1 / 3 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hS hT (sum_nonneg fun y _ => rpow_nonneg (ht y) _)
      (by positivity)) hc
  unfold shapeBound
  have := le_abs_self (∑ x, ∑ y, centered E d₂ x y * s x ^ (2 / 3 : ℝ) * t y ^ (2 / 3 : ℝ))
  nlinarith

theorem shapeBound_pos [Nonempty L] [Nonempty R] (hd : 0 < d₂) :
    0 < shapeBound E d₂ := by
  unfold shapeBound
  have h1 : 0 ≤ singularValue E 1 ^ (2 / 3 : ℝ) :=
    rpow_nonneg ((gramMap E).singularValues_nonneg 1) _
  have h2 : (0 : ℝ) < d₂ := by exact_mod_cast hd
  have hL : (0 : ℝ) < Fintype.card L := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h3 : 0 < (d₂ : ℝ) / Fintype.card L * (Fintype.card L : ℝ) ^ (1 / 3 : ℝ) *
      (Fintype.card R : ℝ) ^ (1 / 3 : ℝ) :=
    mul_pos (mul_pos (div_pos h2 hL) (rpow_pos_of_pos hL _)) (rpow_pos_of_pos hR _)
  linarith

variable {Ω S : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R}

omit [Fintype R] in
theorem sum_law_fst_pair (μ : Ω → ℝ) (X : Ω → L) (W : Ω → S) (w : S) :
    ∑ x, law μ (fun ω => (X ω, W ω)) (x, w) = law μ W w := by
  unfold law
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun ω => W ω = w) (t := univ) (g := X)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  tauto

theorem third_shape_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ)
    (hsupp : ∀ ω, 0 < μ ω → E (X ω) (Y ω)) (W : Ω → S) :
    entropy μ (fun ω => (X ω, Y ω, W ω)) + entropy μ W / 3 -
        2 / 3 * entropy μ (fun ω => (X ω, W ω)) - 2 / 3 * entropy μ (fun ω => (Y ω, W ω)) ≤
      log (shapeBound E d₂) := by
  set a : Ω → ℝ := fun ω => law μ (fun ω => (X ω, W ω)) (X ω, W ω) with ha
  set b : Ω → ℝ := fun ω => law μ (fun ω => (Y ω, W ω)) (Y ω, W ω) with hbb
  set c : Ω → ℝ := fun ω => law μ (fun ω => (X ω, Y ω, W ω)) (X ω, Y ω, W ω) with hc
  set p : Ω → ℝ := fun ω => law μ W (W ω) with hp
  set Q : Ω → ℝ := fun ω => a ω ^ (2 / 3 : ℝ) * b ω ^ (2 / 3 : ℝ) / (c ω * p ω ^ (1 / 3 : ℝ))
    with hQ
  have hpos : ∀ ω, 0 < μ ω → 0 < a ω ∧ 0 < b ω ∧ 0 < c ω ∧ 0 < p ω := fun ω h =>
    ⟨law_pos hμ.1 _ h, law_pos hμ.1 _ h, law_pos hμ.1 _ h, law_pos hμ.1 _ h⟩
  have e : entropy μ (fun ω => (X ω, Y ω, W ω)) + entropy μ W / 3 -
      2 / 3 * entropy μ (fun ω => (X ω, W ω)) - 2 / 3 * entropy μ (fun ω => (Y ω, W ω)) =
      ∑ ω, μ ω * log (Q ω) := by
    rw [entropy_eq hμ.1, entropy_eq hμ.1, entropy_eq hμ.1, entropy_eq hμ.1, sum_div, mul_sum,
      mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · obtain ⟨h1, h2, h3, h4⟩ := hpos ω h0
      change μ ω * -log (c ω) + μ ω * -log (p ω) / 3 - 2 / 3 * (μ ω * -log (a ω)) -
        2 / 3 * (μ ω * -log (b ω)) = μ ω * log (Q ω)
      rw [hQ]
      simp only
      rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul h3.ne' (by positivity), log_rpow h1, log_rpow h2, log_rpow h4]
      ring
  rw [e]
  have hG : ∑ ω, μ ω * Q ω = ∑ v ∈ supportImage μ (fun ω => (X ω, Y ω, W ω)),
      law μ (fun ω => (X ω, W ω)) (v.1, v.2.2) ^ (2 / 3 : ℝ) *
        law μ (fun ω => (Y ω, W ω)) (v.2.1, v.2.2) ^ (2 / 3 : ℝ) /
          law μ W v.2.2 ^ (1 / 3 : ℝ) := by
    rw [← sum_mul_div_law hμ.1 (fun ω => (X ω, Y ω, W ω))]
    refine sum_congr rfl fun ω _ => ?_
    rw [hQ]
    simp only
    rw [div_div, mul_comm (c ω)]
  have hsub : ∑ v ∈ supportImage μ (fun ω => (X ω, Y ω, W ω)),
      law μ (fun ω => (X ω, W ω)) (v.1, v.2.2) ^ (2 / 3 : ℝ) *
        law μ (fun ω => (Y ω, W ω)) (v.2.1, v.2.2) ^ (2 / 3 : ℝ) /
          law μ W v.2.2 ^ (1 / 3 : ℝ) ≤
      ∑ w ∈ supportImage μ W, ∑ x, ∑ y, biadjacency E x y *
        (law μ (fun ω => (X ω, W ω)) (x, w) ^ (2 / 3 : ℝ) *
          law μ (fun ω => (Y ω, W ω)) (y, w) ^ (2 / 3 : ℝ) / law μ W w ^ (1 / 3 : ℝ)) := by
    have hrhs : ∑ w ∈ supportImage μ W, ∑ x, ∑ y, biadjacency E x y *
        (law μ (fun ω => (X ω, W ω)) (x, w) ^ (2 / 3 : ℝ) *
          law μ (fun ω => (Y ω, W ω)) (y, w) ^ (2 / 3 : ℝ) / law μ W w ^ (1 / 3 : ℝ)) =
        ∑ v ∈ (univ : Finset L) ×ˢ ((univ : Finset R) ×ˢ supportImage μ W),
          biadjacency E v.1 v.2.1 *
            (law μ (fun ω => (X ω, W ω)) (v.1, v.2.2) ^ (2 / 3 : ℝ) *
              law μ (fun ω => (Y ω, W ω)) (v.2.1, v.2.2) ^ (2 / 3 : ℝ) /
                law μ W v.2.2 ^ (1 / 3 : ℝ)) := by
      rw [sum_product, sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_product, sum_comm]
    rw [hrhs]
    calc _ = ∑ v ∈ supportImage μ (fun ω => (X ω, Y ω, W ω)), biadjacency E v.1 v.2.1 *
            (law μ (fun ω => (X ω, W ω)) (v.1, v.2.2) ^ (2 / 3 : ℝ) *
              law μ (fun ω => (Y ω, W ω)) (v.2.1, v.2.2) ^ (2 / 3 : ℝ) /
                law μ W v.2.2 ^ (1 / 3 : ℝ)) := by
          refine sum_congr rfl fun v hv => ?_
          obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hv
          rw [biadjacency_apply, ite_eq_left (hsupp ω hω), one_mul]
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ =>
            mul_nonneg (biadjacency_nonneg E _ _) (div_nonneg (mul_nonneg
              (rpow_nonneg (law_nonneg hμ.1 _ _) _) (rpow_nonneg (law_nonneg hμ.1 _ _) _))
              (rpow_nonneg (law_nonneg hμ.1 _ _) _))
          intro v hv
          obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hv
          simp only [mem_product, mem_univ, true_and]
          exact mem_supportImage.2 ⟨ω, hω, rfl⟩
  have hfactor : ∀ w ∈ supportImage μ W, ∑ x, ∑ y, biadjacency E x y *
      (law μ (fun ω => (X ω, W ω)) (x, w) ^ (2 / 3 : ℝ) *
        law μ (fun ω => (Y ω, W ω)) (y, w) ^ (2 / 3 : ℝ) / law μ W w ^ (1 / 3 : ℝ)) ≤
      law μ W w * shapeBound E d₂ := by
    intro w hw
    have hpw := law_pos_of_mem hμ.1 hw
    have hsx : ∀ x, 0 ≤ law μ (fun ω => (X ω, W ω)) (x, w) / law μ W w := fun x =>
      div_nonneg (law_nonneg hμ.1 _ _) hpw.le
    have hty : ∀ y, 0 ≤ law μ (fun ω => (Y ω, W ω)) (y, w) / law μ W w := fun y =>
      div_nonneg (law_nonneg hμ.1 _ _) hpw.le
    have hsx1 : ∑ x, law μ (fun ω => (X ω, W ω)) (x, w) / law μ W w = 1 := by
      rw [← sum_div, sum_law_fst_pair, div_self hpw.ne']
    have hty1 : ∑ y, law μ (fun ω => (Y ω, W ω)) (y, w) / law μ W w = 1 := by
      rw [← sum_div, sum_law_fst_pair, div_self hpw.ne']
    have h := sum_biadjacency_rpow_le hb _ _ hsx hsx1 hty hty1
    have hpp : law μ W w ^ (2 / 3 : ℝ) * law μ W w ^ (2 / 3 : ℝ) =
        law μ W w * law μ W w ^ (1 / 3 : ℝ) := by
      rw [← rpow_add hpw, show (2 / 3 : ℝ) + 2 / 3 = 1 + 1 / 3 by norm_num, rpow_add hpw,
        rpow_one]
    have hp13 : 0 < law μ W w ^ (1 / 3 : ℝ) := rpow_pos_of_pos hpw _
    have hp23 : 0 < law μ W w ^ (2 / 3 : ℝ) := rpow_pos_of_pos hpw _
    calc ∑ x, ∑ y, biadjacency E x y *
          (law μ (fun ω => (X ω, W ω)) (x, w) ^ (2 / 3 : ℝ) *
            law μ (fun ω => (Y ω, W ω)) (y, w) ^ (2 / 3 : ℝ) / law μ W w ^ (1 / 3 : ℝ))
        = law μ W w * ∑ x, ∑ y, biadjacency E x y *
            (law μ (fun ω => (X ω, W ω)) (x, w) / law μ W w) ^ (2 / 3 : ℝ) *
            (law μ (fun ω => (Y ω, W ω)) (y, w) / law μ W w) ^ (2 / 3 : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [div_rpow (law_nonneg hμ.1 _ _) hpw.le, div_rpow (law_nonneg hμ.1 _ _) hpw.le]
          field_simp
          rw [sq, hpp]
          ring
      _ ≤ law μ W w * shapeBound E d₂ := mul_le_mul_of_nonneg_left h hpw.le
  have hfin : ∑ ω, μ ω * Q ω ≤ shapeBound E d₂ := by
    rw [hG]
    refine hsub.trans ((sum_le_sum hfactor).trans (le_of_eq ?_))
    rw [← sum_mul, sum_law hμ, one_mul]
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < μ ω := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have : ∑ ω, μ ω ≤ 0 := sum_nonpos fun ω _ => hcon ω
    linarith [hμ.2]
  have hQpos : ∀ ω, 0 < μ ω → 0 < Q ω := by
    intro ω h
    obtain ⟨h1, h2, h3, h4⟩ := hpos ω h
    rw [hQ]
    positivity
  have hsumpos : 0 < ∑ ω, μ ω * Q ω := by
    refine lt_of_lt_of_le (mul_pos hω₀ (hQpos ω₀ hω₀)) ?_
    exact single_le_sum (f := fun ω => μ ω * Q ω) (fun ω _ =>
      mul_nonneg_of_pos_imp hμ.1 (fun ω h => (hQpos ω h).le) ω) (mem_univ ω₀)
  exact (sum_mul_log_le_log hμ Q hQpos).trans (log_le_log hsumpos hfin)

end

end B0165
