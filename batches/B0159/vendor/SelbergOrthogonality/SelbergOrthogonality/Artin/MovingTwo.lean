module

public import SelbergOrthogonality.Artin.MovingProfile

@[expose] public section

noncomputable section

open Real Set

namespace Selberg.Artin.Profile

section gap

variable {Φ Φ' : ℝ → ℝ} {m κ T : ℝ}

lemma gap_ratio (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t) (hT : 1 < T)
    (hsp : ∀ t ∈ Icc (T / 4) (4 * T), (m / 2 - κ) * log T ≤ Φ' t ∧ Φ' t ≤ (m / 2 + κ) * log T)
    {u w : ℝ} (hu : u ∈ Icc (T / 4) (4 * T)) (hw : w ∈ Icc (T / 4) (4 * T)) (hne : u ≠ w) :
    ∃ q, m / 2 - κ ≤ q ∧ q ≤ m / 2 + κ ∧ Φ w - Φ u = q * log T * (w - u) := by
  have hL : 0 < log T := log_pos hT
  have key : ∀ a b : ℝ, a ∈ Icc (T / 4) (4 * T) → b ∈ Icc (T / 4) (4 * T) → a < b →
      ∃ q, m / 2 - κ ≤ q ∧ q ≤ m / 2 + κ ∧ Φ b - Φ a = q * log T * (b - a) := by
    intro a b ha hb hab
    obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope Φ Φ' hab
      (fun t _ => (hΦ t).continuousAt.continuousWithinAt) fun t _ => hΦ t
    have hξD : ξ ∈ Icc (T / 4) (4 * T) := ⟨ha.1.trans hξ.1.le, hξ.2.le.trans hb.2⟩
    obtain ⟨h1, h2⟩ := hsp ξ hξD
    refine ⟨Φ' ξ / log T, by rw [le_div_iff₀ hL]; exact h1, by rw [div_le_iff₀ hL]; exact h2, ?_⟩
    rw [he]
    field_simp
  rcases lt_or_gt_of_ne hne with h | h
  · exact key u w hu hw h
  · obtain ⟨q, h1, h2, h3⟩ := key w u hw hu h
    exact ⟨q, h1, h2, by linarith⟩

end gap

theorem two_bound {φ : ℝ → ℝ} {m Lφ C ε₁ κ T x : ℝ} (hm : 0 < m) (hκ : 0 ≤ κ) (hκm : κ ≤ m / 4)
    (hT : 2 ≤ T) (hL0 : 0 ≤ Lφ) (hLφ : ∀ x y, |φ x - φ y| ≤ Lφ * |x - y|)
    (hC0 : 0 ≤ C) (hC : ∀ x, |φ x| ≤ C / (1 + x ^ 2))
    (hs : ∀ S : Finset ℤ, ∑ j ∈ S, |φ (2 * π * j / m) - tgt j| ≤ ε₁)
    {γ : ℤ → ℝ} {Φ Φ' : ℝ → ℝ} {c₀ : ℝ} (hΦ : ∀ t, HasDerivAt Φ (Φ' t) t)
    (hph : ∀ n : ℤ, Φ (γ n) = c₀ + n * π)
    (hsp : ∀ t ∈ Icc (T / 4) (4 * T), (m / 2 - κ) * log T ≤ Φ' t ∧ Φ' t ≤ (m / 2 + κ) * log T)
    {a : ℤ} (ha : γ a ∈ Icc (T - 1) (2 * T + 1)) (hx : |x - γ a| ≤ 1 / T) {J : Finset ℤ}
    (hJ : ∀ n ∈ J, γ n ∈ Icc (T / 2) (3 * T)) (J0 : ℕ) (hJ0 : 3 * m / (2 * π) ≤ J0)
    (hJ1 : 1 ≤ J0) :
    ∑ n ∈ J, |φ ((γ n - x) * log T) - tgt (n - a)| ≤
      ε₁ + (2 * J0 + 1) * (Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T)) +
        C * (9 * m ^ 2 / (4 * π ^ 2)) * (4 / (J0 + 1)) := by
  have hpi := Real.pi_pos
  have hT1 : 1 < T := by linarith
  have hL : 0 < log T := log_pos hT1
  have hLT : log T / T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have := log_le_sub_one_of_pos (show 0 < T by linarith)
    linarith
  have haD : γ a ∈ Icc (T / 4) (4 * T) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hnD : ∀ n ∈ J, γ n ∈ Icc (T / 4) (4 * T) := fun n hn =>
    ⟨by linarith [(hJ n hn).1], by linarith [(hJ n hn).2]⟩
  have hgap : ∀ n ∈ J, |(γ n - γ a) * log T - 2 * π * ((n - a : ℤ) : ℝ) / m| ≤
        8 * π * |((n - a : ℤ) : ℝ)| * κ / m ^ 2 ∧
      4 * π * |((n - a : ℤ) : ℝ)| / (3 * m) ≤ |(γ n - γ a) * log T| := by
    intro n hn
    by_cases he : γ a = γ n
    · have h1 := hph a
      have h2 := hph n
      rw [he] at h1
      have : (n : ℝ) = a := by
        have := h1.symm.trans h2
        have hp : π ≠ 0 := hpi.ne'
        have : (a : ℝ) * π = n * π := by linarith
        exact (mul_right_cancel₀ hp this).symm
      have hna : n = a := by exact_mod_cast this
      subst hna
      simp
    obtain ⟨q, hq1, hq2, hq⟩ := gap_ratio hΦ hT1 hsp haD (hnD n hn) he
    have hqpos : m / 4 ≤ q := by linarith
    have hq0 : 0 < q := by linarith
    have hj : ((n - a : ℤ) : ℝ) * π = q * log T * (γ n - γ a) := by
      rw [← hq, hph n, hph a]; push_cast; ring
    have hd : (γ n - γ a) * log T = ((n - a : ℤ) : ℝ) * π / q := by
      rw [eq_div_iff hq0.ne', hj]; ring
    rw [hd]
    set j : ℝ := ((n - a : ℤ) : ℝ)
    constructor
    · have e : j * π / q - 2 * π * j / m = j * π * (m / 2 - q) / (q * (m / 2)) := by
        field_simp
      rw [e, abs_div, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos (by positivity : 0 < q * (m / 2))]
      have hk : |m / 2 - q| ≤ κ := by rw [abs_le]; constructor <;> linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hjn := abs_nonneg j
      have h1 : |j| * π * |m / 2 - q| * m ^ 2 ≤ |j| * π * κ * m ^ 2 := by gcongr
      have h2 : 8 * π * |j| * κ * (m / 4 * (m / 2)) ≤ 8 * π * |j| * κ * (q * (m / 2)) := by
        gcongr
      nlinarith
    · rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hq0, div_le_div_iff₀ (by positivity) hq0]
      have hjn := abs_nonneg j
      have : q ≤ 3 * m / 4 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hpi.le hjn)]
  rw [← Finset.sum_filter_add_sum_filter_not J (fun n => |n - a| ≤ (J0 : ℤ))]
  have hA : ∑ n ∈ J.filter (fun n => |n - a| ≤ (J0 : ℤ)), |φ ((γ n - x) * log T) - tgt (n - a)| ≤
      ε₁ + (2 * J0 + 1) * (Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T)) := by
    set J' := J.filter (fun n => |n - a| ≤ (J0 : ℤ))
    have hcard : (J'.card : ℝ) ≤ 2 * J0 + 1 := by
      have hsub : J'.image (fun n => n - a) ⊆ Finset.Icc (-(J0 : ℤ)) J0 := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        rw [Finset.mem_filter] at hn
        exact Finset.mem_Icc.mpr (abs_le.mp hn.2)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
      rw [Int.card_Icc] at h1
      have e : ((J0 : ℤ) + 1 - -(J0 : ℤ)).toNat = 2 * J0 + 1 := by omega
      rw [e] at h1
      exact_mod_cast h1
    have hterm : ∀ n ∈ J', |φ ((γ n - x) * log T) - tgt (n - a)| ≤
        |φ (2 * π * ((n - a : ℤ) : ℝ) / m) - tgt (n - a)| +
          Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T) := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      obtain ⟨hg, -⟩ := hgap n hn'.1
      have hjJ : |((n - a : ℤ) : ℝ)| ≤ J0 := by exact_mod_cast hn'.2
      have hdx : |(γ n - x) * log T - 2 * π * ((n - a : ℤ) : ℝ) / m| ≤
          8 * π * J0 * κ / m ^ 2 + log T / T := by
        have e : (γ n - x) * log T - 2 * π * ((n - a : ℤ) : ℝ) / m =
            ((γ n - γ a) * log T - 2 * π * ((n - a : ℤ) : ℝ) / m) + (γ a - x) * log T := by ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine hg.trans ?_
          gcongr
        · rw [abs_mul, abs_of_pos hL, abs_sub_comm]
          calc |x - γ a| * log T ≤ 1 / T * log T := by gcongr
            _ = log T / T := by ring
      have := hLφ ((γ n - x) * log T) (2 * π * ((n - a : ℤ) : ℝ) / m)
      have h3 : Lφ * |(γ n - x) * log T - 2 * π * ((n - a : ℤ) : ℝ) / m| ≤
          Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T) := by gcongr
      have := abs_sub_le (φ ((γ n - x) * log T)) (φ (2 * π * ((n - a : ℤ) : ℝ) / m)) (tgt (n - a))
      linarith
    calc _ ≤ ∑ n ∈ J', (|φ (2 * π * ((n - a : ℤ) : ℝ) / m) - tgt (n - a)| +
          Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T)) := Finset.sum_le_sum hterm
      _ = (∑ k ∈ J'.image (fun n => n - a), |φ (2 * π * (k : ℝ) / m) - tgt k|) +
          J'.card * (Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            Finset.sum_image fun _ _ _ _ h => sub_left_injective h]
      _ ≤ ε₁ + (2 * J0 + 1) * (Lφ * (8 * π * J0 * κ / m ^ 2 + log T / T)) := by
          gcongr
          exact hs _
  have hB : ∑ n ∈ J.filter (fun n => ¬ |n - a| ≤ (J0 : ℤ)), |φ ((γ n - x) * log T) - tgt (n - a)| ≤
      C * (9 * m ^ 2 / (4 * π ^ 2)) * (4 / (J0 + 1)) := by
    set J' := J.filter (fun n => ¬ |n - a| ≤ (J0 : ℤ))
    have hterm : ∀ n ∈ J', |φ ((γ n - x) * log T) - tgt (n - a)| ≤
        C * (9 * m ^ 2 / (4 * π ^ 2)) * ((((n - a : ℤ) : ℝ)) ^ 2)⁻¹ := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      obtain ⟨-, hg⟩ := hgap n hn'.1
      have hjJ : (J0 : ℝ) < |((n - a : ℤ) : ℝ)| := by
        push Not at hn'; exact_mod_cast hn'.2
      have ht : tgt (n - a) = 0 := by
        have : ¬ (n - a = 0) := by intro h; rw [h] at hn'; simp at hn'
        have : ¬ (n - a = 1) := by
          intro h; rw [h] at hn'; push Not at hn'; simp at hn'; omega
        simp [tgt, *]
      rw [ht, sub_zero]
      set j : ℝ := ((n - a : ℤ) : ℝ)
      have hj0 : 0 < |j| := lt_of_le_of_lt (by positivity) hjJ
      have hbig : 2 * π * |j| / (3 * m) ≤ |(γ n - x) * log T| := by
        have e : (γ n - x) * log T = (γ n - γ a) * log T + (γ a - x) * log T := by ring
        have h1 : |(γ a - x) * log T| ≤ 1 := by
          rw [abs_mul, abs_of_pos hL, abs_sub_comm]
          calc |x - γ a| * log T ≤ 1 / T * log T := by gcongr
            _ = log T / T := by ring
            _ ≤ 1 := hLT
        have h2 : 1 ≤ 2 * π * |j| / (3 * m) := by
          rw [le_div_iff₀ (by positivity)]
          have : 3 * m ≤ 2 * π * J0 := by
            have := hJ0; rw [div_le_iff₀ (by positivity)] at this; linarith
          nlinarith
        have h3 := abs_sub_abs_le_abs_sub ((γ n - γ a) * log T) (-( (γ a - x) * log T))
        rw [e]
        have h4 : |(γ n - γ a) * log T + (γ a - x) * log T| ≥
            |(γ n - γ a) * log T| - |(γ a - x) * log T| := by
          have := abs_sub_abs_le_abs_sub ((γ n - γ a) * log T) (-((γ a - x) * log T))
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        have h5 : 4 * π * |j| / (3 * m) = 2 * π * |j| / (3 * m) + 2 * π * |j| / (3 * m) := by ring
        linarith
      calc |φ ((γ n - x) * log T)| ≤ C / (1 + ((γ n - x) * log T) ^ 2) := hC _
        _ ≤ C / ((2 * π * |j| / (3 * m)) ^ 2) := by
            refine div_le_div_of_nonneg_left hC0 (by positivity) ?_
            rw [← sq_abs ((γ n - x) * log T)]
            nlinarith [pow_le_pow_left₀ (by positivity) hbig 2]
        _ = C * (9 * m ^ 2 / (4 * π ^ 2)) * (j ^ 2)⁻¹ := by
            rw [div_pow, ← sq_abs j]
            field_simp
            ring
    calc _ ≤ ∑ n ∈ J', C * (9 * m ^ 2 / (4 * π ^ 2)) * ((((n - a : ℤ) : ℝ)) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = C * (9 * m ^ 2 / (4 * π ^ 2)) * ∑ k ∈ J'.image (fun n => n - a), (((k : ℤ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => sub_left_injective h]
      _ ≤ C * (9 * m ^ 2 / (4 * π ^ 2)) * (4 / (J0 + 1)) := by
          gcongr
          exact tail_sum J0 _ fun k hk => by
            obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
            have := (Finset.mem_filter.mp hn).2
            push Not at this
            exact this
  linarith

lemma log_div_le {T : ℝ} (hT : 1 ≤ T) : log T / T ≤ 2 / Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have h := log_le_rpow_div hT0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at h
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  rw [div_le_div_iff₀ hT0 hs]
  nlinarith

theorem two_choice {m : ℝ} (hm : 0 < m) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ δ, 0 < δ ∧ δ ≤ m / 6 ∧ ∃ C, (∀ x, |ph m δ x| ≤ C / (1 + x ^ 2)) ∧
      ∃ κ₀, 0 < κ₀ ∧ κ₀ ≤ m / 4 ∧ ∃ T₀ : ℝ, ∀ κ T x : ℝ, 0 ≤ κ → κ ≤ κ₀ → T₀ ≤ T →
        ∀ {γ : ℤ → ℝ} {Φ Φ' : ℝ → ℝ} {c₀ : ℝ}, (∀ t, HasDerivAt Φ (Φ' t) t) →
        (∀ n : ℤ, Φ (γ n) = c₀ + n * π) →
        (∀ t ∈ Icc (T / 4) (4 * T), (m / 2 - κ) * log T ≤ Φ' t ∧ Φ' t ≤ (m / 2 + κ) * log T) →
        ∀ {a : ℤ}, γ a ∈ Icc (T - 1) (2 * T + 1) → |x - γ a| ≤ 1 / T → ∀ {J : Finset ℤ},
        (∀ n ∈ J, γ n ∈ Icc (T / 2) (3 * T)) →
        ∑ n ∈ J, |ph m δ ((γ n - x) * log T) - tgt (n - a)| ≤ ε₀ := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, hδm, hs⟩ := sampling hm (ε := ε₀ / 4) (by positivity)
  obtain ⟨C, hC⟩ := ph_dec hm hδ
  have hC0 : 0 ≤ C := by
    have := hC 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at this
    exact (abs_nonneg _).trans this
  set D := C * (9 * m ^ 2 / (4 * π ^ 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  set J0 : ℕ := ⌈max (3 * m / (2 * π)) (16 * D / ε₀)⌉₊ + 1 with hJ0def
  have hJ0a : max (3 * m / (2 * π)) (16 * D / ε₀) ≤ J0 := by
    rw [hJ0def]; push_cast; linarith [Nat.le_ceil (max (3 * m / (2 * π)) (16 * D / ε₀))]
  have hJ01 : (1 : ℝ) ≤ J0 := by rw [hJ0def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈max (3 * m / (2 * π)) (16 * D / ε₀)⌉₊]
  set A := (2 * (J0 : ℝ) + 1) * (2 * m) with hA
  have hA0 : 0 < A := by positivity
  set κ₀ := min (m / 4) (ε₀ * m ^ 2 / (4 * A * (8 * π * J0))) with hκ₀
  refine ⟨δ, hδ, hδm, C, hC, κ₀, by positivity, min_le_left _ _, max 2 ((8 * A / ε₀) ^ 2), ?_⟩
  intro κ T x hκ hκκ₀ hT γ Φ Φ' c₀ hΦ hph hsp a ha hx J hJ
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hκm : κ ≤ m / 4 := hκκ₀.trans (min_le_left _ _)
  have hb := two_bound hm hκ hκm hT2 (by positivity) (ph_lip hm) hC0 hC
    (fun S => hs δ hδ le_rfl S) hΦ hph hsp ha hx hJ J0 (le_trans (le_max_left _ _) hJ0a)
    (by exact_mod_cast hJ01)
  have h1 : (2 * J0 + 1) * (2 * m * (8 * π * J0 * κ / m ^ 2)) ≤ ε₀ / 4 := by
    have hk : κ ≤ ε₀ * m ^ 2 / (4 * A * (8 * π * J0)) := hκκ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at hk
    have e : (2 * J0 + 1) * (2 * m * (8 * π * J0 * κ / m ^ 2)) =
        κ * (4 * A * (8 * π * J0)) / (4 * m ^ 2) := by rw [hA]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : (2 * J0 + 1) * (2 * m * (log T / T)) ≤ ε₀ / 4 := by
    have hlt := log_div_le (show 1 ≤ T by linarith)
    have hsq : 8 * A / ε₀ ≤ Real.sqrt T := by
      rw [show 8 * A / ε₀ = Real.sqrt ((8 * A / ε₀) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt ((le_max_right _ _).trans hT)
    have hs0 : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by linarith)
    have e : (2 * J0 + 1) * (2 * m * (log T / T)) = A * (log T / T) := by rw [hA]; ring
    rw [e]
    calc A * (log T / T) ≤ A * (2 / Real.sqrt T) := by gcongr
      _ ≤ ε₀ / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hs0]
          rw [div_le_iff₀ hε] at hsq
          nlinarith
  have h3 : D * (4 / (J0 + 1)) ≤ ε₀ / 4 := by
    have hj : 16 * D / ε₀ ≤ J0 := le_trans (le_max_right _ _) hJ0a
    rw [div_le_iff₀ hε] at hj
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have e : (2 * (J0 : ℝ) + 1) * (2 * m * (8 * π * J0 * κ / m ^ 2 + log T / T)) =
      (2 * J0 + 1) * (2 * m * (8 * π * J0 * κ / m ^ 2)) + (2 * J0 + 1) * (2 * m * (log T / T)) := by
    ring
  rw [e] at hb
  linarith

lemma tgt_sub (n a : ℤ) :
    tgt (n - a) = (if n = a then 1 else 0) - (if n = a + 1 then 1 else 0) := by
  unfold tgt
  have h1 : (n - a = 0) ↔ n = a := sub_eq_zero
  have h2 : (n - a = 1) ↔ n = a + 1 := by omega
  simp only [h1, h2]

theorem two_field {m : ℝ} (hm : 0 < m) {ε₀ : ℝ} (hε : 0 < ε₀) :
    ∃ δ, 0 < δ ∧ δ ≤ m / 6 ∧ ∃ C, (∀ x, |ph m δ x| ≤ C / (1 + x ^ 2)) ∧
      ∃ κ₀, 0 < κ₀ ∧ κ₀ ≤ m / 4 ∧ ∀ {ι : Type*} (Y : Set (ι → ℝ)) (γ : (ι → ℝ) → ℤ → ℝ)
        (Φ Φ' : (ι → ℝ) → ℝ → ℝ) (c₀ κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        (∀ y ∈ Y, ∀ t, HasDerivAt (Φ y) (Φ' y t) t) →
        (∀ y ∈ Y, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * π) →
        (∀ᶠ T : ℕ in Filter.atTop, ∀ y ∈ Y, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
          (m / 2 - κ) * log T ≤ Φ' y t ∧ Φ' y t ≤ (m / 2 + κ) * log T) →
        ∀ᶠ T : ℕ in Filter.atTop, ∀ y ∈ Y, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
          ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ,
            (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
            ∑ n ∈ J, |ph m δ ((γ y n - x) * log T) -
              ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀ := by
  obtain ⟨δ, hδ, hδm, C, hC, κ₀, hκ₀, hκ₀m, T₀, hmain⟩ := two_choice hm hε
  refine ⟨δ, hδ, hδm, C, hC, κ₀, hκ₀, hκ₀m, ?_⟩
  intro ι Y γ Φ Φ' c₀ κ hκ hκκ₀ hd hph hsp
  filter_upwards [hsp, Filter.eventually_ge_atTop ⌈T₀⌉₊] with T hT hT0 y hy a ha x hx J hJ
  have hT₀ : T₀ ≤ (T : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast hT0)
  have := hmain κ T x hκ hκκ₀ hT₀ (hd y hy) (hph y hy) (hT y hy) ha hx hJ
  simpa only [tgt_sub] using this

end Selberg.Artin.Profile
