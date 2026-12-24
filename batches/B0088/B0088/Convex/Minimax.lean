module

public import B0088.Convex.LargeVolume

@[expose] public section

namespace B0088

open MeasureTheory Finset
open scoped ENNReal Pointwise

theorem volume_discrepancyBody_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ}
    (hm : 0 < m) (s : Fin m → G) {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hN : 1 < Fintype.card G) :
    ENNReal.ofReal ((2 * (63 / 64 * (31 / 32) * (100 / 103))) ^ m / 2) ≤
      volume (discrepancyBody (energyCone s w)
        (fun _ => 4 * (2 ^ 16 * Real.exp 1 ^ 2) * √(Real.log (Fintype.card G) / m))) := by
  classical
  obtain ⟨C, hCdef⟩ : ∃ C : Set (Fin m → ℝ), C = energyCone s w := ⟨_, rfl⟩
  rw [← hCdef]
  have hC : IsNonnegCone C := hCdef ▸ isNonnegCone_energyCone s fun i => (hw i).le
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ, c = 2 ^ 16 * Real.exp 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = √(Real.log (Fintype.card G) / m) := ⟨_, rfl⟩
  rw [← hc₂, ← hu]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog : 0 < Real.log (Fintype.card G) := Real.log_pos (by exact_mod_cast hN)
  have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.mpr (div_pos hlog hm0)
  have hc0 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (2 * (63 / 64 * (31 / 32) * (100 / 103))) ^ m / 2 := ⟨_, rfl⟩
  rw [← hV]
  have hV0 : 0 < V := by rw [hV]; positivity
  set 𝓑 : Set (Fin m → ℝ) := {b | (∀ i, 0 ≤ b i) ∧ ENNReal.ofReal V ≤ volume (discrepancyBody C b)}
  have hone : (fun _ => (1 : ℝ)) ∈ 𝓑 := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    refine le_trans ?_ (measure_mono (cube_subset_discrepancyBody hC))
    rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.one_apply, Pi.neg_apply, sub_neg_eq_add, prod_const, card_univ,
      Fintype.card_fin]
    rw [hV]
    have h1 : (2 * (63 / 64 * (31 / 32) * (100 / 103) : ℝ)) ^ m ≤ 2 ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h2 : (0 : ℝ) ≤ (2 * (63 / 64 * (31 / 32) * (100 / 103))) ^ m := by positivity
    norm_num at h1 ⊢
    linarith
  have hup : ∀ b ∈ 𝓑, ∀ b' : Fin m → ℝ, (∀ i, b i ≤ b' i) → b' ∈ 𝓑 := by
    intro b hb b' hbb
    exact ⟨fun i => (hb.1 i).trans (hbb i),
      hb.2.trans (measure_mono (discrepancyBody_mono hC hbb))⟩
  have hconv : Convex ℝ 𝓑 := by
    intro b hb b' hb' a c ha hc hac
    rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have : c = 1 := by linarith
      subst this
      simpa using hb'
    rcases hc.eq_or_lt with hc0 | hc0
    · subst hc0
      have : a = 1 := by linarith
      subst this
      simpa using hb
    have hc' : c = 1 - a := by linarith
    subst hc'
    refine ⟨fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [hb.1 i, hb'.1 i], ?_⟩
    have hBM := brunnMinkowski m _ _ (isCompact_discrepancyBody C b)
      (isCompact_discrepancyBody C b') (convex_discrepancyBody C b) (convex_discrepancyBody C b')
      a ha0 (by linarith)
    refine le_trans ?_ (hBM.trans (measure_mono
      (smul_add_discrepancyBody_subset C b b' ha (by linarith))))
    have hVne : ENNReal.ofReal V ≠ 0 := by simpa using hV0
    calc ENNReal.ofReal V = ENNReal.ofReal V ^ a * ENNReal.ofReal V ^ (1 - a) := by
          rw [← ENNReal.rpow_add _ _ hVne ENNReal.ofReal_ne_top]
          simp
      _ ≤ volume (discrepancyBody C b) ^ a * volume (discrepancyBody C b') ^ (1 - a) := by
          gcongr
          · exact hb.2
          · exact hb'.2
  set β : ℝ := 2 * c₂ * u with hβ
  have hβ0 : 0 < β := by positivity
  have hcl : (fun _ => β) ∈ closure 𝓑 := by
    by_contra hn
    obtain ⟨f, r, hf1, hf2⟩ :=
      geometric_hahn_banach_point_closed hconv.closure isClosed_closure hn
    set ζ : Fin m → ℝ := fun i => f (fun j => if i = j then 1 else 0)
    have hfeq : ∀ b, f b = ∑ i, b i * ζ i := fun b => strongDual_apply_eq_sum f b
    have hf1' : r < ∑ i, ζ i := by
      have := hf2 _ (subset_closure hone)
      rw [hfeq] at this
      simpa using this
    have hζ0 : ∀ j, 0 ≤ ζ j := by
      intro j
      by_contra hneg
      push Not at hneg
      set R : ℝ := (∑ i, ζ i - r) / (-ζ j) + 1 with hR
      have hR0 : 0 < R := by
        have : 0 ≤ (∑ i, ζ i - r) / (-ζ j) := div_nonneg (by linarith) (by linarith)
        linarith
      set b : Fin m → ℝ := fun i => 1 + R * (if j = i then 1 else 0) with hb
      have hbB : b ∈ 𝓑 := hup _ hone b fun i => by
        simp only [hb]
        split_ifs <;> linarith
      have h := hf2 b (subset_closure hbB)
      rw [hfeq] at h
      have e : ∑ i, b i * ζ i = ∑ i, ζ i + R * ζ j := by
        simp only [hb, add_mul, one_mul, sum_add_distrib, mul_assoc, ← mul_sum]
        simp
      rw [e] at h
      have e2 : R * ζ j = -(∑ i, ζ i - r) + ζ j := by
        rw [hR, add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hneg.ne,
          mul_neg, mul_one]
      rw [e2] at h
      linarith
    have hsum : 0 < ∑ i, ζ i := by
      have h := hf1
      rw [hfeq] at h
      have e : ∑ i, (fun _ => β) i * ζ i = β * ∑ i, ζ i := by rw [mul_sum]
      rw [e] at h
      rcases (sum_nonneg fun i _ => hζ0 i).eq_or_lt with h0 | h0
      · rw [← h0] at h hf1'
        linarith
      · exact h0
    set l : Fin m → ℝ := fun i => ζ i + (∑ j, ζ j) / (2 * m) with hl
    have hl0 : ∀ i, 0 < l i := fun i => by
      simp only [hl]
      have := hζ0 i
      have : 0 < (∑ j, ζ j) / (2 * m) := div_pos hsum (by positivity)
      linarith
    obtain ⟨b, hb0, hbvol, hbcost⟩ := exists_large_discrepancyBody_of_weights hm s hw hN hl0
    rw [← hCdef, ← hV] at hbvol
    rw [← hc₂, ← hu] at hbcost
    have hbB : b ∈ 𝓑 := ⟨hb0, hbvol⟩
    have hsl : ∑ i, l i = 3 / 2 * ∑ i, ζ i := by
      simp only [hl, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have h1 : ∑ i, b i * ζ i ≤ ∑ i, l i * b i := sum_le_sum fun i _ => by
      have : ζ i ≤ l i := by
        simp only [hl]
        have : 0 ≤ (∑ j, ζ j) / (2 * m) := div_nonneg hsum.le (by positivity)
        linarith
      nlinarith [hb0 i]
    have h2 := hf2 b (subset_closure hbB)
    rw [hfeq] at h2
    have h3 := hf1
    rw [hfeq] at h3
    have e : ∑ i, (fun _ => β) i * ζ i = β * ∑ i, ζ i := by rw [mul_sum]
    rw [e, hβ] at h3
    rw [hsl] at hbcost
    have : c₂ * u * (3 / 2 * ∑ i, ζ i) < 2 * c₂ * u * ∑ i, ζ i := by
      have : 0 < c₂ * u * ∑ i, ζ i := by positivity
      nlinarith
    linarith
  obtain ⟨b, hbB, hdist⟩ := Metric.mem_closure_iff.mp hcl β hβ0
  refine hbB.2.trans (measure_mono (discrepancyBody_mono hC fun i => ?_))
  have h := (dist_le_pi_dist (fun _ => β) b i).trans_lt hdist
  rw [Real.dist_eq, abs_lt] at h
  linarith [h.1]

end B0088
