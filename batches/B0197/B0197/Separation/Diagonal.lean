module

public import B0197.Polynomial.Insertion

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ}

theorem eventually_forall_range {P : ℕ → ℕ → ℕ → Prop} {m : ℕ}
    (h : ∀ π, ∀ᶠ j in atTop, ∀ᶠ n in atTop, P π j n) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ π ∈ Finset.range (m + 1), P π j n := by
  have h1 : ∀ᶠ j in atTop, ∀ π ∈ Finset.range (m + 1), ∀ᶠ n in atTop, P π j n :=
    (Filter.eventually_all_finset _).2 fun π _ => h π
  exact h1.mono fun j hj => (Filter.eventually_all_finset _).2 hj

theorem eventually_abs_apply_le_of_diagonal (hk : 0 < k)
    {μ : ℕ → ℕ → StrongDual ℝ (HorizontalFields k)} {M : ℝ} (hM : ∀ j n, ‖μ j n‖ ≤ M)
    {lay : ℕ → ℕ → ℝ} (hlay : ∀ j n J, layerEnergy hk J (μ j n) ≤ lay j n)
    (hlay0 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, lay j n ≤ ε)
    (a : ℕ → ℕ → Test k) (ha : ∀ n q, a n q ∈ testBall k)
    {N : ℕ} (bq : Fin N → ℕ) (P : MvPolynomial (FieldIndex k N) ℝ) (qj : ℕ → ℕ)
    (H : ℕ → ℕ → HorizontalFields k)
    (hH : ∀ j n x, H j n x = MvPolynomial.eval (fieldCoordinates hk (fun r => a n (bq r)) x) P •
      gradientField hk (a n (qj j)) x)
    (T : ℕ → ℕ → Heis k ≃ₜ Heis k) (ϑ' : ℕ → HorizontalFields k)
    (hsys : ∀ π, ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |pushforward (T π n) (μ j n) (ϑ' π)| ≤ ε)
    (ϑ : ℕ → HorizontalFields k) (hϑ : DenseRange ϑ)
    (hcover : ∀ q s r θ, ∃ π, ∃ c : ℝ, 0 < c ∧ (∀ n, T π n = coordinateMap
      (listedSystem (fun n => a n q) s r n).1 (listedSystem (fun n => a n q) s r n).2) ∧
        ϑ' π = c • ϑ θ) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |μ j n (H j n)| ≤ ε := by
  have : Fact (0 < k) := ⟨hk⟩
  by_contra hcon
  simp only [not_forall, not_eventually, not_le] at hcon
  obtain ⟨ε, hε, hfreq⟩ := hcon
  have hstep : ∀ m : ℕ, ∃ j n, m ≤ n ∧ ε < |μ j n (H j n)| ∧ lay j n ≤ 1 / ((m : ℝ) + 1) ∧
      ∀ π ∈ Finset.range (m + 1), |pushforward (T π n) (μ j n) (ϑ' π)| ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hgood : ∀ᶠ j in atTop, ∀ᶠ n in atTop, lay j n ≤ 1 / ((m : ℝ) + 1) ∧
        ∀ π ∈ Finset.range (m + 1), |pushforward (T π n) (μ j n) (ϑ' π)| ≤ 1 / ((m : ℝ) + 1) :=
      (hlay0 _ hpos).and (eventually_forall_range fun π => hsys π _ hpos) |>.mono
        fun j hj => hj.1.and hj.2
    obtain ⟨j, hj1, hj2⟩ := (hfreq.and_eventually hgood).exists
    obtain ⟨n, hn, hn1, hn2⟩ := Filter.frequently_atTop.1 (hj1.and_eventually hj2) m
    exact ⟨j, n, hn, hn1, hn2.1, hn2.2⟩
  choose jm nm hnm hbad hlaym hsysm using hstep
  set Λ : ℕ → StrongDual ℝ (HorizontalFields k) := fun m => μ (jm m) (nm m) with hΛ
  have hE : EnergyVanishes hk Λ := by
    intro ε' hε'
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε'
    filter_upwards [eventually_ge_atTop m₀] with m hm J
    refine (hlay _ _ J).trans ((hlaym m).trans ?_)
    refine le_trans ?_ hm₀.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
  set b : Fin N → ℕ → Test k := fun r m => a (nm m) (bq r) with hb
  have hM0 : 0 ≤ M := (norm_nonneg (μ 0 0)).trans (hM 0 0)
  have hlist : ∀ q s r, IsProfile Λ (listedSystem (b q) s r) 0 := by
    intro q s r G
    rw [show (0 : StrongDual ℝ (HorizontalFields k)) G = 0 from rfl, Metric.tendsto_atTop]
    intro ε' hε'
    obtain ⟨θ, hθ⟩ := hϑ.exists_dist_lt G (show 0 < ε' / (2 * (M + 1)) by positivity)
    obtain ⟨π, c, hc, hT, hϑπ⟩ := hcover (bq q) s r θ
    obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt (show 0 < c * (ε' / 2) by positivity)
    refine ⟨max π m₁, fun m hm => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs]
    change |pushforward (coordinateMap (listedSystem (fun n => a n (bq q)) s r (nm m)).1
      (listedSystem (fun n => a n (bq q)) s r (nm m)).2) (μ (jm m) (nm m)) G| < ε'
    have hsys' := hsysm m π (Finset.mem_range.2 (Nat.lt_succ_of_le (le_of_max_le_left hm)))
    rw [hT, hϑπ, map_smul (pushforward _ (μ (jm m) (nm m))) c (ϑ θ), smul_eq_mul, abs_mul,
      abs_of_pos hc] at hsys'
    set τ := coordinateMap (listedSystem (fun n => a n (bq q)) s r (nm m)).1
      (listedSystem (fun n => a n (bq q)) s r (nm m)).2
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (le_of_max_le_right hm))
    have h1 : |pushforward τ (μ (jm m) (nm m)) (ϑ θ)| < ε' / 2 := by
      have h := lt_of_le_of_lt hsys' (lt_of_le_of_lt hle hm₁)
      exact lt_of_mul_lt_mul_left h hc.le
    have h2 : |pushforward τ (μ (jm m) (nm m)) (G - ϑ θ)| ≤ M * dist G (ϑ θ) := by
      rw [← Real.norm_eq_abs, dist_eq_norm]
      refine ((pushforward τ (μ (jm m) (nm m))).le_opNorm _).trans ?_
      exact mul_le_mul_of_nonneg_right ((norm_pushforward_le τ _).trans (hM _ _))
        (norm_nonneg _)
    have h3 : M * dist G (ϑ θ) ≤ ε' / 2 := by
      have h4 : M * dist G (ϑ θ) ≤ M * (ε' / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hθ.le hM0
      refine h4.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsplit : pushforward τ (μ (jm m) (nm m)) G =
        pushforward τ (μ (jm m) (nm m)) (ϑ θ) + pushforward τ (μ (jm m) (nm m)) (G - ϑ θ) := by
      rw [map_sub]
      ring
    rw [hsplit]
    calc |pushforward τ (μ (jm m) (nm m)) (ϑ θ) + pushforward τ (μ (jm m) (nm m)) (G - ϑ θ)|
        ≤ |pushforward τ (μ (jm m) (nm m)) (ϑ θ)| +
          |pushforward τ (μ (jm m) (nm m)) (G - ϑ θ)| := abs_add_le _ _
      _ < ε' / 2 + ε' / 2 := by linarith
      _ = ε' := by ring
  have hlim := tendsto_apply_polynomial_field hk (Λ := Λ) (fun m => hM _ _) hE b
    (fun q m => ha _ _) (fun m => a (nm m) (qj (jm m))) (fun m => ha _ _) P
    (fun m => H (jm m) (nm m)) (fun m x => hH _ _ x) hlist
  have hev := hlim.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε))
  obtain ⟨m, hm⟩ := hev.exists
  exact lt_asymm hm (hbad m)

end

end B0197
