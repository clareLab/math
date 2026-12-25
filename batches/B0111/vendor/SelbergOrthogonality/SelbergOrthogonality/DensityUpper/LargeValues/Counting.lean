module

public import SelbergOrthogonality.DensityUpper.LargeValues.GramBound
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

noncomputable section

open Real

namespace Selberg.LargeValues

theorem gram_duality {S R : Finset ℕ} (hSR : S ⊆ R) (c : ℕ → ℂ) (e : ℕ → ℝ → ℂ)
    (P : Finset ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ P, ∑ s ∈ P, ‖∑ n ∈ R, starRingEnd ℂ (e n s) * e n r‖ ≤ M) :
    ∑ t ∈ P, ‖∑ n ∈ S, c n * e n t‖ ^ 2 ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * M := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, ∀ t, D t = ∑ n ∈ S, c n * e n t := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℂ, ∀ n, W n = ∑ t ∈ P, starRingEnd ℂ (D t) * e n t :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℝ → ℂ, ∀ s r, K s r = ∑ n ∈ R, starRingEnd ℂ (e n s) * e n r :=
    ⟨_, fun _ _ => rfl⟩
  simp_rw [← hD]
  simp_rw [← hK] at hM
  set Q := ∑ t ∈ P, ‖D t‖ ^ 2 with hQ_def
  set A := ∑ n ∈ S, ‖c n‖ ^ 2 with hA_def
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have hid : (Q : ℂ) = ∑ n ∈ S, c n * W n := by
    rw [hQ_def, Complex.ofReal_sum]
    have h1 : ∀ t, ((‖D t‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ S, c n * (starRingEnd ℂ (D t) * e n t) := by
      intro t
      calc ((‖D t‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ (D t) * D t := by
            rw [Complex.ofReal_pow, Complex.conj_mul']
        _ = starRingEnd ℂ (D t) * ∑ n ∈ S, c n * e n t := by rw [← hD t]
        _ = ∑ n ∈ S, c n * (starRingEnd ℂ (D t) * e n t) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun n _ => by ring)
    rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun n _ => by rw [hW, Finset.mul_sum])
  have hb : Q ≤ ∑ n ∈ S, ‖c n‖ * ‖W n‖ := by
    have : Q = ‖(Q : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hQ0]
    rw [this, hid]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun n _ => norm_mul _ _)
  have hc : (∑ n ∈ S, ‖c n‖ * ‖W n‖) ^ 2 ≤ A * ∑ n ∈ S, ‖W n‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun n => ‖c n‖) (fun n => ‖W n‖)
  have hd : ∑ n ∈ S, ‖W n‖ ^ 2 ≤ ∑ n ∈ R, ‖W n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSR (fun _ _ _ => sq_nonneg _)
  have hKsym : ∀ s r, ‖K s r‖ = ‖K r s‖ := by
    intro s r
    have : K s r = starRingEnd ℂ (K r s) := by
      rw [hK, hK, map_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [this, Complex.norm_conj]
  have hexp : ((∑ n ∈ R, ‖W n‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ P, ∑ r ∈ P, D s * starRingEnd ℂ (D r) * K s r := by
    have h1 : ∀ n, ((‖W n‖ ^ 2 : ℝ) : ℂ) =
        ∑ s ∈ P, ∑ r ∈ P, D s * starRingEnd ℂ (D r) * (starRingEnd ℂ (e n s) * e n r) := by
      intro n
      rw [Complex.ofReal_pow, ← Complex.conj_mul', hW, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun r _ => ?_))
      rw [map_mul, Complex.conj_conj]
      ring
    rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hK, Finset.mul_sum]
  have he : ∑ n ∈ R, ‖W n‖ ^ 2 ≤ M * Q := by
    have hnn : 0 ≤ ∑ n ∈ R, ‖W n‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hswap : ∑ s ∈ P, ∑ r ∈ P, ‖D r‖ ^ 2 / 2 * ‖K s r‖ =
        ∑ r ∈ P, ∑ s ∈ P, ‖D r‖ ^ 2 / 2 * ‖K s r‖ := Finset.sum_comm
    calc ∑ n ∈ R, ‖W n‖ ^ 2 = ‖((∑ n ∈ R, ‖W n‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∑ s ∈ P, ∑ r ∈ P, D s * starRingEnd ℂ (D r) * K s r‖ := by rw [hexp]
      _ ≤ ∑ s ∈ P, ∑ r ∈ P, ‖D s‖ * ‖D r‖ * ‖K s r‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun r _ => ?_)))
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ∑ s ∈ P, ∑ r ∈ P, (‖D s‖ ^ 2 / 2 * ‖K s r‖ + ‖D r‖ ^ 2 / 2 * ‖K s r‖) := by
          refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun r _ => ?_))
          have hk := norm_nonneg (K s r)
          have h2 : ‖D s‖ * ‖D r‖ ≤ ‖D s‖ ^ 2 / 2 + ‖D r‖ ^ 2 / 2 := by
            nlinarith [sq_nonneg (‖D s‖ - ‖D r‖)]
          nlinarith
      _ = ∑ s ∈ P, ‖D s‖ ^ 2 / 2 * ∑ r ∈ P, ‖K s r‖ +
            ∑ r ∈ P, ‖D r‖ ^ 2 / 2 * ∑ s ∈ P, ‖K s r‖ := by
          simp only [Finset.sum_add_distrib]
          rw [hswap]
          simp only [Finset.mul_sum]
      _ ≤ ∑ s ∈ P, ‖D s‖ ^ 2 / 2 * M + ∑ r ∈ P, ‖D r‖ ^ 2 / 2 * M := by
          refine add_le_add (Finset.sum_le_sum (fun s hs => ?_)) (Finset.sum_le_sum (fun r hr => ?_))
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ r ∈ P, ‖K s r‖ = ∑ r ∈ P, ‖K r s‖ :=
                  Finset.sum_congr rfl (fun r _ => hKsym s r)
              _ ≤ M := hM s hs
          · exact mul_le_mul_of_nonneg_left (hM r hr) (by positivity)
      _ = M * Q := by
          rw [hQ_def, ← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun t _ => by ring)
  have hQ2 : Q * Q ≤ (A * M) * Q := by
    have h1 : Q ^ 2 ≤ (∑ n ∈ S, ‖c n‖ * ‖W n‖) ^ 2 := pow_le_pow_left₀ hQ0 hb 2
    have h2 : A * ∑ n ∈ S, ‖W n‖ ^ 2 ≤ A * (M * Q) :=
      mul_le_mul_of_nonneg_left (hd.trans he) hA0
    nlinarith
  rcases hQ0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · exact le_of_mul_le_mul_right hQ2 h

theorem card_fiber_le_two (P : Finset ℝ) (r : ℝ)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) (k : ℕ) :
    (P.filter (fun s => ⌊|s - r|⌋₊ = k)).card ≤ 2 := by
  classical
  set F := P.filter (fun s => ⌊|s - r|⌋₊ = k) with hF
  have key : ∀ x ∈ F, ∀ y ∈ F, (r ≤ x ↔ r ≤ y) → x = y := by
    intro x hx y hy hxy
    rw [hF, Finset.mem_filter] at hx hy
    by_contra hne
    have h1 := hsep x hx.1 y hy.1 hne
    have fx := Nat.floor_le (abs_nonneg (x - r))
    have fx' := Nat.lt_floor_add_one (|x - r|)
    have fy := Nat.floor_le (abs_nonneg (y - r))
    have fy' := Nat.lt_floor_add_one (|y - r|)
    rw [hx.2] at fx fx'
    rw [hy.2] at fy fy'
    have hlt : |x - y| < 1 := by
      by_cases hr : r ≤ x
      · have hr' := hxy.mp hr
        rw [abs_of_nonneg (by linarith)] at fx fx'
        rw [abs_of_nonneg (by linarith)] at fy fy'
        rw [abs_lt]
        constructor <;> linarith
      · have hr' : ¬ r ≤ y := fun h => hr (hxy.mpr h)
        push Not at hr hr'
        rw [abs_of_neg (by linarith)] at fx fx'
        rw [abs_of_neg (by linarith)] at fy fy'
        rw [abs_lt]
        constructor <;> linarith
    linarith
  rw [← Finset.card_filter_add_card_filter_not (s := F) (fun s => r ≤ s)]
  have c1 : (F.filter (fun s => r ≤ s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact key x hx.1 y hy.1 (iff_of_true hx.2 hy.2)
  have c2 : (F.filter (fun s => ¬ r ≤ s)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact key x hx.1 y hy.1 (iff_of_false hx.2 hy.2)
  omega

theorem sum_inv_sep_le (P : Finset ℝ) (r H : ℝ) (hH : 0 ≤ H) (hP : ∀ s ∈ P, |s - r| ≤ H)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) :
    ∑ s ∈ P, 1 / (1 + |s - r|) ≤ 2 * (1 + Real.log (H + 1)) := by
  classical
  have hmaps : ∀ s ∈ P, ⌊|s - r|⌋₊ ∈ Finset.range (⌊H⌋₊ + 1) := by
    intro s hs
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (hP s hs))
  calc ∑ s ∈ P, 1 / (1 + |s - r|) ≤ ∑ s ∈ P, 1 / (1 + (⌊|s - r|⌋₊ : ℝ)) := by
        refine Finset.sum_le_sum (fun s _ => ?_)
        apply one_div_le_one_div_of_le (by positivity)
        linarith [Nat.floor_le (abs_nonneg (s - r))]
    _ = ∑ k ∈ Finset.range (⌊H⌋₊ + 1),
          ∑ s ∈ P.filter (fun s => ⌊|s - r|⌋₊ = k), 1 / (1 + (⌊|s - r|⌋₊ : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ k ∈ Finset.range (⌊H⌋₊ + 1),
          ((P.filter (fun s => ⌊|s - r|⌋₊ = k)).card : ℝ) * (1 / (1 + (k : ℝ))) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have : ∀ s ∈ P.filter (fun s => ⌊|s - r|⌋₊ = k),
            1 / (1 + (⌊|s - r|⌋₊ : ℝ)) = 1 / (1 + (k : ℝ)) := by
          intro s hs
          rw [(Finset.mem_filter.mp hs).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (⌊H⌋₊ + 1), 2 * (1 / (1 + (k : ℝ))) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_fiber_le_two P r hsep k
    _ = 2 * (harmonic (⌊H⌋₊ + 1) : ℝ) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [harmonic]
        push_cast
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [one_div, add_comm]
    _ ≤ 2 * (1 + Real.log (H + 1)) := by
        have h1 := harmonic_le_one_add_log (⌊H⌋₊ + 1)
        have h2 : Real.log ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (H + 1) := by
          apply Real.log_le_log (by positivity)
          push_cast
          linarith [Nat.floor_le hH]
        linarith

theorem row_sum_le (N C H : ℝ) (hC : 1 < C) (hN : 0 < N) (hH : 0 ≤ H) (P : Finset ℝ) (u : ℝ)
    (hP : ∀ x ∈ P, u ≤ x ∧ x ≤ u + H) (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|)
    (r : ℝ) (hr : r ∈ P) :
    ∑ s ∈ P, ‖gramSum N C (s - r)‖ ≤
      64 * C * (2 * N * (1 + Real.log (H + 1)) + P.card * √H) := by
  have hd : ∀ s ∈ P, |s - r| ≤ H := by
    intro s hs
    have h1 := hP s hs
    have h2 := hP r hr
    rw [abs_le]
    constructor <;> linarith
  have hsq : ∑ s ∈ P, √|s - r| ≤ P.card * √H := by
    have := Finset.sum_le_card_nsmul P (fun s => √|s - r|) (√H)
      (fun s hs => Real.sqrt_le_sqrt (hd s hs))
    rwa [nsmul_eq_mul] at this
  have hC0 : 0 ≤ 64 * C := by linarith
  calc ∑ s ∈ P, ‖gramSum N C (s - r)‖ ≤ ∑ s ∈ P, 64 * C * (N / (1 + |s - r|) + √|s - r|) :=
        Finset.sum_le_sum (fun s _ => gram_bound N C (s - r) hC hN)
    _ = ∑ s ∈ P, (64 * C * N * (1 / (1 + |s - r|)) + 64 * C * √|s - r|) :=
        Finset.sum_congr rfl (fun s _ => by ring)
    _ = 64 * C * N * ∑ s ∈ P, 1 / (1 + |s - r|) + 64 * C * ∑ s ∈ P, √|s - r| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 64 * C * N * (2 * (1 + Real.log (H + 1))) + 64 * C * (P.card * √H) :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_inv_sep_le P r H hH hd hsep) (by positivity))
          (mul_le_mul_of_nonneg_left hsq hC0)
    _ = 64 * C * (2 * N * (1 + Real.log (H + 1)) + P.card * √H) := by ring

theorem conj_exp_mul (s t : ℝ) (n : ℕ) :
    starRingEnd ℂ (Complex.exp (((-(s * Real.log n) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((((s - t) * Real.log n : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem subset_Icc_of_range {N C : ℝ} (hN : 0 < N) {S : Finset ℕ}
    (hS : ∀ n ∈ S, N < n ∧ (n : ℝ) ≤ C * N) : S ⊆ Finset.Icc (⌊N⌋₊ + 1) ⌊C * N⌋₊ := by
  intro n hn
  rw [Finset.mem_Icc]
  have h1 : ⌊N⌋₊ < n := (Nat.floor_lt hN.le).mpr (hS n hn).1
  exact ⟨h1, Nat.le_floor (hS n hn).2⟩

theorem local_count (N C H V : ℝ) (hC : 1 < C) (hN : 0 < N) (hH : 0 ≤ H) (hV0 : 0 ≤ V)
    (S : Finset ℕ) (hS : ∀ n ∈ S, N < n ∧ (n : ℝ) ≤ C * N) (c : ℕ → ℂ)
    (P : Finset ℝ) (u : ℝ) (hP : ∀ x ∈ P, u ≤ x ∧ x ≤ u + H)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|)
    (hV : ∀ t ∈ P, V ≤ ‖∑ n ∈ S, c n * Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I)‖) :
    (P.card : ℝ) * V ^ 2 ≤
      (∑ n ∈ S, ‖c n‖ ^ 2) * (64 * C * (2 * N * (1 + Real.log (H + 1)) + P.card * √H)) := by
  have hM0 : 0 ≤ 64 * C * (2 * N * (1 + Real.log (H + 1)) + P.card * √H) := by
    have : 0 ≤ Real.log (H + 1) := Real.log_nonneg (by linarith)
    have : 0 ≤ (P.card : ℝ) * √H := by positivity
    have : 0 ≤ C := by linarith
    positivity
  have hdual := gram_duality (subset_Icc_of_range hN hS) c
    (fun n t => Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I)) P _ hM0 (by
      intro r hr
      have := row_sum_le N C H hC hN hH P u hP hsep r hr
      refine le_trans (le_of_eq ?_) this
      refine Finset.sum_congr rfl (fun s _ => ?_)
      congr 1
      unfold gramSum
      exact Finset.sum_congr rfl (fun n _ => conj_exp_mul s r n))
  refine le_trans ?_ hdual
  calc (P.card : ℝ) * V ^ 2 = ∑ t ∈ P, V ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hV0 (hV t ht) 2)

theorem global_count (C lam : ℝ) (hC : 1 < C) (hlam : 0 < lam) (N T V a b : ℝ) (hN : 0 < N)
    (hT : 1 ≤ T) (hV : 0 < V) (hab : b - a ≤ lam * T)
    (S : Finset ℕ) (hS : ∀ n ∈ S, N < n ∧ (n : ℝ) ≤ C * N) (c : ℕ → ℂ)
    (hA : 0 < ∑ n ∈ S, ‖c n‖ ^ 2) (J : Finset ℝ) (hJ : ∀ x ∈ J, a ≤ x ∧ x ≤ b)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 ≤ |x - y|)
    (hVJ : ∀ t ∈ J, V ≤ ‖∑ n ∈ S, c n * Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * Complex.I)‖) :
    (J.card : ℝ) ≤ (1 + Real.log (lam * T + 1)) *
      (8 * (64 * C) * ((∑ n ∈ S, ‖c n‖ ^ 2) * N / V ^ 2) +
        16 * lam * (64 * C) ^ 3 * (T * (∑ n ∈ S, ‖c n‖ ^ 2) ^ 3 * N / V ^ 6)) := by
  classical
  set A := ∑ n ∈ S, ‖c n‖ ^ 2 with hA_def
  set K₁ := 64 * C with hK₁
  have hK₁0 : 0 < K₁ := by rw [hK₁]; linarith
  have hlT : 0 < lam * T := by positivity
  set H := (V ^ 2 / (2 * K₁ * A)) ^ 2 with hH_def
  have hH0 : 0 < H := by positivity
  set H' := min H (lam * T) with hH'_def
  have hH'0 : 0 < H' := lt_min hH0 hlT
  have hH'H : H' ≤ H := min_le_left _ _
  have hH'T : H' ≤ lam * T := min_le_right _ _
  have hsqH : √H = V ^ 2 / (2 * K₁ * A) := Real.sqrt_sq (by positivity)
  have hsq : K₁ * A * √H' ≤ V ^ 2 / 2 := by
    have h1 : √H' ≤ √H := Real.sqrt_le_sqrt hH'H
    rw [hsqH] at h1
    calc K₁ * A * √H' ≤ K₁ * A * (V ^ 2 / (2 * K₁ * A)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = V ^ 2 / 2 := by field_simp
  set ℓ := Real.log (lam * T + 1) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  set B₀ := 4 * A * K₁ * N * (1 + ℓ) / V ^ 2 with hB₀
  set m := ⌊(b - a) / H'⌋₊ with hm
  have hmaps : ∀ t ∈ J, ⌊(t - a) / H'⌋₊ ∈ Finset.range (m + 1) := by
    intro t ht
    rw [Finset.mem_range]
    refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
    exact div_le_div_of_nonneg_right (by linarith [(hJ t ht).2]) hH'0.le
  have hfib : ∀ j ∈ Finset.range (m + 1),
      ((J.filter (fun t => ⌊(t - a) / H'⌋₊ = j)).card : ℝ) ≤ B₀ := by
    intro j _
    set P := J.filter (fun t => ⌊(t - a) / H'⌋₊ = j) with hP_def
    have hPsub : P ⊆ J := Finset.filter_subset _ _
    have hPint : ∀ x ∈ P, a + j * H' ≤ x ∧ x ≤ a + j * H' + H' := by
      intro x hx
      rw [hP_def, Finset.mem_filter] at hx
      have hxa : 0 ≤ (x - a) / H' := div_nonneg (by linarith [(hJ x hx.1).1]) hH'0.le
      have f1 := Nat.floor_le hxa
      have f2 := Nat.lt_floor_add_one ((x - a) / H')
      rw [hx.2] at f1 f2
      have g1 := (le_div_iff₀ hH'0).mp f1
      have g2 := (div_lt_iff₀ hH'0).mp f2
      constructor <;> nlinarith
    have hloc := local_count N C H' V hC hN hH'0.le hV.le S hS c P (a + j * H') hPint
      (fun x hx y hy hxy => hsep x (hPsub hx) y (hPsub hy) hxy)
      (fun t ht => hVJ t (hPsub ht))
    rw [← hA_def, ← hK₁] at hloc
    have hlog : Real.log (H' + 1) ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
    have e1 : A * (K₁ * (2 * N * (1 + Real.log (H' + 1)) + P.card * √H')) =
        2 * A * K₁ * N * (1 + Real.log (H' + 1)) + P.card * (K₁ * A * √H') := by ring
    have e2 : (P.card : ℝ) * (K₁ * A * √H') ≤ P.card * (V ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have e3 : 2 * A * K₁ * N * (1 + Real.log (H' + 1)) ≤ 2 * A * K₁ * N * (1 + ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hB₀, le_div_iff₀ (by positivity)]
    nlinarith
  have hm1 : (m : ℝ) ≤ lam * T / H + 1 := by
    have h1 : (m : ℝ) ≤ lam * T / H' := by
      have : (m : ℝ) ≤ ⌊lam * T / H'⌋₊ := by
        exact_mod_cast Nat.floor_le_floor (div_le_div_of_nonneg_right hab hH'0.le)
      exact this.trans (Nat.floor_le (by positivity))
    refine h1.trans ?_
    rcases min_choice H (lam * T) with h | h
    · rw [hH'_def, h]
      linarith
    · rw [hH'_def, h, div_self hlT.ne']
      have : 0 ≤ lam * T / H := by positivity
      linarith
  have hcard : (J.card : ℝ) ≤ (m + 1) * B₀ := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ j ∈ Finset.range (m + 1), ((J.filter (fun t => ⌊(t - a) / H'⌋₊ = j)).card : ℝ)
        ≤ ∑ j ∈ Finset.range (m + 1), B₀ := Finset.sum_le_sum hfib
      _ = (m + 1) * B₀ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; push_cast; ring
  have hB₀0 : 0 ≤ B₀ := by positivity
  calc (J.card : ℝ) ≤ (m + 1) * B₀ := hcard
    _ ≤ (lam * T / H + 2) * B₀ := mul_le_mul_of_nonneg_right (by linarith) hB₀0
    _ = (1 + ℓ) * (8 * K₁ * (A * N / V ^ 2) + 16 * lam * K₁ ^ 3 * (T * A ^ 3 * N / V ^ 6)) := by
        rw [hB₀, hH_def]
        field_simp
        ring

end Selberg.LargeValues
