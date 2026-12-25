module

public import SelbergOrthogonality.Interpolation.KernelSigns

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem rpow_shift {M s s' ϖ : ℝ} (hM : 0 < M) (hss1 : s ≤ s' + 1) (hϖ : 0 ≤ ϖ)
    (hϖ1 : ϖ ≤ 1) : (M * exp s') ^ (-ϖ) ≤ exp 1 * (M * exp s) ^ (-ϖ) := by
  rw [mul_rpow hM.le (exp_pos _).le, mul_rpow hM.le (exp_pos _).le, ← exp_mul, ← exp_mul]
  have h : s' * -ϖ ≤ 1 + s * -ϖ := by nlinarith
  calc M ^ (-ϖ) * exp (s' * -ϖ) ≤ M ^ (-ϖ) * exp (1 + s * -ϖ) := by gcongr
    _ = exp 1 * (M ^ (-ϖ) * exp (s * -ϖ)) := by rw [exp_add]; ring

theorem combine {a b c f base x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 1 ≤ f)
    (hbase : 0 ≤ base) (hx : x ≤ a * f * base + b * base ∨ x ≤ c * base) : x ≤ (a + b + c) * f * base := by
  have h1 := mul_nonneg (mul_nonneg hb hbase) (sub_nonneg.2 hf)
  have h2 := mul_nonneg (mul_nonneg hc hbase) (sub_nonneg.2 hf)
  have h3 := mul_nonneg (mul_nonneg ha hbase) (by linarith : 0 ≤ f)
  have h4 := mul_nonneg hc hbase
  have h5 := mul_nonneg hb hbase
  rcases hx with hx | hx <;> nlinarith

theorem out_factor' {M T Z W₀ : ℝ} (hM : 1 ≤ M) (hT : 1 ≤ T) (hZ : M * T ≤ Z) (hW₀ : 1 ≤ W₀) :
    M * M * T ^ 3 * (W₀ * √Z) ^ (-14 : ℝ) ≤ 1 := by
  have hMT : 1 ≤ M * T := one_le_mul_of_one_le_of_one_le hM hT
  have hZ1 : 1 ≤ Z := hMT.trans hZ
  have h0 : 0 < W₀ * √Z := by positivity
  have h7 : (M * T) ^ 7 ≤ (W₀ * √Z) ^ 14 := by
    have e : (W₀ * √Z) ^ 14 = W₀ ^ 14 * (√Z ^ 2) ^ 7 := by ring
    rw [e, Real.sq_sqrt (by linarith)]
    calc (M * T) ^ 7 ≤ Z ^ 7 := pow_le_pow_left₀ (by linarith) hZ 7
      _ ≤ W₀ ^ 14 * Z ^ 7 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hW₀)
  have hp : M * M * T ^ 3 ≤ (M * T) ^ 7 := by
    have h1 : M * M ≤ M ^ 7 := by
      rw [← sq]; exact pow_le_pow_right₀ hM (by norm_num)
    have h2 : T ^ 3 ≤ T ^ 7 := pow_le_pow_right₀ hT (by norm_num)
    rw [mul_pow]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [rpow_neg h0.le, show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [mul_inv_le_iff₀ (by positivity), one_mul]
  exact hp.trans h7

theorem T_le_mn {M Bs T : ℝ} (hM : 0 < M) (hBs : 1 ≤ Bs) (hBsM : Bs ≤ M) (hT : 1 ≤ T) :
    T ≤ min ((Bs / M * T) ^ 2) (Bs / M * T) * M ^ 2 := by
  have hl : 0 < Bs / M := by positivity
  have hl1 : Bs / M ≤ 1 := (div_le_one hM).mpr hBsM
  have h := KernelFamily.T_le_min hl hl1 hT
  have hmn : 0 ≤ min ((Bs / M * T) ^ 2) (Bs / M * T) := le_min (by positivity) (by positivity)
  have hl2 : 1 / M ^ 2 ≤ (Bs / M) ^ 2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  calc T ≤ min ((Bs / M * T) ^ 2) (Bs / M * T) / (Bs / M) ^ 2 := h
    _ ≤ min ((Bs / M * T) ^ 2) (Bs / M * T) / (1 / M ^ 2) :=
        div_le_div_of_nonneg_left hmn (by positivity) hl2
    _ = _ := by field_simp

namespace KernelFamily

variable {F : KernelFamily} {Cb K₀ : ℝ}

theorem del2_in (hF : F.Good Cb K₀) {k : ℕ} {M Bs y m : ℝ} (hM : 0 < M) (hBs : 0 < Bs) (hy : 0 < y)
    (hm : M ≤ m) :
    ‖F.del2 k Bs y m‖ ≤ 18 * (Cb * (M * y) ^ (-F.ϖ) * F.B k) * min ((Bs / M * F.T k) ^ 2) (Bs / M * F.T k) := by
  have hm0 : 0 < m := hM.trans_le hm
  have h := F.del2_le (k := k) (G := Cb * (M * y) ^ (-F.ϖ) * F.B k) hBs hy hm0 (hF.one_le_T k)
    (fun t ht => hF.inB (by positivity) (by nlinarith [ht.1]))
  refine h.trans (mul_le_mul_of_nonneg_left (min_mono (mul_nonneg (div_nonneg hBs.le hm0.le)
    (by linarith [hF.one_le_T k])) ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hBs.le hM hm) (by linarith [hF.one_le_T k])
  · have := hF.Cb_pos; have := hF.B_pos k; positivity

theorem del2_out (hF : F.Good Cb K₀) {k : ℕ} {M Bs y m W : ℝ} (hM : 0 < M) (hBs : 0 < Bs) (hBsM : Bs ≤ M)
    (hy : 0 < y) (hm : M ≤ m) (hm2 : m ≤ 2 * M) (hW : 3 ≤ W) (hWK : K₀ ≤ W)
    (hlog : 2 * W ≤ |log (M * y) - F.c k|) :
    ‖F.del2 k Bs y m‖ ≤ 18 * (Cb * (M * y) ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W ^ (-14 : ℝ)) *
      min ((Bs / M * F.T k) ^ 2) (Bs / M * F.T k) := by
  have hm0 : 0 < m := hM.trans_le hm
  have h := F.del2_le (k := k) (G := Cb * (M * y) ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W ^ (-14 : ℝ)) hBs hy hm0
    (hF.one_le_T k) (fun t ht => hF.outB (by positivity) (by nlinarith [ht.1]) (by linarith) hWK
      (log_window (by positivity) (by nlinarith [ht.1]) (by nlinarith [ht.2]) hW hlog))
  refine h.trans (mul_le_mul_of_nonneg_left (min_mono (mul_nonneg (div_nonneg hBs.le hm0.le)
    (by linarith [hF.one_le_T k])) ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hBs.le hM hm) (by linarith [hF.one_le_T k])
  · have := hF.Cb_pos; have := hF.B_pos k; have := hF.one_le_T k; positivity

theorem del2_shift (hF : F.Good Cb K₀) {k : ℕ} {M Bs m s s' : ℝ} (hM : 0 < M) (hBs : 0 < Bs)
    (hm : M ≤ m) (hss : s' ≤ s) (hss1 : s ≤ s' + 1) :
    ‖F.del2 k Bs (exp s) m - F.del2 k Bs (exp s') m‖ ≤
      10 * (exp 1 * Cb * (M * exp s) ^ (-F.ϖ) * F.B k * F.T k) * |s - s'| := by
  have hm0 : 0 < m := hM.trans_le hm
  refine F.del2_shift_y hBs hm0 (fun σ hσ t ht => ?_)
  rw [Set.uIcc_of_ge hss] at hσ
  have hv : M * exp s' ≤ t * exp σ :=
    mul_le_mul (hm.trans ht.1) (exp_le_exp.mpr hσ.1) (exp_pos _).le (by linarith [ht.1])
  have h1 := (hF.inB (k := k) (by positivity) hv).1
  have h2 := rpow_shift hM hss1 hF.ϖ_nonneg hF.ϖ_le
  have := hF.Cb_pos; have := hF.B_pos k; have := hF.one_le_T k
  calc ‖F.K₁ k (t * exp σ)‖ ≤ Cb * (M * exp s') ^ (-F.ϖ) * F.B k * F.T k := h1
    _ ≤ Cb * (exp 1 * (M * exp s) ^ (-F.ϖ)) * F.B k * F.T k := by gcongr
    _ = _ := by ring

end KernelFamily

open KernelFamily

theorem ksum2_problem {ι : Type} [Fintype ι] {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {Cb K₀ : ℝ} (hCb : 0 < Cb) (hK₀ : 0 ≤ K₀) (Bs : ℕ → ℝ)
    (hBs : ∀ M : ℕ, 1 ≤ M → 1 ≤ Bs M ∧ Bs M ≤ M) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * ε₁ / 8)) →
      ∀ F : KernelFamily, F.Good Cb K₀ →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
        ∀ ε, P.Satisfied ε → ∀ i μ k (y : ℝ), 0 < y →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) * F.del2 k (Bs (2 ^ μ)) y m‖ ≤
            C * ((2 : ℝ) ^ μ * F.T k) ^ ε₁ * √((2 : ℝ) ^ μ) * ((2 : ℝ) ^ μ * y) ^ (-F.ϖ) * F.B k *
              min ((Bs (2 ^ μ) / 2 ^ μ * F.T k) ^ 2) (Bs (2 ^ μ) / 2 ^ μ * F.T k) := by
  classical
  obtain ⟨k', hk0, hk⟩ := exists_k_budget hε₁ 7
  set A : ℝ := C₀ * 2 ^ (3 * ε₁ / 8) with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨K, hK, hK'⟩ := sign_problem_of_tests hk0 (show 0 < 3 * ε₁ / 2 by positivity) hA
  set W₀ : ℝ := K₀ + 3 with hW₀def
  have hW₀ : 3 ≤ W₀ := by simp only [W₀]; linarith
  set D₀ : ℝ := 64 * (Fintype.card ι * (64 * W₀ + 2))
  have hD₀ : 0 ≤ D₀ := by positivity
  set c : ℝ := β / (D₀ + 1)
  have hc : 0 < c := by positivity
  obtain ⟨C₁, hC₁, hratio⟩ := exists_C1 hK hk0 hc
  refine ⟨36 * exp 1 * C₁ * Cb + 10 * exp 1 * A * Cb + 18 * A * Cb, by positivity, fun A₀ hA₀ F hF => ?_⟩
  have hϖ0 := hF.ϖ_nonneg
  have hϖ1 := hF.ϖ_le
  let Z (n : ℕ × ℕ) : ℝ := (2 : ℝ) ^ n.1 * F.T n.2
  have hZ1 : ∀ n, 1 ≤ Z n := fun n => one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (hF.one_le_T n.2)
  let N (n : ℕ × ℕ) : ℕ := ⌈Z n⌉₊ ^ 4
  have hN : ∀ n, 0 < N n := fun n => by
    have : 0 < ⌈Z n⌉₊ := Nat.ceil_pos.mpr (by linarith [hZ1 n])
    positivity
  let W (n : ℕ × ℕ) : ℝ := W₀ * √(Z n)
  let Q (n : ℕ × ℕ) : ℕ := ⌈4 * W n * N n⌉₊
  let lo (n : ℕ × ℕ) : ℝ := F.c n.2 - log ((2 : ℝ) ^ n.1) - 2 * W n
  let sq (n : ℕ × ℕ) (q : ℕ) : ℝ := lo n + q / N n
  let mn (n : ℕ × ℕ) : ℝ := min ((Bs (2 ^ n.1) / 2 ^ n.1 * F.T n.2) ^ 2) (Bs (2 ^ n.1) / 2 ^ n.1 * F.T n.2)
  let Nrm (n : ℕ × ℕ) (q : ℕ) : ℝ := 18 * (Cb * ((2 : ℝ) ^ n.1 * exp (sq n q)) ^ (-F.ϖ) * F.B n.2) * mn n
  have hBs' : ∀ μ : ℕ, 1 ≤ Bs (2 ^ μ) ∧ Bs (2 ^ μ) ≤ (2 : ℝ) ^ μ := fun μ => by
    have := hBs (2 ^ μ) (Nat.one_le_two_pow)
    push_cast at this
    exact this
  have hmn : ∀ n, 0 < mn n := fun n => by
    have := (hBs' n.1).1; have := hF.one_le_T n.2
    simp only [mn]; refine lt_min (by positivity) (by positivity)
  have hNrm : ∀ n q, 0 < Nrm n q := fun n q => by
    have := hF.B_pos n.2; have := hmn n; simp only [Nrm]; positivity
  let J (n : ℕ × ℕ) := ι × Fin (Q n + 1)
  let R : (Σ n, J n) → SignTest := fun x =>
    { scale := 2 ^ x.1.1
      start := 2 ^ x.1.1
      length := 2 ^ x.1.1
      scale_pos := by positivity
      start_ge := le_rfl
      end_le := by omega
      coeff := fun m => A₀ x.2.1 m * (F.del2 x.1.2 (Bs (2 ^ x.1.1)) (exp (sq x.1 x.2.2)) m / Nrm x.1 x.2.2) }
  let T : (Σ n, J n) → ℝ := fun x => C₁ * Z x.1 ^ ε₁ * √((2 : ℝ) ^ x.1.1 + 1)
  have hT : ∀ x, 0 < T x := fun x => by have := hZ1 x.1; simp only [T]; positivity
  have hcoef : ∀ x n, n ∈ Ico (R x).start ((R x).start + (R x).length) →
      ‖(R x).coeff n‖ ≤ A * ((R x).scale : ℝ) ^ (3 * ε₁ / 2 / 4) := by
    intro x n hn
    have hn' := mem_Ico.mp hn
    simp only [R] at hn' ⊢
    have hMn : 2 ^ x.1.1 ≤ n := hn'.1
    have hn2 : n < 2 * 2 ^ x.1.1 := by omega
    have hpos : 0 < n := (Nat.pos_of_ne_zero (by positivity)).trans_le hMn
    have hMr : ((2 ^ x.1.1 : ℕ) : ℝ) = (2 : ℝ) ^ x.1.1 := by push_cast; rfl
    have hMn' : (2 : ℝ) ^ x.1.1 ≤ n := by rw [← hMr]; exact_mod_cast hMn
    have hw : ‖F.del2 x.1.2 (Bs (2 ^ x.1.1)) (exp (sq x.1 x.2.2)) n / Nrm x.1 x.2.2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hNrm _ _).le, div_le_one (hNrm _ _)]
      exact del2_in hF (by positivity) (by linarith [(hBs' x.1.1).1]) (exp_pos _) hMn'
    rw [norm_mul, show 3 * ε₁ / 2 / 4 = 3 * ε₁ / 8 by ring]
    have hle : (n : ℝ) ≤ 2 * ((2 ^ x.1.1 : ℕ) : ℝ) := by exact_mod_cast hn2.le
    calc ‖A₀ x.2.1 n‖ * ‖F.del2 x.1.2 (Bs (2 ^ x.1.1)) (exp (sq x.1 x.2.2)) n / Nrm x.1 x.2.2‖
        ≤ (C₀ * (n : ℝ) ^ (3 * ε₁ / 8)) * 1 := mul_le_mul (hA₀ _ n hpos) hw (norm_nonneg _) (by positivity)
      _ ≤ C₀ * (2 * ((2 ^ x.1.1 : ℕ) : ℝ)) ^ (3 * ε₁ / 8) := by
          rw [mul_one]; gcongr
      _ = A * ((2 ^ x.1.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8) := by
          rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
  have hbudget : ∀ x, (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k' / T x ^ (2 * k') ≤
      c / Z x.1 ^ (7 + 1) := by
    intro x
    show (K * ((2 ^ x.1.1 : ℕ) : ℝ) ^ (3 * ε₁ / 2) * ((2 ^ x.1.1 : ℕ) : ℝ)) ^ k' / T x ^ (2 * k') ≤ _
    push_cast
    have hsZ : (2 : ℝ) ^ x.1.1 ≤ Z x.1 := le_mul_of_one_le_right (by positivity) (hF.one_le_T _)
    have h := budget_term (K := K) (C₁ := C₁) (M := Z x.1) (h := (2 : ℝ) ^ x.1.1) (k := k') (m := 7)
      (hZ1 x.1) (by positivity) hK hC₁ hε₁ hk
    have hTx := hT x
    have hZx := hZ1 x.1
    calc (K * ((2 : ℝ) ^ x.1.1) ^ (3 * ε₁ / 2) * (2 : ℝ) ^ x.1.1) ^ k' / T x ^ (2 * k')
        ≤ (K * Z x.1 ^ (3 * ε₁ / 2) * (2 : ℝ) ^ x.1.1) ^ k' / T x ^ (2 * k') := by
          gcongr
      _ ≤ (K / C₁ ^ 2) ^ k' / Z x.1 ^ (7 + 1) := h
      _ ≤ c / Z x.1 ^ (7 + 1) := by
          gcongr
  have hb0 : ∀ x, 0 ≤ (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k' / T x ^ (2 * k') :=
    fun x => by have := hT x; positivity
  have hdg := double_geom hF.one_le_T hF.T_ge
  let g (n : ℕ × ℕ) : ℝ := c * (Fintype.card ι * (64 * W₀ + 2)) * (1 / ((2 : ℝ) ^ n.1 * F.T n.2) ^ 3)
  have hg : Summable g := hdg.1.mul_left _
  have hfib : ∀ n, ∑ j : J n, (K * ((R ⟨n, j⟩).scale : ℝ) ^ (3 * ε₁ / 2) * (R ⟨n, j⟩).length) ^ k' /
      T ⟨n, j⟩ ^ (2 * k') ≤ g n := by
    intro n
    have hZn := hZ1 n
    calc _ ≤ ∑ _j : J n, c / Z n ^ (7 + 1) := sum_le_sum fun j _ => hbudget ⟨n, j⟩
      _ = (Fintype.card ι * (Q n + 1 : ℕ)) * (c / Z n ^ (7 + 1)) := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
      _ ≤ (Fintype.card ι * ((64 * W₀ + 2) * Z n ^ 5)) * (c / Z n ^ (7 + 1)) := by
          gcongr
          have h := grid_count (W₀ := W₀) (by linarith) hZn
          exact_mod_cast h
      _ = g n := by
          have hZ0 : (0 : ℝ) < (2 : ℝ) ^ n.1 * F.T n.2 := lt_of_lt_of_le one_pos hZn
          have hT0 : 0 < F.T n.2 := by linarith [hF.one_le_T n.2]
          change (Fintype.card ι * ((64 * W₀ + 2) * ((2 : ℝ) ^ n.1 * F.T n.2) ^ 5)) *
            (c / ((2 : ℝ) ^ n.1 * F.T n.2) ^ (7 + 1)) = _
          simp only [g]
          field_simp
          ring
  obtain ⟨hsum, htot⟩ := sigma_budget _ hb0 g hg hfib
  obtain ⟨P, hPb, hPgood⟩ := hK' R T hcoef hT hsum
  refine ⟨_, P, ?_, fun ε hε i μ k y hy => ?_⟩
  · simp only [hPb]
    refine htot.trans ?_
    rw [tsum_mul_left]
    calc c * (Fintype.card ι * (64 * W₀ + 2)) * ∑' n : ℕ × ℕ, 1 / ((2 : ℝ) ^ n.1 * F.T n.2) ^ 3
        ≤ c * (Fintype.card ι * (64 * W₀ + 2)) * 64 := by gcongr; exact hdg.2
      _ = c * D₀ := by simp only [D₀]; ring
      _ ≤ β := by
          simp only [c]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  set n : ℕ × ℕ := (μ, k)
  set M : ℝ := (2 : ℝ) ^ μ with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  have hMr : ((2 ^ μ : ℕ) : ℝ) = M := by push_cast; rfl
  have hT1 := hF.one_le_T k
  have hB0 := hF.B_pos k
  have hZ : Z n = M * F.T k := rfl
  have hZn := hZ1 n
  set Bμ := Bs (2 ^ μ)
  have hBμ := hBs' μ
  set mnv := mn n
  have hmnv : 0 < mnv := hmn n
  set S : ℝ → ℂ := fun y => ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) * F.del2 k Bμ y m
  have hcoefm : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), ‖signedKernel ε m • A₀ i m‖ ≤ A * M := by
    intro m hm
    have hm' := mem_Ico.mp hm
    have hpos : 0 < m := (Nat.pos_of_ne_zero (by positivity)).trans_le hm'.1
    rw [norm_smul, norm_signedKernel, one_mul]
    have hle : (m : ℝ) ≤ 2 * M := by rw [← hMr]; exact_mod_cast hm'.2.le
    calc ‖A₀ i m‖ ≤ C₀ * (m : ℝ) ^ (3 * ε₁ / 8) := hA₀ i m hpos
      _ ≤ C₀ * (2 * M) ^ (3 * ε₁ / 8) := by gcongr
      _ = A * M ^ (3 * ε₁ / 8) := by rw [mul_rpow (by norm_num) hM0.le]; ring
      _ ≤ A * M := by
          gcongr
          calc M ^ (3 * ε₁ / 8) ≤ M ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hM1 (by linarith)
            _ = M := rpow_one M
  have hcard : ((Ico (2 ^ μ : ℕ) (2 * 2 ^ μ)).card : ℝ) = M := by
    rw [Nat.card_Ico, show 2 * 2 ^ μ - 2 ^ μ = 2 ^ μ by omega, hMr]
  have sum_bound : ∀ (w : ℕ → ℂ) (G : ℝ), (∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), ‖w m‖ ≤ G) →
      ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) * w m‖ ≤ A * M * M * G := by
    intro w G hw
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), ‖(signedKernel ε m • A₀ i m) * w m‖
        ≤ ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), A * M * G := sum_le_sum fun m hm => by
          rw [norm_mul]
          exact mul_le_mul (hcoefm m hm) (hw m hm) (norm_nonneg _) (by positivity)
      _ = A * M * M * G := by rw [sum_const, nsmul_eq_mul, hcard]; ring
  have hmem : ∀ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := by
    intro m hm
    have hm' := mem_Ico.mp hm
    constructor
    · rw [← hMr]; exact_mod_cast hm'.1
    · rw [← hMr]; exact_mod_cast hm'.2.le
  have hfin : 1 ≤ Z n ^ ε₁ * √M := one_le_mul_of_one_le_of_one_le (one_le_rpow hZn hε₁.le)
    (by rw [Real.one_le_sqrt]; exact hM1)
  have hbase : 0 ≤ (M * y) ^ (-F.ϖ) * F.B k * mnv := by positivity
  have key : ‖S y‖ ≤ (36 * exp 1 * C₁ * Cb + 10 * exp 1 * A * Cb + 18 * A * Cb) * (Z n ^ ε₁ * √M) *
      ((M * y) ^ (-F.ϖ) * F.B k * mnv) := by
    refine combine (by positivity) (by positivity) (by positivity) hfin hbase ?_
    have hWge : W₀ ≤ W n := le_mul_of_one_le_right (by linarith) (Real.one_le_sqrt.mpr hZn)
    by_cases hout : 2 * W n ≤ |log (M * y) - F.c k|
    · have hw := sum_bound (fun m => F.del2 k Bμ y m) _ (fun m hm => del2_out hF hM0
        (by linarith [hBμ.1]) hBμ.2 hy (hmem m hm).1 (hmem m hm).2 (by linarith) (by linarith) hout)
      refine Or.inr (hw.trans ?_)
      calc A * M * M * (18 * (Cb * (M * y) ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W n ^ (-14 : ℝ)) * mnv)
          = 18 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) * (M * M * F.T k ^ 3 * W n ^ (-14 : ℝ)) := by ring
        _ ≤ 18 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) * 1 :=
          mul_le_mul_of_nonneg_left (out_factor' hM1 hT1 le_rfl (by linarith)) (by positivity)
        _ = 18 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) := mul_one _
    · push Not at hout
      set s := log y
      have hys : y = exp s := (exp_log hy).symm
      have hlog : log (M * y) = log M + s := log_mul hM0.ne' hy.ne'
      have hrange : lo n ≤ s ∧ s ≤ lo n + 4 * W n := by
        rw [abs_lt, hlog] at hout
        simp only [lo]
        constructor <;> linarith
      obtain ⟨hq, hq1, hq2⟩ := grid_point (hN n) hrange.1 hrange.2
      set q := ⌊(s - lo n) * N n⌋₊
      have hNr : (1 : ℝ) / N n ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hN n)]; exact_mod_cast hN n
      have hsq : sq n q ≤ s := hq1
      have hsq1 : s ≤ sq n q + 1 / N n := hq2
      let x : Σ n, J n := ⟨n, i, ⟨q, hq⟩⟩
      have hx := hPgood ε hε x
      have heval : (R x).eval ε = S (exp (sq n q)) / Nrm n q := by
        simp only [SignTest.eval, R, x, S]
        rw [show 2 ^ μ + 2 ^ μ = 2 * 2 ^ μ by ring, Finset.sum_div]
        refine sum_congr rfl fun m _ => ?_
        rw [Complex.real_smul, Complex.real_smul]
        ring
      rw [heval, norm_div, Complex.norm_real, Real.norm_of_nonneg (hNrm n q).le,
        div_le_iff₀ (hNrm n q)] at hx
      have hgrid : ‖S (exp (sq n q))‖ ≤ 36 * exp 1 * C₁ * Cb * (Z n ^ ε₁ * √M) *
          ((M * y) ^ (-F.ϖ) * F.B k * mnv) := by
        refine hx.trans ?_
        have hr : (M * exp (sq n q)) ^ (-F.ϖ) ≤ exp 1 * (M * y) ^ (-F.ϖ) := by
          rw [hys]; exact rpow_shift hM0 (by linarith) hϖ0 hϖ1
        have hsq2 : √(M + 1) ≤ 2 * √M := by
          rw [show (2 : ℝ) * √M = √(4 * M) by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith)
        show C₁ * Z n ^ ε₁ * √(M + 1) * (18 * (Cb * (M * exp (sq n q)) ^ (-F.ϖ) * F.B k) * mnv) ≤ _
        calc C₁ * Z n ^ ε₁ * √(M + 1) * (18 * (Cb * (M * exp (sq n q)) ^ (-F.ϖ) * F.B k) * mnv)
            ≤ C₁ * Z n ^ ε₁ * (2 * √M) * (18 * (Cb * (exp 1 * (M * y) ^ (-F.ϖ)) * F.B k) * mnv) := by
              gcongr
          _ = 36 * exp 1 * C₁ * Cb * (Z n ^ ε₁ * √M) * ((M * y) ^ (-F.ϖ) * F.B k * mnv) := by ring
      have hshift : ‖S y - S (exp (sq n q))‖ ≤ 10 * exp 1 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) := by
        have hdiff : S y - S (exp (sq n q)) = ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ),
            (signedKernel ε m • A₀ i m) * (F.del2 k Bμ (exp s) m - F.del2 k Bμ (exp (sq n q)) m) := by
          simp only [S, ← hys, ← sum_sub_distrib, mul_sub]
        rw [hdiff]
        have hw := sum_bound (fun m => F.del2 k Bμ (exp s) m - F.del2 k Bμ (exp (sq n q)) m) _ (fun m hm => del2_shift hF hM0 (lt_of_lt_of_le one_pos hBμ.1) (hmem m hm).1 hsq
          (by linarith))
        refine hw.trans ?_
        have hss : |s - sq n q| ≤ 1 / N n := by rw [abs_of_nonneg (by linarith)]; linarith
        have hTm : F.T k ≤ mnv * M ^ 2 := T_le_mn hM0 hBμ.1 hBμ.2 hT1
        have hM4 : M ^ 4 ≤ (N n : ℝ) := by
          have : M ≤ Z n := le_mul_of_one_le_right hM0.le hT1
          calc M ^ 4 ≤ Z n ^ 4 := pow_le_pow_left₀ hM0.le this 4
            _ ≤ (⌈Z n⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 4
            _ = (N n : ℝ) := by simp only [N]; push_cast; rfl
        have hNp : (0 : ℝ) < N n := by exact_mod_cast hN n
        have hr : (M * exp s) ^ (-F.ϖ) = (M * y) ^ (-F.ϖ) := by rw [← hys]
        rw [hr]
        calc A * M * M * (10 * (exp 1 * Cb * (M * y) ^ (-F.ϖ) * F.B k * F.T k) * |s - sq n q|)
            ≤ A * M * M * (10 * (exp 1 * Cb * (M * y) ^ (-F.ϖ) * F.B k * (mnv * M ^ 2)) * (1 / N n)) := by
              gcongr
          _ = 10 * exp 1 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) * (M ^ 4 / N n) := by ring
          _ ≤ 10 * exp 1 * A * Cb * ((M * y) ^ (-F.ϖ) * F.B k * mnv) * 1 := by
              gcongr
              rw [div_le_one hNp]; exact hM4
          _ = _ := mul_one _
      have htot2 : ‖S y‖ ≤ ‖S (exp (sq n q))‖ + ‖S y - S (exp (sq n q))‖ := by
        have := norm_add_le (S (exp (sq n q))) (S y - S (exp (sq n q)))
        rwa [add_sub_cancel] at this
      exact Or.inl (htot2.trans (add_le_add hgrid hshift))
  refine key.trans (le_of_eq ?_)
  show _ * ((M * F.T k) ^ ε₁ * √M) * ((M * y) ^ (-F.ϖ) * F.B k *
    min ((Bμ / M * F.T k) ^ 2) (Bμ / M * F.T k)) = _
  ring

end Selberg.Interpolation
