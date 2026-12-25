module

public import SelbergOrthogonality.Interpolation.KernelSum2

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem theta_point {t : ℝ} {N : ℕ} (hN : 0 < N) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ⌊t * N⌋₊ < N + 1 ∧ (⌊t * N⌋₊ : ℝ) / N ≤ t ∧ t ≤ (⌊t * N⌋₊ : ℝ) / N + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ t * N := mul_nonneg h0 hN'.le
  have hf := Nat.floor_le ha
  have hf' := Nat.lt_floor_add_one (t * N)
  refine ⟨?_, ?_, ?_⟩
  · have : ⌊t * N⌋₊ ≤ N := Nat.floor_le_of_le (by nlinarith)
    omega
  · rw [div_le_iff₀ hN']; exact hf
  · rw [← add_div, le_div_iff₀ hN']; linarith

theorem grid_count2 {W₀ Z : ℝ} (hW₀ : 0 ≤ W₀) (hZ : 1 ≤ Z) :
    ((⌈4 * (W₀ * √Z) * (⌈Z⌉₊ ^ 4 : ℕ)⌉₊ : ℕ) + 1 : ℝ) * (((⌈Z⌉₊ ^ 4 : ℕ) : ℝ) + 1) ≤
      17 * (64 * W₀ + 2) * Z ^ 9 := by
  have h1 := grid_count hW₀ hZ
  have h2 : (((⌈Z⌉₊ ^ 4 : ℕ) : ℝ) + 1) ≤ 17 * Z ^ 4 := by
    have hc : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h4 : (⌈Z⌉₊ : ℝ) ^ 4 ≤ 16 * Z ^ 4 :=
      calc (⌈Z⌉₊ : ℝ) ^ 4 ≤ (Z + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4
        _ ≤ (2 * Z) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
        _ = 16 * Z ^ 4 := by ring
    have : 1 ≤ Z ^ 4 := one_le_pow₀ hZ
    push_cast
    linarith
  calc _ ≤ ((64 * W₀ + 2) * Z ^ 5) * (17 * Z ^ 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

theorem triple_geom {T : ℕ → ℝ} (hT1 : ∀ k, 1 ≤ T k) (hT : ∀ k, (2 : ℝ) ^ k ≤ 2 * T k) :
    Summable (fun n : (ℕ × ℕ) × ℕ => 1 / ((2 : ℝ) ^ n.1.1 * T n.1.2) ^ 3 * (1 / 8 : ℝ) ^ n.2) ∧
      ∑' n : (ℕ × ℕ) × ℕ, 1 / ((2 : ℝ) ^ n.1.1 * T n.1.2) ^ 3 * (1 / 8 : ℝ) ^ n.2 ≤ 128 := by
  obtain ⟨h1, h2⟩ := double_geom hT1 hT
  have hg : Summable (fun a : ℕ => (1 / 8 : ℝ) ^ a) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf0 : ∀ n : ℕ × ℕ, 0 ≤ 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3 := fun n => by
    have := hT1 n.2; positivity
  have hs := h1.mul_of_nonneg hg hf0 (fun _ => by positivity)
  refine ⟨hs, ?_⟩
  rw [← h1.tsum_mul_tsum hg hs, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∑' n : ℕ × ℕ, 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3 := tsum_nonneg hf0
  have e : (1 - (1 / 8 : ℝ))⁻¹ = 8 / 7 := by norm_num
  rw [e]
  linarith

theorem lamT_le {X H T : ℝ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hT : 1 ≤ T) :
    H / X * T ≤ min ((H / X * T) ^ 2) (H / X * T) * X := by
  have hX0 : 0 < X := by linarith
  set l := H / X * T with hl
  have hlX : l * X = H * T := by rw [hl]; field_simp
  have hl1 : 1 ≤ l * X := by rw [hlX]; nlinarith
  have hl0 : 0 < l := by rw [hl]; positivity
  rcases le_total l 1 with h | h
  · rw [min_eq_left (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hl1 hl0.le]
  · rw [min_eq_right (by nlinarith)]
    nlinarith

theorem prod_le {M X y m t : ℝ} (hM : 0 < M) (hX : 0 < X) (hy : 0 < y) (hm : M ≤ m) (ht : X ≤ t) :
    M * X * y ≤ m * y * t := by
  have : M * X ≤ m * t := mul_le_mul hm ht hX.le (by linarith)
  nlinarith

theorem prod_le4 {M X y m t : ℝ} (hM : 0 ≤ M) (_hX : 0 ≤ X) (hy : 0 < y) (_hm0 : 0 ≤ m) (hm : m ≤ 2 * M)
    (ht0 : 0 ≤ t) (ht : t ≤ 2 * X) : m * y * t ≤ 4 * (M * X * y) := by
  have : m * t ≤ (2 * M) * (2 * X) := mul_le_mul hm ht ht0 (by linarith)
  nlinarith

theorem fib_bound {Pa MT cntr Dc Cp : ℝ} {a : ℕ} (hPa : (2 : ℝ) ^ a ≤ Pa) (hMT : 1 ≤ MT)
    (hcnt : cntr ≤ Cp * Pa) (hDc : 0 ≤ Dc) (hCp : 0 < Cp) (_hcntr : 0 ≤ cntr) :
    cntr * (Dc / (MT * Pa) ^ 4) ≤ Cp * Dc * (1 / MT ^ 3 * (1 / 8 : ℝ) ^ a) := by
  have hP1 : 1 ≤ Pa := (one_le_pow₀ (by norm_num)).trans hPa
  have h8 : (8 : ℝ) ^ a ≤ Pa ^ 3 := by
    calc (8 : ℝ) ^ a = ((2 : ℝ) ^ a) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ Pa ^ 3 := pow_le_pow_left₀ (by positivity) hPa 3
  have hM4 : MT ^ 3 ≤ MT ^ 4 := pow_le_pow_right₀ hMT (by norm_num)
  have hP0 : 0 < Pa := by linarith
  have hM0 : 0 < MT := by linarith
  calc cntr * (Dc / (MT * Pa) ^ 4) ≤ (Cp * Pa) * (Dc / (MT * Pa) ^ 4) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = Cp * Dc / (MT ^ 4 * Pa ^ 3) := by field_simp
    _ ≤ Cp * Dc / (MT ^ 3 * 8 ^ a) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hM4 h8 (by positivity) (by positivity))
    _ = Cp * Dc * (1 / MT ^ 3 * (1 / 8 : ℝ) ^ a) := by rw [one_div_pow]; field_simp

theorem norm_three {a b c : ℂ} : ‖c‖ ≤ ‖a‖ + ‖b - a‖ + ‖c - b‖ := by
  have h1 := norm_add_le a (b - a)
  have h2 := norm_add_le b (c - b)
  rw [add_sub_cancel] at h1 h2
  linarith

theorem sum3 {g1 g2 g3 a b1 b2 f base : ℝ} (h1 : g1 ≤ a * f * base) (h2 : g2 ≤ b1 * base)
    (h3 : g3 ≤ b2 * base) : g1 + g2 + g3 ≤ a * f * base + (b1 + b2) * base := by
  have := add_le_add (add_le_add h1 h2) h3
  linarith

namespace KernelFamily

variable {F : KernelFamily} {Cb K₀ : ℝ}

theorem sec1_in (hF : F.Good Cb K₀) {k : ℕ} {M X H y x m : ℝ} (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (hy : 0 < y) (hm : M ≤ m) (hx : x ∈ Set.Icc X (X + H)) :
    ‖F.sec1 k X H y x m‖ ≤ 2 * (Cb * (M * X * y) ^ (-F.ϖ) * F.B k) *
      min ((H / X * F.T k) ^ 2) (H / X * F.T k) :=
  F.sec1_le hX hH (mul_pos (hM.trans_le hm) hy) hx (hF.one_le_T k)
    (fun t ht => hF.inB (by positivity) (prod_le hM hX hy hm ht.1))

theorem sec1_out (hF : F.Good Cb K₀) {k : ℕ} {M X H y x m W : ℝ} (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (hHX : H ≤ X) (hy : 0 < y) (hm : M ≤ m) (hm2 : m ≤ 2 * M) (hx : x ∈ Set.Icc X (X + H))
    (hW : 3 ≤ W) (hWK : K₀ ≤ W) (hlog : 2 * W ≤ |log (M * X * y) - F.c k|) :
    ‖F.sec1 k X H y x m‖ ≤ 2 * (Cb * (M * X * y) ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W ^ (-14 : ℝ)) *
      min ((H / X * F.T k) ^ 2) (H / X * F.T k) :=
  F.sec1_le hX hH (mul_pos (hM.trans_le hm) hy) hx (hF.one_le_T k)
    (fun t ht => hF.outB (by positivity) (prod_le hM hX hy hm ht.1) (by linarith) hWK
      (log_window (by positivity) (prod_le hM hX hy hm ht.1)
        (prod_le4 hM.le hX.le hy (by linarith) hm2 (by linarith [ht.1]) (by linarith [ht.2])) hW hlog))

theorem sec1_sy (hF : F.Good Cb K₀) {k : ℕ} {M X H x m s s' : ℝ} (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (hHX : H ≤ X) (hm : M ≤ m) (hx : x ∈ Set.Icc X (X + H)) (hss : s' ≤ s) (hss1 : s ≤ s' + 1) :
    ‖F.sec1 k X H (exp s) x m - F.sec1 k X H (exp s') x m‖ ≤
      3 * (exp 1 * Cb * (M * X * exp s) ^ (-F.ϖ) * F.B k * F.T k ^ 2) * |s - s'| := by
  refine F.sec1_shift_y hX hH hHX (hM.trans_le hm) hx (fun σ hσ t ht => ?_)
  rw [Set.uIcc_of_ge hss] at hσ
  have hv : M * X * exp s' ≤ m * t * exp σ := by
    have h1 : M * X ≤ m * t := mul_le_mul hm ht.1 hX.le (by linarith)
    exact mul_le_mul h1 (exp_le_exp.mpr hσ.1) (exp_pos _).le (by nlinarith [ht.1])
  have h1 := hF.inB (k := k) (by positivity) hv
  have h2 := rpow_shift (mul_pos hM hX) hss1 hF.ϖ_nonneg hF.ϖ_le
  have := hF.Cb_pos; have := hF.B_pos k; have hT := hF.one_le_T k
  have h3 : Cb * (M * X * exp s') ^ (-F.ϖ) * F.B k * F.T k ^ 2 ≤
      exp 1 * Cb * (M * X * exp s) ^ (-F.ϖ) * F.B k * F.T k ^ 2 := by
    calc _ ≤ Cb * (exp 1 * (M * X * exp s) ^ (-F.ϖ)) * F.B k * F.T k ^ 2 := by gcongr
      _ = _ := by ring
  exact ⟨h1.1.trans ((by gcongr; nlinarith : _ ≤ Cb * (M * X * exp s') ^ (-F.ϖ) * F.B k * F.T k ^ 2).trans h3),
    h1.2.trans h3⟩

theorem sec1_sx (hF : F.Good Cb K₀) {k : ℕ} {M X H y x x' m : ℝ} (hM : 0 < M) (hX : 0 < X) (hH : 0 < H)
    (hy : 0 < y) (hm : M ≤ m) (hx : x ∈ Set.Icc X (X + H)) (hx' : x' ∈ Set.Icc X (X + H)) :
    ‖F.sec1 k X H y x m - F.sec1 k X H y x' m‖ ≤
      2 * (Cb * (M * X * y) ^ (-F.ϖ) * F.B k * F.T k / X) * |x - x'| :=
  F.sec1_shift_x hX hH (mul_pos (hM.trans_le hm) hy) hx hx' (hF.one_le_T k)
    (fun t ht => (hF.inB (by positivity) (prod_le hM hX hy hm ht.1)).1)

end KernelFamily

open KernelFamily

private theorem grid_taylor_derivative_bound {M X T : ℝ} (hM : 1 ≤ M) (hX : 1 ≤ X) (hT : 1 ≤ T) :
    M ^ 2 * X ^ 2 * T ≤ (M * X * T) ^ 4 := by
  have hMT : 1 ≤ M * X * T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM hX) hT
  calc M ^ 2 * X ^ 2 * T ≤ M ^ 2 * X ^ 2 * T ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = (M * X * T) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_right₀ hMT (by norm_num)

private theorem grid_taylor_frequency_bound {X H T : ℝ} (hX : 0 < X) (hH : 1 ≤ H)
    (hHX : H ≤ X) (hT : 1 ≤ T) :
    T ^ 2 ≤ min ((H / X * T) ^ 2) (H / X * T) * X ^ 2 * T := by
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (T_le_mn hX hH hHX hT) (by linarith)

theorem ksum1_problem {ι : Type} [Fintype ι] {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1)
    {C₀ : ℝ} (hC₀ : 0 < C₀) {Cb K₀ : ℝ} (hCb : 0 < Cb) (hK₀ : 0 ≤ K₀) {Cp : ℝ} (hCp : 0 < Cp)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * ε₁ / 8)) →
      ∀ F : KernelFamily, F.Good Cb K₀ → ∀ (Pa : ℕ → ℝ) (cnt : ℕ → ℕ) (X H : ℕ → ℕ → ℝ),
      (∀ a, (2 : ℝ) ^ a ≤ Pa a) → (∀ a, (cnt a : ℝ) ≤ Cp * Pa a) →
      (∀ a j, j < cnt a → Pa a ≤ X a j ∧ 1 ≤ H a j ∧ H a j ≤ X a j) →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
        ∀ ε, P.Satisfied ε → ∀ i μ k a j, j < cnt a → ∀ y x : ℝ, 0 < y →
          x ∈ Set.Icc (X a j) (X a j + H a j) →
          ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), (signedKernel ε m • A₀ i m) *
              F.sec1 k (X a j) (H a j) y x m‖ ≤
            C * ((2 : ℝ) ^ μ * X a j * F.T k) ^ ε₁ * √((2 : ℝ) ^ μ) * ((2 : ℝ) ^ μ * X a j * y) ^ (-F.ϖ) *
              F.B k * min ((H a j / X a j * F.T k) ^ 2) (H a j / X a j * F.T k) := by
  classical
  obtain ⟨k', hk0, hk⟩ := exists_k_budget hε₁ 12
  set A : ℝ := C₀ * 2 ^ (3 * ε₁ / 8) with hAdef
  have hA : 0 < A := by positivity
  obtain ⟨K, hK, hK'⟩ := sign_problem_of_tests hk0 (show 0 < 3 * ε₁ / 2 by positivity) hA
  set W₀ : ℝ := K₀ + 3 with hW₀def
  have hW₀ : 3 ≤ W₀ := by simp only [W₀]; linarith
  set Dg : ℝ := 17 * (64 * W₀ + 2) with hDg
  have hDg0 : 0 ≤ Dg := by positivity
  set D₁ : ℝ := 128 * (Cp * (Fintype.card ι * Dg))
  have hD₁ : 0 ≤ D₁ := by positivity
  set c : ℝ := β / (D₁ + 1)
  have hc : 0 < c := by positivity
  obtain ⟨C₁, hC₁, hratio⟩ := exists_C1 hK hk0 hc
  refine ⟨4 * exp 1 * C₁ * Cb + (3 * exp 1 * A * Cb + 2 * A * Cb) + 2 * A * Cb, by positivity,
    fun A₀ hA₀ F hF Pa cnt X H hPa hcnt hXH => ?_⟩
  have hϖ0 := hF.ϖ_nonneg
  have hϖ1 := hF.ϖ_le
  have hX1 : ∀ a j, j < cnt a → 1 ≤ X a j := fun a j hj =>
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ((hPa a).trans (hXH a j hj).1)
  let Mv (n : (ℕ × ℕ) × ℕ) : ℝ := (2 : ℝ) ^ n.1.1
  let Z (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℝ := Mv n * X n.2 j * F.T n.1.2
  have hZ1 : ∀ n j, j < cnt n.2 → 1 ≤ Z n j := fun n j hj =>
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (hX1 n.2 j hj)) (hF.one_le_T n.1.2)
  let N (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℕ := ⌈Z n j⌉₊ ^ 4
  have hN : ∀ n j, j < cnt n.2 → 0 < N n j := fun n j hj => by
    have : 0 < ⌈Z n j⌉₊ := Nat.ceil_pos.mpr (by linarith [hZ1 n j hj])
    positivity
  let W (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℝ := W₀ * √(Z n j)
  let Q (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℕ := ⌈4 * W n j * N n j⌉₊
  let lo (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℝ := F.c n.1.2 - log (Mv n * X n.2 j) - 2 * W n j
  let sq (n : (ℕ × ℕ) × ℕ) (j q : ℕ) : ℝ := lo n j + q / N n j
  let xr (n : (ℕ × ℕ) × ℕ) (j r : ℕ) : ℝ := X n.2 j + H n.2 j * ((r : ℝ) / N n j)
  let mn (n : (ℕ × ℕ) × ℕ) (j : ℕ) : ℝ :=
    min ((H n.2 j / X n.2 j * F.T n.1.2) ^ 2) (H n.2 j / X n.2 j * F.T n.1.2)
  let Nrm (n : (ℕ × ℕ) × ℕ) (j q : ℕ) : ℝ :=
    2 * (Cb * (Mv n * X n.2 j * exp (sq n j q)) ^ (-F.ϖ) * F.B n.1.2) * mn n j
  have hmn : ∀ n j, j < cnt n.2 → 0 < mn n j := fun n j hj => by
    have := hX1 n.2 j hj; have := (hXH n.2 j hj).2.1; have := hF.one_le_T n.1.2
    simp only [mn]; refine lt_min (by positivity) (by positivity)
  have hNrm : ∀ n j q, j < cnt n.2 → 0 < Nrm n j q := fun n j q hj => by
    have := hF.B_pos n.1.2; have := hmn n j hj; have := hX1 n.2 j hj; simp only [Nrm, Mv]; positivity
  have hxr : ∀ n j (r : ℕ), j < cnt n.2 → r ≤ N n j → xr n j r ∈ Set.Icc (X n.2 j) (X n.2 j + H n.2 j) := by
    intro n j r hj hr
    have hNp : (0 : ℝ) < N n j := by exact_mod_cast hN n j hj
    have hH0 : 0 ≤ H n.2 j := by linarith [(hXH n.2 j hj).2.1]
    have h0 : 0 ≤ (r : ℝ) / N n j := by positivity
    have h1 : (r : ℝ) / N n j ≤ 1 := (div_le_one hNp).mpr (by exact_mod_cast hr)
    simp only [xr]
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg hH0 h0)
    · exact add_le_add_right ((mul_le_mul_of_nonneg_left h1 hH0).trans_eq (mul_one _)) _
  let J (n : (ℕ × ℕ) × ℕ) := Σ j : Fin (cnt n.2), ι × Fin (Q n j + 1) × Fin (N n j + 1)
  let R : (Σ n, J n) → SignTest := fun x =>
    { scale := 2 ^ x.1.1.1
      start := 2 ^ x.1.1.1
      length := 2 ^ x.1.1.1
      scale_pos := by positivity
      start_ge := le_rfl
      end_le := by omega
      coeff := fun m => A₀ x.2.2.1 m * (F.sec1 x.1.1.2 (X x.1.2 x.2.1) (H x.1.2 x.2.1)
        (exp (sq x.1 x.2.1 x.2.2.2.1)) (xr x.1 x.2.1 x.2.2.2.2) m / Nrm x.1 x.2.1 x.2.2.2.1) }
  let T : (Σ n, J n) → ℝ := fun x => C₁ * Z x.1 x.2.1 ^ ε₁ * √((2 : ℝ) ^ x.1.1.1 + 1)
  have hT : ∀ x, 0 < T x := fun x => by
    have := hZ1 x.1 x.2.1 x.2.1.2; simp only [T]; positivity
  have hcoef : ∀ x n, n ∈ Ico (R x).start ((R x).start + (R x).length) →
      ‖(R x).coeff n‖ ≤ A * ((R x).scale : ℝ) ^ (3 * ε₁ / 2 / 4) := by
    intro x n hn
    have hn' := mem_Ico.mp hn
    simp only [R] at hn' ⊢
    have hj := x.2.1.2
    have hMn : 2 ^ x.1.1.1 ≤ n := hn'.1
    have hn2 : n < 2 * 2 ^ x.1.1.1 := by omega
    have hpos : 0 < n := (Nat.pos_of_ne_zero (by positivity)).trans_le hMn
    have hMr : ((2 ^ x.1.1.1 : ℕ) : ℝ) = (2 : ℝ) ^ x.1.1.1 := by push_cast; rfl
    have hMn' : (2 : ℝ) ^ x.1.1.1 ≤ n := by rw [← hMr]; exact_mod_cast hMn
    have hw : ‖F.sec1 x.1.1.2 (X x.1.2 x.2.1) (H x.1.2 x.2.1) (exp (sq x.1 x.2.1 x.2.2.2.1))
        (xr x.1 x.2.1 x.2.2.2.2) n / Nrm x.1 x.2.1 x.2.2.2.1‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hNrm _ _ _ hj).le, div_le_one (hNrm _ _ _ hj)]
      exact sec1_in hF (by positivity) (by linarith [hX1 _ _ hj]) (by linarith [(hXH _ _ hj).2.1])
        (exp_pos _) hMn' (hxr _ _ _ hj (Nat.lt_succ_iff.mp x.2.2.2.2.2))
    rw [norm_mul, show 3 * ε₁ / 2 / 4 = 3 * ε₁ / 8 by ring]
    calc ‖A₀ x.2.2.1 n‖ * _ ≤ (C₀ * (n : ℝ) ^ (3 * ε₁ / 8)) * 1 :=
          mul_le_mul (hA₀ _ n hpos) hw (norm_nonneg _) (by positivity)
      _ ≤ C₀ * (2 * ((2 ^ x.1.1.1 : ℕ) : ℝ)) ^ (3 * ε₁ / 8) := by
          have hle : (n : ℝ) ≤ 2 * ((2 ^ x.1.1.1 : ℕ) : ℝ) := by exact_mod_cast hn2.le
          rw [mul_one]; gcongr
      _ = A * ((2 ^ x.1.1.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8) := by
          rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
  have hbudget : ∀ x, (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k' / T x ^ (2 * k') ≤
      c / Z x.1 x.2.1 ^ (12 + 1) := by
    intro x
    show (K * ((2 ^ x.1.1.1 : ℕ) : ℝ) ^ (3 * ε₁ / 2) * ((2 ^ x.1.1.1 : ℕ) : ℝ)) ^ k' / T x ^ (2 * k') ≤ _
    push_cast
    have hj := x.2.1.2
    have hZx := hZ1 x.1 x.2.1 hj
    have hsZ : (2 : ℝ) ^ x.1.1.1 ≤ Z x.1 x.2.1 := by
      have h1 : 1 ≤ X x.1.2 x.2.1 * F.T x.1.1.2 :=
        one_le_mul_of_one_le_of_one_le (hX1 _ _ hj) (hF.one_le_T _)
      calc (2 : ℝ) ^ x.1.1.1 ≤ (2 : ℝ) ^ x.1.1.1 * (X x.1.2 x.2.1 * F.T x.1.1.2) :=
            le_mul_of_one_le_right (by positivity) h1
        _ = Z x.1 x.2.1 := by simp only [Z, Mv]; ring
    have h := budget_term (K := K) (C₁ := C₁) (M := Z x.1 x.2.1) (h := (2 : ℝ) ^ x.1.1.1) (k := k')
      (m := 12) hZx (by positivity) hK hC₁ hε₁ hk
    have hTx := hT x
    calc (K * ((2 : ℝ) ^ x.1.1.1) ^ (3 * ε₁ / 2) * (2 : ℝ) ^ x.1.1.1) ^ k' / T x ^ (2 * k')
        ≤ (K * Z x.1 x.2.1 ^ (3 * ε₁ / 2) * (2 : ℝ) ^ x.1.1.1) ^ k' / T x ^ (2 * k') := by
          gcongr
      _ ≤ (K / C₁ ^ 2) ^ k' / Z x.1 x.2.1 ^ (12 + 1) := h
      _ ≤ c / Z x.1 x.2.1 ^ (12 + 1) := by gcongr
  have hb0 : ∀ x, 0 ≤ (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k' / T x ^ (2 * k') :=
    fun x => by have := hT x; positivity
  have htg := triple_geom hF.one_le_T hF.T_ge
  let g (n : (ℕ × ℕ) × ℕ) : ℝ := Cp * (Fintype.card ι * Dg * c) *
    (1 / ((2 : ℝ) ^ n.1.1 * F.T n.1.2) ^ 3 * (1 / 8 : ℝ) ^ n.2)
  have hg : Summable g := htg.1.mul_left _
  have hfib : ∀ n, ∑ j : J n, (K * ((R ⟨n, j⟩).scale : ℝ) ^ (3 * ε₁ / 2) * (R ⟨n, j⟩).length) ^ k' /
      T ⟨n, j⟩ ^ (2 * k') ≤ g n := by
    intro n
    have hMT : 1 ≤ (2 : ℝ) ^ n.1.1 * F.T n.1.2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hF.one_le_T _)
    have hPa1 : 1 ≤ Pa n.2 := (one_le_pow₀ (by norm_num)).trans (hPa n.2)
    have hper : ∀ j : Fin (cnt n.2), ∑ y : ι × Fin (Q n j + 1) × Fin (N n j + 1),
        (K * ((R ⟨n, ⟨j, y⟩⟩).scale : ℝ) ^ (3 * ε₁ / 2) * (R ⟨n, ⟨j, y⟩⟩).length) ^ k' /
          T ⟨n, ⟨j, y⟩⟩ ^ (2 * k') ≤ Fintype.card ι * Dg * c / ((2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2) ^ 4 := by
      intro j
      have hj := j.2
      have hZj := hZ1 n j hj
      calc _ ≤ ∑ _y : ι × Fin (Q n j + 1) × Fin (N n j + 1), c / Z n j ^ (12 + 1) :=
            sum_le_sum fun y _ => hbudget ⟨n, ⟨j, y⟩⟩
        _ = (Fintype.card ι * (((Q n j : ℕ) : ℝ) + 1) * (((N n j : ℕ) : ℝ) + 1)) * (c / Z n j ^ (12 + 1)) := by
            rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin]
            push_cast; ring
        _ ≤ (Fintype.card ι * (Dg * Z n j ^ 9)) * (c / Z n j ^ (12 + 1)) := by
            have h := grid_count2 (W₀ := W₀) (by linarith) hZj
            have h' : (((Q n j : ℕ) : ℝ) + 1) * (((N n j : ℕ) : ℝ) + 1) ≤ Dg * Z n j ^ 9 := by
              simp only [Q, N, W, hDg]; exact h
            have hc' : 0 ≤ c / Z n j ^ (12 + 1) := by positivity
            rw [mul_assoc (Fintype.card ι : ℝ)]
            gcongr
        _ = Fintype.card ι * Dg * c / Z n j ^ 4 := by
            have : 0 < Z n j := by linarith
            field_simp
        _ ≤ Fintype.card ι * Dg * c / ((2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2) ^ 4 := by
            have hle : (2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2 ≤ Z n j := by
              have := (hXH n.2 j hj).1
              have := hF.one_le_T n.1.2
              simp only [Z, Mv]
              calc (2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2 ≤ (2 : ℝ) ^ n.1.1 * F.T n.1.2 * X n.2 j := by gcongr
                _ = _ := by ring
            gcongr
    rw [Fintype.sum_sigma]
    calc _ ≤ ∑ _j : Fin (cnt n.2), Fintype.card ι * Dg * c / ((2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2) ^ 4 :=
          sum_le_sum fun j _ => hper j
      _ = (cnt n.2 : ℝ) * (Fintype.card ι * Dg * c / ((2 : ℝ) ^ n.1.1 * F.T n.1.2 * Pa n.2) ^ 4) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ g n := fib_bound (hPa n.2) hMT (hcnt n.2) (by positivity) hCp (Nat.cast_nonneg _)
  obtain ⟨hsum, htot⟩ := sigma_budget _ hb0 g hg hfib
  obtain ⟨P, hPb, hPgood⟩ := hK' R T hcoef hT hsum
  refine ⟨_, P, ?_, fun ε hε i μ k a j hj y x hy hx => ?_⟩
  · simp only [hPb]
    refine htot.trans ?_
    rw [tsum_mul_left]
    calc Cp * (Fintype.card ι * Dg * c) * ∑' n : (ℕ × ℕ) × ℕ, 1 / ((2 : ℝ) ^ n.1.1 * F.T n.1.2) ^ 3 *
          (1 / 8 : ℝ) ^ n.2
        ≤ Cp * (Fintype.card ι * Dg * c) * 128 := by gcongr; exact htg.2
      _ = c * D₁ := by simp only [D₁]; ring
      _ ≤ β := by
          simp only [c]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  set n : (ℕ × ℕ) × ℕ := ((μ, k), a)
  set M : ℝ := (2 : ℝ) ^ μ with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by linarith
  have hMr : ((2 ^ μ : ℕ) : ℝ) = M := by push_cast; rfl
  have hT1 := hF.one_le_T k
  have hB0 := hF.B_pos k
  set Xa := X a j
  set Ha := H a j
  have hXa1 : 1 ≤ Xa := hX1 a j hj
  have hXa0 : 0 < Xa := by linarith
  have hHa1 : 1 ≤ Ha := (hXH a j hj).2.1
  have hHa0 : 0 < Ha := by linarith
  have hHaX : Ha ≤ Xa := (hXH a j hj).2.2
  have hZ : Z n j = M * Xa * F.T k := rfl
  have hZn : 1 ≤ Z n j := hZ1 n j hj
  set mnv := mn n j
  have hmnv : 0 < mnv := hmn n j hj
  set S : ℝ → ℝ → ℂ := fun y x => ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ),
    (signedKernel ε m • A₀ i m) * F.sec1 k Xa Ha y x m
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
  have hfin : 1 ≤ Z n j ^ ε₁ * √M := one_le_mul_of_one_le_of_one_le (one_le_rpow hZn hε₁.le)
    (by rw [Real.one_le_sqrt]; exact hM1)
  have hbase : 0 ≤ (M * Xa * y) ^ (-F.ϖ) * F.B k * mnv := by positivity
  have key : ‖S y x‖ ≤ (4 * exp 1 * C₁ * Cb + (3 * exp 1 * A * Cb + 2 * A * Cb) + 2 * A * Cb) *
      (Z n j ^ ε₁ * √M) * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := by
    refine combine (by positivity) (by positivity) (by positivity) hfin hbase ?_
    have hWge : W₀ ≤ W n j :=
      le_mul_of_one_le_right ((by norm_num : (0 : ℝ) ≤ 3).trans hW₀) (Real.one_le_sqrt.mpr hZn)
    have hW3 : 3 ≤ W n j := hW₀.trans hWge
    have hWK : K₀ ≤ W n j := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans hWge
    by_cases hout : 2 * W n j ≤ |log (M * Xa * y) - F.c k|
    · have hw := sum_bound (fun m => F.sec1 k Xa Ha y x m) _ (fun m hm => sec1_out hF hM0 hXa0 hHa0 hHaX hy
        (hmem m hm).1 (hmem m hm).2 hx hW3 hWK hout)
      refine Or.inr (hw.trans ?_)
      have hMTZ : M * F.T k ≤ Z n j := by
        rw [hZ]
        calc M * F.T k = M * 1 * F.T k := by ring
          _ ≤ M * Xa * F.T k := by gcongr
      calc A * M * M * (2 * (Cb * (M * Xa * y) ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W n j ^ (-14 : ℝ)) * mnv)
          = 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) *
              (M * M * F.T k ^ 3 * W n j ^ (-14 : ℝ)) := by ring
        _ ≤ 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) * 1 :=
          mul_le_mul_of_nonneg_left (out_factor' hM1 hT1 hMTZ ((by norm_num : (1 : ℝ) ≤ 3).trans hW₀))
            (by positivity)
        _ = 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := mul_one _
    · push Not at hout
      set s := log y
      have hys : y = exp s := (exp_log hy).symm
      have hlog : log (M * Xa * y) = log (M * Xa) + s := log_mul (by positivity) hy.ne'
      have hrange : lo n j ≤ s ∧ s ≤ lo n j + 4 * W n j := by
        rw [abs_lt, hlog] at hout
        simp only [lo]
        exact ⟨by linarith only [hout.1], by linarith only [hout.2]⟩
      have hNj := hN n j hj
      have hNp : (0 : ℝ) < N n j := by exact_mod_cast hNj
      obtain ⟨hq, hq1, hq2⟩ := grid_point hNj hrange.1 hrange.2
      set q := ⌊(s - lo n j) * N n j⌋₊
      have hNr : (1 : ℝ) / N n j ≤ 1 := by
        rw [div_le_one hNp]; exact_mod_cast hNj
      have hsq : sq n j q ≤ s := hq1
      have hsq1 : s ≤ sq n j q + 1 / N n j := hq2
      set t := (x - Xa) / Ha
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hHa0.le
      have ht1 : t ≤ 1 := (div_le_one hHa0).mpr (by linarith only [hx.2])
      obtain ⟨hr, hr1, hr2⟩ := theta_point hNj ht0 ht1
      set r := ⌊t * N n j⌋₊
      have hxt : x = Xa + Ha * t := by
        rw [show t = (x - Xa) / Ha from rfl, mul_comm Ha, div_mul_cancel₀ _ hHa0.ne', add_sub_cancel]
      have hxrx : xr n j r ≤ x := by
        have h := mul_le_mul_of_nonneg_left hr1 hHa0.le
        show Xa + Ha * ((r : ℝ) / N n j) ≤ x
        rw [hxt]
        exact add_le_add_right h Xa
      have hxx : |x - xr n j r| ≤ Ha / N n j := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxrx), hxt]
        show Xa + Ha * t - (Xa + Ha * ((r : ℝ) / N n j)) ≤ Ha / N n j
        have : Ha * t ≤ Ha * ((r : ℝ) / N n j + 1 / N n j) := mul_le_mul_of_nonneg_left hr2 hHa0.le
        have e : Ha * ((r : ℝ) / N n j + 1 / N n j) = Ha * ((r : ℝ) / N n j) + Ha / N n j := by ring
        linarith only [this, e]
      have hxrmem : xr n j r ∈ Set.Icc Xa (Xa + Ha) := hxr n j r hj (Nat.lt_succ_iff.mp hr)
      let x0 : Σ n, J n := ⟨n, ⟨⟨j, hj⟩, i, ⟨q, hq⟩, ⟨r, hr⟩⟩⟩
      have hx0 := hPgood ε hε x0
      have heval : (R x0).eval ε = S (exp (sq n j q)) (xr n j r) / Nrm n j q := by
        simp only [SignTest.eval, R, x0, S]
        rw [show 2 ^ μ + 2 ^ μ = 2 * 2 ^ μ by ring, Finset.sum_div]
        refine sum_congr rfl fun m _ => ?_
        rw [Complex.real_smul, Complex.real_smul]
        ring
      rw [heval, norm_div, Complex.norm_real, Real.norm_of_nonneg (hNrm n j q hj).le,
        div_le_iff₀ (hNrm n j q hj)] at hx0
      have hsq_le : s ≤ sq n j q + 1 := hsq1.trans (add_le_add_right hNr _)
      have hgrid : ‖S (exp (sq n j q)) (xr n j r)‖ ≤ 4 * exp 1 * C₁ * Cb * (Z n j ^ ε₁ * √M) *
          ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := by
        refine hx0.trans ?_
        have hrr : (M * Xa * exp (sq n j q)) ^ (-F.ϖ) ≤ exp 1 * (M * Xa * y) ^ (-F.ϖ) := by
          rw [hys]; exact rpow_shift (mul_pos hM0 hXa0) hsq_le hϖ0 hϖ1
        have hsq2 : √(M + 1) ≤ 2 * √M := by
          rw [show (2 : ℝ) * √M = √(4 * M) by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by linarith only [hM1])
        show C₁ * Z n j ^ ε₁ * √(M + 1) * (2 * (Cb * (M * Xa * exp (sq n j q)) ^ (-F.ϖ) * F.B k) * mnv) ≤ _
        calc C₁ * Z n j ^ ε₁ * √(M + 1) * (2 * (Cb * (M * Xa * exp (sq n j q)) ^ (-F.ϖ) * F.B k) * mnv)
            ≤ C₁ * Z n j ^ ε₁ * (2 * √M) * (2 * (Cb * (exp 1 * (M * Xa * y) ^ (-F.ϖ)) * F.B k) * mnv) := by
              gcongr
          _ = 4 * exp 1 * C₁ * Cb * (Z n j ^ ε₁ * √M) * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := by ring
      have hZ4 : M ^ 2 * Xa ^ 2 ≤ (N n j : ℝ) := by
        have h1 : M * Xa ≤ Z n j := by
          rw [hZ]; exact le_mul_of_one_le_right (by positivity) hT1
        have h2 : 1 ≤ M * Xa := one_le_mul_of_one_le_of_one_le hM1 hXa1
        calc M ^ 2 * Xa ^ 2 = (M * Xa) ^ 2 := by ring
          _ ≤ (M * Xa) ^ 4 := pow_le_pow_right₀ h2 (by norm_num)
          _ ≤ Z n j ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
          _ ≤ (⌈Z n j⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ (zero_le_one.trans hZn) (Nat.le_ceil _) 4
          _ = (N n j : ℝ) := by simp only [N]; push_cast; rfl
      have hshy : ‖S y (xr n j r) - S (exp (sq n j q)) (xr n j r)‖ ≤
          3 * exp 1 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := by
        have hdiff : S y (xr n j r) - S (exp (sq n j q)) (xr n j r) = ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ),
            (signedKernel ε m • A₀ i m) * (F.sec1 k Xa Ha (exp s) (xr n j r) m -
              F.sec1 k Xa Ha (exp (sq n j q)) (xr n j r) m) := by
          simp only [S, ← hys, ← sum_sub_distrib, mul_sub]
        rw [hdiff]
        have hw := sum_bound (fun m => F.sec1 k Xa Ha (exp s) (xr n j r) m -
          F.sec1 k Xa Ha (exp (sq n j q)) (xr n j r) m) _
          (fun m hm => sec1_sy hF hM0 hXa0 hHa0 hHaX (hmem m hm).1 hxrmem hsq hsq_le)
        refine hw.trans ?_
        have hss : |s - sq n j q| ≤ 1 / N n j := by
          rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
          exact sub_le_iff_le_add.mpr (by linarith only [hsq1])
        have hTm : F.T k ^ 2 ≤ mnv * Xa ^ 2 * F.T k :=
          grid_taylor_frequency_bound hXa0 hHa1 hHaX hT1
        have hZ4' : M ^ 2 * Xa ^ 2 * F.T k ≤ (N n j : ℝ) := by
          refine (grid_taylor_derivative_bound hM1 hXa1 hT1).trans ?_
          rw [← hZ]
          exact_mod_cast (pow_le_pow_left₀ (zero_le_one.trans hZn) (Nat.le_ceil (Z n j)) 4)
        have hr' : (M * Xa * exp s) ^ (-F.ϖ) = (M * Xa * y) ^ (-F.ϖ) := by rw [← hys]
        rw [hr']
        calc A * M * M * (3 * (exp 1 * Cb * (M * Xa * y) ^ (-F.ϖ) * F.B k * F.T k ^ 2) * |s - sq n j q|)
            ≤ A * M * M * (3 * (exp 1 * Cb * (M * Xa * y) ^ (-F.ϖ) * F.B k * (mnv * Xa ^ 2 * F.T k)) * (1 / N n j)) := by
              gcongr
          _ = 3 * exp 1 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) * (M ^ 2 * Xa ^ 2 * F.T k / N n j) := by ring
          _ ≤ 3 * exp 1 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) * 1 := by
              gcongr
              rw [div_le_one hNp]; exact hZ4'
          _ = _ := mul_one _
      have hshx : ‖S y x - S y (xr n j r)‖ ≤ 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) := by
        have hdiff : S y x - S y (xr n j r) = ∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ),
            (signedKernel ε m • A₀ i m) * (F.sec1 k Xa Ha y x m - F.sec1 k Xa Ha y (xr n j r) m) := by
          simp only [S, ← sum_sub_distrib, mul_sub]
        rw [hdiff]
        have hw := sum_bound (fun m => F.sec1 k Xa Ha y x m - F.sec1 k Xa Ha y (xr n j r) m) _
          (fun m hm => sec1_sx hF hM0 hXa0 hHa0 hy (hmem m hm).1 hx hxrmem)
        refine hw.trans ?_
        have hl := lamT_le hXa1 hHa1 hT1
        have hX2 : M ^ 2 * Xa ≤ (N n j : ℝ) := by
          have hXa2 : Xa ≤ Xa ^ 2 := by
            simpa only [pow_one] using (pow_le_pow_right₀ hXa1 (by norm_num : (1 : ℕ) ≤ 2))
          exact (mul_le_mul_of_nonneg_left hXa2 (sq_nonneg M)).trans hZ4
        calc A * M * M * (2 * (Cb * (M * Xa * y) ^ (-F.ϖ) * F.B k * F.T k / Xa) * |x - xr n j r|)
            ≤ A * M * M * (2 * (Cb * (M * Xa * y) ^ (-F.ϖ) * F.B k * F.T k / Xa) * (Ha / N n j)) := by
              gcongr
          _ = 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k) * M ^ 2 * (Ha / Xa * F.T k) / N n j := by
              field_simp
          _ ≤ 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k) * M ^ 2 * (mnv * Xa) / N n j := by
              gcongr
          _ = 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) * (M ^ 2 * Xa / N n j) := by ring
          _ ≤ 2 * A * Cb * ((M * Xa * y) ^ (-F.ϖ) * F.B k * mnv) * 1 := by
              gcongr
              rw [div_le_one hNp]; exact hX2
          _ = _ := mul_one _
      exact Or.inl ((norm_three (a := S (exp (sq n j q)) (xr n j r)) (b := S y (xr n j r))).trans
        (sum3 hgrid hshy hshx))
  refine key.trans (le_of_eq ?_)
  show _ * ((M * Xa * F.T k) ^ ε₁ * √M) * ((M * Xa * y) ^ (-F.ϖ) * F.B k *
    min ((Ha / Xa * F.T k) ^ 2) (Ha / Xa * F.T k)) = _
  ring

end Selberg.Interpolation
