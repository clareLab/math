module

public import B0014.Finite
public import B0014.Boundaries
public import B0014.Monotone

@[expose] public section

namespace B0014

open Finset Filter Topology Statements

theorem eventually_le_mul_natCast {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, y ≤ x * n := by
  filter_upwards [eventually_ge_atTop ⌈y / x⌉₊] with n hn
  have h : y / x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rwa [div_le_iff₀ hx, mul_comm] at h

theorem count_bound_of_params {n b m : ℕ} (hb : 3 ≤ b) (S : Scopes n b m)
    (σ : Signing n m) {q₀ C μ η : ℝ} (hC : 0 < C) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hη : 0 < η)
    (hη1 : η * 16 ≤ 1) (hηq : 4 * η ≤ q₀) (hηC : 4 * C * η * (16 * 8 ^ (b - 1)) ≤ μ)
    {a s B k r t : ℕ} (ha : 2 ≤ a) (hn0 : (0 : ℝ) < n) (haη : (a : ℝ) ^ 2 ≤ 4 * η ^ 2 * n)
    (hk2 : (k : ℝ) ≤ η * n / a) (hk3 : η * n / a / 2 ≤ k) (hr3 : μ * n / a / 2 ≤ r)
    (hexp : Expanding S s ((b : ℝ) - 9 / 4))
    (hW : ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q₀ →
      LayerDeletion.weight (boundaryFamily S s) q ≤ C * n * q ^ b)
    (hB : (B + 1 : ℝ) ≤ ((b : ℝ) - 9 / 4) * s / 2) (hbB : b ≤ B) (hw : 2 * (b - 1) ≤ k)
    (hk4 : 4 * k ≤ n) (hk0 : 0 < k)
    (hD : (a + 1) * max (k + b) (k + r + r * (b - 1)) + b * t ≤ B)
    (products : Finset (BoolFun n))
    (hR : CoefficientSpanRefutation (axioms S σ) a t (b - 1) r products) :
    μ * (η / 4) ^ (b - 1) / 16 * n / a ^ b ≤ Real.log (2 * productCount products) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have ha0' : (a : ℝ) ≠ 0 := ha0.ne'
  have hc : (0 : ℝ) < (b : ℝ) - 9 / 4 := by linarith
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = 4 * k / n := ⟨_, rfl⟩
  have hqk : q * n = 4 * k := by rw [hq_def, div_mul_cancel₀ _ hn0']
  have hq_up : q * a ≤ 4 * η := by
    have h : q * a = 4 * k / n * a := by rw [hq_def]
    rw [h, div_mul_eq_mul_div, div_le_iff₀ hn0]
    have h' : (k : ℝ) * a ≤ η * n := by rwa [le_div_iff₀ ha0] at hk2
    linarith
  have hq_lo : 2 * η / a ≤ q := by
    rw [div_le_iff₀ ha0]
    have h : η * n / 2 ≤ k * a := by
      have h' := mul_le_mul_of_nonneg_right hk3 ha0.le
      have e : η * n / a / 2 * a = η * n / 2 := by field_simp
      linarith
    have e : q * a * n = 4 * k * a := by rw [mul_right_comm, hqk]
    refine not_lt.1 fun hcon => ?_
    have h'' := mul_lt_mul_of_pos_right hcon hn0
    linarith
  have hqpos : 0 < q := by
    have h : 0 < 2 * η / a := div_pos (by positivity) ha0
    linarith
  have hq2 : q ≤ 2 * η := by
    have h := mul_le_mul_of_nonneg_left ha' hqpos.le
    linarith
  have hq0 : q ≤ q₀ := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hsqrt : 1 / Real.sqrt n ≤ q := by
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hsq : (a : ℝ) ≤ 2 * η * Real.sqrt n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have e : (2 * η * Real.sqrt n) ^ 2 = 4 * η ^ 2 * n := by
        rw [mul_pow, Real.sq_sqrt hn0.le]
        ring
      rw [e]
      exact haη
    calc 1 / Real.sqrt n ≤ 2 * η / a := by
          rw [div_le_div_iff₀ hsn ha0]
          linarith
      _ ≤ q := hq_lo
  have hWq := hW q hsqrt hq0
  have hpow : q ^ b = q ^ (b - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hqb1 : q ^ (b - 1) ≤ q := by
    calc q ^ (b - 1) ≤ q ^ 1 := pow_le_pow_of_le_one hqpos.le hq1 (by omega)
      _ = q := pow_one q
  have hP : (1 : ℝ) ≤ 8 ^ (b - 1) := one_le_pow₀ (by norm_num)
  have hCq : C * q * a * (16 * 8 ^ (b - 1)) ≤ μ := by
    have h : C * q * a ≤ 4 * C * η := by
      have h'' := mul_le_mul_of_nonneg_left hq_up hC.le
      linarith
    have h' := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 16 * 8 ^ (b - 1))
    linarith
  have hCq' : C * q ≤ μ / (16 * a * 8 ^ (b - 1)) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) ha0) (by positivity))]
    linarith
  have hWk : LayerDeletion.weight (boundaryFamily S s) (4 * k / n) ≤ k / 2 := by
    have hC8 : C * q ≤ 1 / 8 := by
      have h : C * q * a * (16 * 8 ^ (b - 1)) ≥ C * q * 32 := by
        have hCq0 : 0 ≤ C * q := by positivity
        have h' : (32 : ℝ) ≤ a * (16 * 8 ^ (b - 1)) := by
          have h'' := mul_le_mul ha' (show (16 : ℝ) ≤ 16 * 8 ^ (b - 1) by linarith) (by norm_num)
            ha0.le
          linarith
        have h'' := mul_le_mul_of_nonneg_left h' hCq0
        linarith
      linarith
    rw [← hq_def]
    calc LayerDeletion.weight (boundaryFamily S s) q ≤ C * n * q ^ b := hWq
      _ = C * q * (n * q ^ (b - 1)) := by rw [hpow]; ring
      _ ≤ 1 / 8 * (n * q) := mul_le_mul hC8 (mul_le_mul_of_nonneg_left hqb1 hn0.le)
          (by positivity) (by norm_num)
      _ = k / 2 := by linarith
  have hfin := finite_inequality S σ (s := s) (B := B) (k := k) (r := r) (w := b - 1) (u := r)
    (a := a) (t := t) hexp hc hB hbB hw hk4 hk0 hD hWk products hR
  clear hD hbB hR hexp hW
  rw [← hq_def] at hfin
  have hkq : (k : ℝ) / (2 * n) = q / 8 := by rw [hq_def]; field_simp; ring
  rw [hkq, div_pow] at hfin
  have hP0 : (0 : ℝ) < 8 ^ (b - 1) := pow_pos (by norm_num) _
  have hQp0 : 0 ≤ q ^ (b - 1) := pow_nonneg hqpos.le _
  have hA : 2 * (μ * n * q ^ (b - 1) / (16 * a * 8 ^ (b - 1))) ≤
      r / 4 * (q ^ (b - 1) / 8 ^ (b - 1)) := by
    have e : 2 * (μ * n * q ^ (b - 1) / (16 * a * 8 ^ (b - 1))) =
        μ * n / a / 2 / 4 * (q ^ (b - 1) / 8 ^ (b - 1)) := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hQp0 hP0.le)
  have hBW : LayerDeletion.weight (boundaryFamily S s) q ≤
      μ * n * q ^ (b - 1) / (16 * a * 8 ^ (b - 1)) := by
    calc LayerDeletion.weight (boundaryFamily S s) q ≤ C * n * q ^ b := hWq
      _ = C * q * (n * q ^ (b - 1)) := by rw [hpow]; ring
      _ ≤ μ / (16 * a * 8 ^ (b - 1)) * (n * q ^ (b - 1)) :=
          mul_le_mul_of_nonneg_right hCq' (mul_nonneg hn0.le hQp0)
      _ = μ * n * q ^ (b - 1) / (16 * a * 8 ^ (b - 1)) := by ring
  have hQ : (8 : ℝ) ^ (b - 1) * (η / 4) ^ (b - 1) / (a : ℝ) ^ (b - 1) ≤ q ^ (b - 1) := by
    rw [← mul_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    calc 8 * (η / 4) / (a : ℝ) = 2 * η / a := by ring
      _ ≤ q := hq_lo
  have hG : μ * (η / 4) ^ (b - 1) / 16 * n / a ^ b ≤
      μ * n * q ^ (b - 1) / (16 * a * 8 ^ (b - 1)) := by
    have e1 : (a : ℝ) ^ b = (a : ℝ) ^ (b - 1) * a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have e2 : μ * (η / 4) ^ (b - 1) / 16 * n / a ^ b =
        μ * n * ((8 : ℝ) ^ (b - 1) * (η / 4) ^ (b - 1) / (a : ℝ) ^ (b - 1)) /
          (16 * a * 8 ^ (b - 1)) := by
      rw [e1]
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hQ (by positivity)) (by positivity)
  linarith

theorem sq_le_of_cube_le {x N c : ℝ} (hx : 0 ≤ x) (hN : 0 ≤ N) (h3 : x ^ 3 ≤ N)
    (h5 : 1 ≤ 64 * c ^ 6 * N) : x ^ 2 ≤ 4 * c ^ 2 * N := by
  refine not_lt.1 fun hcon => ?_
  have h6 : (4 * c ^ 2 * N) ^ 3 < (x ^ 2) ^ 3 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h7 : (x ^ 2) ^ 3 ≤ N ^ 2 := by
    calc (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by ring
      _ ≤ N ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have h8 : N ^ 2 ≤ (4 * c ^ 2 * N) ^ 3 := by
    have e : (4 * c ^ 2 * N) ^ 3 = (64 * c ^ 6 * N) * N ^ 2 := by ring
    rw [e]
    exact le_mul_of_one_le_left (sq_nonneg _) h5
  linarith

theorem parameter_bounds {n a b k r t s B : ℕ} {γ μ η : ℝ} (ha : 2 ≤ a) (hb : 3 ≤ b)
    (hk2 : (k : ℝ) ≤ η * n / a) (hr2 : (r : ℝ) ≤ μ * n / a) (ht2 : (t : ℝ) ≤ μ * n)
    (hη : 0 ≤ η) (hμ0 : 0 ≤ μ) (hbμ : (b : ℝ) * μ * n = γ * n / 16)
    (hηn : η * n ≤ γ * n / 16) (hab_le : (a : ℝ) * b ≤ γ * n / 32) (hs1 : γ * n - 1 < s)
    (hBn2 : 3 * s ≤ 8 * B + 15) :
    (a + 1) * max (k + b) (k + r + r * (b - 1)) + b * t ≤ B ∧ b ≤ B := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hBr2 : (3 * s : ℝ) ≤ 8 * B + 15 := by exact_mod_cast hBn2
  have hD' : (a + 1) * (k + r + r * (b - 1) + b) + b * t ≤ B := by
    have hY : (k : ℝ) + r * b ≤ (η + b * μ) * n / a := by
      have h : (r : ℝ) * b ≤ μ * n / a * b := mul_le_mul_of_nonneg_right hr2 (by positivity)
      have e : (η + b * μ) * n / a = η * n / a + μ * n / a * b := by ring
      linarith
    have hY2 : ((a : ℝ) + 1) * (k + r * b) ≤ 3 / 2 * ((η + b * μ) * n) := by
      calc ((a : ℝ) + 1) * (k + r * b) ≤ (a + 1) * ((η + b * μ) * n / a) :=
            mul_le_mul_of_nonneg_left hY (by positivity)
        _ = (η + b * μ) * n * ((a + 1) / a) := by ring
        _ ≤ (η + b * μ) * n * (3 / 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ ha0]
            linarith
        _ = 3 / 2 * ((η + b * μ) * n) := by ring
    have hbt : (b : ℝ) * t ≤ b * (μ * n) := mul_le_mul_of_nonneg_left ht2 (by positivity)
    have h : (((a + 1) * (k + r + r * (b - 1) + b) + b * t : ℕ) : ℝ) ≤ B := by
      push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
      have hb2 : 2 * (b : ℝ) ≤ a * b := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg b)
      linarith
    exact_mod_cast h
  have hD : (a + 1) * max (k + b) (k + r + r * (b - 1)) + b * t ≤ B := by
    have hmax : max (k + b) (k + r + r * (b - 1)) ≤ k + r + r * (b - 1) + b :=
      max_le (by omega) (by omega)
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hmax) _) hD'
  have hbB : b ≤ B := by
    have h : b ≤ (a + 1) * (k + r + r * (b - 1) + b) :=
      le_trans (by omega : b ≤ k + r + r * (b - 1) + b) (Nat.le_mul_of_pos_left _ (by omega))
    omega
  exact ⟨hD, hbB⟩

theorem count_bound_of_large {n b m : ℕ} (hb : 3 ≤ b) (S : Scopes n b m) (σ : Signing n m)
    {γ q₀ C μ η : ℝ} (hγ : 0 < γ) (hγb : γ * b ≤ 1) (hC : 0 < C) (hμ0 : 0 < μ)
    (hμ : μ * (16 * b) = γ) (hη : 0 < η) (hηγ : η * 16 ≤ γ) (hηq : 4 * η ≤ q₀)
    (hηC : 4 * C * η * (16 * 8 ^ (b - 1)) ≤ μ)
    (h2 : 1024 * b ^ 2 ≤ γ ^ 2 * n) (h3 : 4 ≤ μ ^ 2 * n)
    (h4 : 16 * b ^ 2 ≤ η ^ 2 * n) (h5 : 1 ≤ 64 * η ^ 6 * n)
    (hexp : Expanding S ⌊γ * n⌋₊ ((b : ℝ) - 9 / 4))
    (hW : ∀ q : ℝ, 1 / Real.sqrt n ≤ q → q ≤ q₀ →
      LayerDeletion.weight (boundaryFamily S ⌊γ * n⌋₊) q ≤ C * n * q ^ b)
    {a : ℕ} (ha : 2 ≤ a) (hab : a ^ b ≤ n) (products : Finset (BoolFun n))
    (hR : CoefficientSpanRefutation (axioms S σ) a ⌊μ * n⌋₊ (b - 1) ⌊μ * n / a⌋₊ products) :
    μ * (η / 4) ^ (b - 1) / 16 * n / a ^ b ≤ Real.log (2 * productCount products) := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ha0 : (0 : ℝ) < a := by linarith
  have hab2 : a ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hab
  have hab3 : a ^ 3 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hab
  have hn2 : (a : ℝ) ^ 2 ≤ n := by exact_mod_cast hab2
  have hn3 : (a : ℝ) ^ 3 ≤ n := by exact_mod_cast hab3
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have ha0' : (a : ℝ) ≠ 0 := ha0.ne'
  have hγ1 : γ ≤ 1 := by nlinarith
  have hbμ : (b : ℝ) * μ * n = γ * n / 16 := by rw [← hμ]; ring
  have hηn : η * n ≤ γ * n / 16 := by nlinarith
  generalize hs_def : ⌊γ * (n : ℝ)⌋₊ = s at hexp hW
  obtain ⟨k, hk_def⟩ : ∃ k, k = ⌊η * n / a⌋₊ := ⟨_, rfl⟩
  generalize hr_def : ⌊μ * (n : ℝ) / a⌋₊ = r at hR
  generalize ht_def : ⌊μ * (n : ℝ)⌋₊ = t at hR
  obtain ⟨B, hB_def⟩ : ∃ B, B = 3 * s / 8 - 1 := ⟨_, rfl⟩
  have hs1 : γ * n - 1 < s := by rw [← hs_def]; exact Nat.sub_one_lt_floor _
  have hk1 : η * n / a - 1 < k := by rw [hk_def]; exact Nat.sub_one_lt_floor _
  have hk2 : (k : ℝ) ≤ η * n / a := by rw [hk_def]; exact Nat.floor_le (by positivity)
  have hr1 : μ * n / a - 1 < r := by rw [← hr_def]; exact Nat.sub_one_lt_floor _
  have hr2 : (r : ℝ) ≤ μ * n / a := by rw [← hr_def]; exact Nat.floor_le (by positivity)
  have ht2 : (t : ℝ) ≤ μ * n := by rw [← ht_def]; exact Nat.floor_le (by positivity)
  have hab_le : (a : ℝ) * b ≤ γ * n / 32 := by
    have h : (32 * a * b : ℝ) ≤ γ * n := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (32 * a * b : ℝ) ^ 2 = (1024 * b ^ 2 * a ^ 2 : ℝ) := by ring
        _ ≤ (1024 * b ^ 2 * n : ℝ) := mul_le_mul_of_nonneg_left hn2 (by positivity)
        _ ≤ γ ^ 2 * n * n := mul_le_mul_of_nonneg_right h2 hn0.le
        _ = (γ * n) ^ 2 := by ring
    linarith
  have hηab : 4 * a * b ≤ η * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (4 * a * b : ℝ) ^ 2 = (16 * b ^ 2 * a ^ 2 : ℝ) := by ring
      _ ≤ (16 * b ^ 2 * n : ℝ) := mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ ≤ η ^ 2 * n * n := mul_le_mul_of_nonneg_right h4 hn0.le
      _ = (η * n) ^ 2 := by ring
  have hμa : 2 * a ≤ μ * n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * a : ℝ) ^ 2 = (4 * a ^ 2 : ℝ) := by ring
      _ ≤ (4 * n : ℝ) := by linarith
      _ ≤ μ ^ 2 * n * n := by nlinarith
      _ = (μ * n) ^ 2 := by ring
  have hx : 4 * b ≤ η * n / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have hy : 2 ≤ μ * n / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have hk3 : η * n / a / 2 ≤ k := by linarith
  have hr3 : μ * n / a / 2 ≤ r := by linarith
  have hk0 : 0 < k := by
    have h : (0 : ℝ) < k := by linarith
    exact_mod_cast h
  have hw : 2 * (b - 1) ≤ k := by
    have h : ((2 * (b - 1) : ℕ) : ℝ) ≤ k := by
      push_cast [Nat.cast_sub (show 1 ≤ b by omega)]
      linarith
    exact_mod_cast h
  have hka : η * n / a ≤ η * n / 2 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ha'
  have hk4 : 4 * k ≤ n := by
    have h : ((4 * k : ℕ) : ℝ) ≤ n := by
      push_cast
      nlinarith
    exact_mod_cast h
  have hs3 : 3 ≤ s := by
    have h : (3 : ℝ) ≤ s := by linarith
    exact_mod_cast h
  have hBn1 : 8 * (B + 1) ≤ 3 * s := by omega
  have hBn2 : 3 * s ≤ 8 * B + 15 := by omega
  have hBr1 : (8 * (B + 1) : ℝ) ≤ 3 * s := by exact_mod_cast hBn1
  have hBr2 : (3 * s : ℝ) ≤ 8 * B + 15 := by exact_mod_cast hBn2
  have hc : (0 : ℝ) < (b : ℝ) - 9 / 4 := by linarith
  have hB : (B + 1 : ℝ) ≤ ((b : ℝ) - 9 / 4) * s / 2 := by
    have h := mul_le_mul_of_nonneg_right (show (3 / 4 : ℝ) ≤ b - 9 / 4 by linarith)
      (Nat.cast_nonneg (α := ℝ) s)
    linarith
  have hμ1 : μ ≤ 1 := by
    have h'' := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 16 * b by linarith) hμ0.le
    linarith
  have haη : (a : ℝ) ^ 2 ≤ 4 * η ^ 2 * n := sq_le_of_cube_le (by positivity) hn0.le hn3 h5
  obtain ⟨hD, hbB⟩ :=
    parameter_bounds (γ := γ) ha hb hk2 hr2 ht2 hη.le hμ0.le hbμ hηn hab_le hs1 hBn2
  exact count_bound_of_params hb S σ hC hμ0 hμ1 hη (by linarith) hηq hηC ha hn0 haη hk2 hk3 hr3
    hexp hW hB hbB hw hk4 hk0 hD products hR

theorem sharedProductsBound : SharedProductsBound := by
  intro b hb α hα
  obtain ⟨γ, q₀, C, hγ, hγb, hq₀, hq₁, hC, hev⟩ := random_scopes b hb α hα
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hb0' : (b : ℝ) ≠ 0 := hb0.ne'
  have hγ1 : γ ≤ 1 := by nlinarith
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = γ / (16 * b) := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ_def]; positivity
  have hμ : μ * (16 * b) = γ := by rw [hμ_def]; field_simp
  have hμ1 : μ ≤ 1 := by nlinarith
  have hP : (1 : ℝ) ≤ 8 ^ (b - 1) := one_le_pow₀ (by norm_num)
  have hCP : (1 : ℝ) ≤ (C + 1) * 8 ^ (b - 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) hP
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = μ * q₀ / (64 * (C + 1) * 8 ^ (b - 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hημ : η ≤ μ := by
    rw [hη_def, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hμ0.le
  have hηγ : η * 16 ≤ γ := by nlinarith
  have hηq : 4 * η ≤ q₀ := by
    have e : 4 * η = 4 * μ / (64 * (C + 1) * 8 ^ (b - 1)) * q₀ := by rw [hη_def]; ring
    rw [e]
    refine mul_le_of_le_one_left hq₀.le ?_
    rw [div_le_one (by positivity)]
    linarith
  have hηC : 4 * C * η * (16 * 8 ^ (b - 1)) ≤ μ := by
    have e : 4 * C * η * (16 * 8 ^ (b - 1)) = μ * (C * q₀ / (C + 1)) := by
      rw [hη_def]
      field_simp
      ring
    rw [e]
    refine mul_le_of_le_one_right hμ0.le ?_
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq₁ hC.le]
  refine ⟨μ, μ * (η / 4) ^ (b - 1) / 16, hμ0, by positivity, ?_⟩
  refine WithHighProb.mono hev ?_
  filter_upwards [eventually_le_mul_natCast (by positivity : 0 < γ ^ 2) (1024 * b ^ 2),
    eventually_le_mul_natCast (by positivity : 0 < μ ^ 2) 4,
    eventually_le_mul_natCast (by positivity : 0 < η ^ 2) (16 * b ^ 2),
    eventually_le_mul_natCast (by positivity : 0 < 64 * η ^ 6) 1] with n h2 h3 h4 h5
  intro S hS σ a ha hab products hR
  exact count_bound_of_large hb S σ hγ hγb hC hμ0 hμ hη0 hηγ hηq hηC h2 h3 h4 h5 hS.1 hS.2
    ha hab products hR

theorem fixedWidthSeparation : FixedWidthSeparation := by
  intro b hb α hα
  obtain ⟨μ, c, hμ, hc, hev⟩ := sharedProductsBound b hb α hα
  have hc' : 0 < c / 2 ^ (b + 1) := by positivity
  refine ⟨c / 2 ^ (b + 1), hc', ?_⟩
  refine WithHighProb.mono hev ?_
  filter_upwards [eventually_ge_atTop (2 ^ b), eventually_le_mul_natCast hc' 1] with n hn hn1
  intro S hS σ products hR
  have key := hS σ 2 le_rfl hn products (ScalarSpanRefutation.toCoefficientSpan 2 _ _ le_rfl hR)
  set x : ℝ := c / 2 ^ (b + 1) * n with hx
  have e : c * n / ((2 : ℕ) : ℝ) ^ b = x + x := by
    rw [hx, pow_succ]
    push_cast
    field_simp
    ring
  rw [e] at key
  have hpos : (0 : ℝ) < 2 * productCount products := by
    by_contra hcon
    have h0 : (2 * productCount products : ℝ) = 0 := by
      have : (0 : ℝ) ≤ 2 * productCount products := by positivity
      linarith
    rw [h0, Real.log_zero] at key
    linarith
  have h2 : Real.exp x * Real.exp x ≤ 2 * productCount products := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.2 key).trans_eq (Real.exp_log hpos)
  have h3 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  nlinarith [mul_le_mul_of_nonneg_right h3 (Real.exp_pos x).le]

end B0014
