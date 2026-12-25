module

public import SelbergDefinitions.Interpolation.SignShort
public import SelbergOrthogonality.Interpolation.SignTests
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

theorem phase_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have he : Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * (↑(a - b) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem norm_signedKernel (ε : ℕ → Bool) (n : ℕ) : ‖signedKernel ε n‖ = 1 := by
  rw [signedKernel, norm_prod]
  apply prod_eq_one
  intro p _
  cases ε p <;> norm_num [signValue]

theorem budget_sigma {J : ℕ → Type} [∀ l, Fintype (J l)] (b : (Σ l, J l) → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) {D c : ℝ} {m : ℕ} (_hD : 0 ≤ D) (hc : 0 ≤ c)
    (hcard : ∀ l, (Fintype.card (J l) : ℝ) ≤ D * ((2:ℝ) ^ l) ^ m)
    (hb : ∀ l j, b ⟨l, j⟩ ≤ c / ((2:ℝ) ^ l) ^ (m + 1)) :
    Summable b ∧ ∑' i, b i ≤ 2 * (c * D) := by
  let f (l : ℕ) := c * D * (1 / 2 : ℝ) ^ l
  have hf : Summable f := (summable_geometric_of_norm_lt_one
    (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left _
  have hf' : (∑' l, f l) = 2 * (c * D) := by
    rw [show f = (fun l : ℕ => c * D * (1/2:ℝ) ^ l) by rfl, tsum_mul_left,
      (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).tsum_eq]
    norm_num
    ring
  have hper (l : ℕ) : (∑' j : J l, b ⟨l, j⟩) ≤ f l := by
    rw [tsum_fintype]
    have hx : 0 < (2:ℝ) ^ l := by positivity
    calc ∑ j, b ⟨l, j⟩ ≤ ∑ _j : J l, c / ((2:ℝ) ^ l) ^ (m + 1) := sum_le_sum fun j _ => hb l j
      _ = Fintype.card (J l) * (c / ((2:ℝ) ^ l) ^ (m + 1)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ D * ((2:ℝ) ^ l) ^ m * (c / ((2:ℝ) ^ l) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right (hcard l) (by positivity)
      _ = f l := by
        dsimp [f]
        rw [pow_succ, one_div_pow]
        field_simp
  have hs : Summable (fun l => ∑' j : J l, b ⟨l, j⟩) :=
    hf.of_nonneg_of_le (fun l => tsum_nonneg fun j => hb0 ⟨l, j⟩) hper
  have hbs : Summable b := (summable_sigma_of_nonneg hb0).2 ⟨fun _ => Summable.of_finite, hs⟩
  refine ⟨hbs, ?_⟩
  rw [hbs.tsum_sigma' (fun _ => Summable.of_finite), ← hf']
  exact hs.tsum_le_tsum hper hf

theorem budget_term {K C₁ M h ε₁ : ℝ} {k m : ℕ} (hM : 1 ≤ M) (hh : 0 ≤ h) (hK : 0 < K)
    (hC₁ : 0 < C₁) (_hε₁ : 0 < ε₁) (hk : (m:ℝ) + 1 ≤ ε₁ / 2 * k) :
    (K * M ^ (3 * ε₁ / 2) * h) ^ k / (C₁ * M ^ ε₁ * √(h + 1)) ^ (2 * k) ≤
      (K / C₁ ^ 2) ^ k / M ^ (m + 1) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hden : (C₁ * M ^ ε₁ * √(h + 1)) ^ (2 * k) = C₁ ^ (2 * k) * (M ^ ε₁) ^ (2 * k) * (h + 1) ^ k := by
    rw [mul_pow, mul_pow, pow_mul (√(h + 1)), sq_sqrt (by linarith)]
  have hnum : (K * M ^ (3 * ε₁ / 2) * h) ^ k ≤ K ^ k * (M ^ (3 * ε₁ / 2)) ^ k * (h + 1) ^ k := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (by linarith) k) (by positivity)
  have hpow : (M ^ (3 * ε₁ / 2)) ^ k / (M ^ ε₁) ^ (2 * k) = 1 / (M ^ (ε₁ / 2 * k)) := by
    rw [← rpow_mul_natCast hM0.le, ← rpow_mul_natCast hM0.le, ← rpow_sub hM0, one_div,
      ← rpow_neg hM0.le]
    congr 1
    push_cast
    ring
  have hMk : M ^ ((m:ℝ) + 1) ≤ M ^ (ε₁ / 2 * k) := rpow_le_rpow_of_exponent_le hM hk
  have hMk' : (M ^ (m + 1) : ℝ) = M ^ ((m:ℝ) + 1) := by
    rw [← rpow_natCast]; push_cast; rfl
  rw [hden]
  calc (K * M ^ (3 * ε₁ / 2) * h) ^ k / (C₁ ^ (2 * k) * (M ^ ε₁) ^ (2 * k) * (h + 1) ^ k)
      ≤ K ^ k * (M ^ (3 * ε₁ / 2)) ^ k * (h + 1) ^ k /
          (C₁ ^ (2 * k) * (M ^ ε₁) ^ (2 * k) * (h + 1) ^ k) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (K / C₁ ^ 2) ^ k * ((M ^ (3 * ε₁ / 2)) ^ k / (M ^ ε₁) ^ (2 * k)) := by
        have h1 : (h + 1) ^ k ≠ 0 := by positivity
        rw [div_pow, ← pow_mul, mul_comm 2 k]
        field_simp
    _ = (K / C₁ ^ 2) ^ k / M ^ (ε₁ / 2 * k) := by rw [hpow]; ring
    _ ≤ (K / C₁ ^ 2) ^ k / M ^ (m + 1) := by
        rw [hMk']
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hMk

theorem exists_k_budget {ε₁ : ℝ} (hε₁ : 0 < ε₁) (m : ℕ) : ∃ k : ℕ, 0 < k ∧ (m:ℝ) + 1 ≤ ε₁ / 2 * k := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((2 * ((m:ℝ) + 1)) / ε₁)
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  rw [div_le_iff₀ hε₁] at hk
  push_cast
  nlinarith

theorem short_problem {ι : Type} [Fintype ι] {ε₁ : ℝ} (hε₁ : 0 < ε₁) {C₀ : ℝ}
    (hC₀ : 0 < C₀) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ D₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖D₀ i n‖ ≤ C₀ * (n:ℝ) ^ (3 * ε₁ / 8)) →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
      ∀ ε, P.Satisfied ε → ∀ i l (s h : ℕ), 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
        ‖∑ n ∈ Ico s (s + h), signedKernel ε n • D₀ i n‖ ≤ C * ((2:ℝ) ^ l) ^ ε₁ * √(h:ℝ) := by
  classical
  obtain ⟨k, hk0, hk⟩ := exists_k_budget hε₁ 2
  set A : ℝ := C₀ * 2 ^ (3 * ε₁ / 8)
  have hA : 0 < A := by positivity
  obtain ⟨K, hK, hK'⟩ := sign_problem_of_tests hk0 (show 0 < 3 * ε₁ / 2 by positivity) hA
  let J (l : ℕ) := ι × {sh : Fin (2 ^ l + 1) × Fin (2 ^ l + 1) // sh.1.val + sh.2.val ≤ 2 ^ l}
  let c : ℝ := β / (8 * Fintype.card ι + 1)
  have hc : 0 < c := by positivity
  let C₁ : ℝ := √(K * (1 / c + 1))
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₁sq : C₁ ^ 2 = K * (1 / c + 1) := Real.sq_sqrt (by positivity)
  have hratio : (K / C₁ ^ 2) ^ k ≤ c := by
    rw [hC₁sq]
    have h1 : K / (K * (1 / c + 1)) = c / (1 + c) := by field_simp
    rw [h1]
    have h2 : c / (1 + c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (c / (1 + c)) ^ k ≤ c / (1 + c) := pow_le_of_le_one (by positivity) h2 hk0.ne'
      _ ≤ c := div_le_self hc.le (by linarith)
  refine ⟨2 * C₁, by positivity, fun D₀ hD₀ => ?_⟩
  let R : (Σ l, J l) → SignTest := fun x =>
    { scale := 2 ^ x.1
      start := 2 ^ x.1 + x.2.2.val.1.val
      length := x.2.2.val.2.val
      scale_pos := by positivity
      start_ge := Nat.le_add_right _ _
      end_le := by have := x.2.2.property; omega
      coeff := D₀ x.2.1 }
  let T : (Σ l, J l) → ℝ := fun x => C₁ * ((2:ℝ) ^ x.1) ^ ε₁ * √((x.2.2.val.2.val : ℝ) + 1)
  have hT : ∀ x, 0 < T x := fun x => by dsimp [T]; positivity
  have hcoef : ∀ x n, n ∈ Ico (R x).start ((R x).start + (R x).length) →
      ‖(R x).coeff n‖ ≤ A * ((R x).scale : ℝ) ^ (3 * ε₁ / 2 / 4) := by
    intro x n hn
    have hn' := mem_Ico.mp hn
    have hMn : 2 ^ x.1 ≤ n := (R x).start_ge.trans hn'.1
    have hn2 : n < 2 * 2 ^ x.1 := hn'.2.trans_le (R x).end_le
    have hpos : 0 < n := (Nat.pos_of_ne_zero (by positivity)).trans_le hMn
    refine (hD₀ x.2.1 n hpos).trans ?_
    rw [show 3 * ε₁ / 2 / 4 = 3 * ε₁ / 8 by ring]
    have hle : (n:ℝ) ≤ 2 * ((2 ^ x.1 : ℕ) : ℝ) := by exact_mod_cast hn2.le
    calc C₀ * (n:ℝ) ^ (3 * ε₁ / 8) ≤ C₀ * (2 * ((2 ^ x.1 : ℕ) : ℝ)) ^ (3 * ε₁ / 8) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)) hC₀.le
      _ = A * ((2 ^ x.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8) := by
          rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
  have hbudget : ∀ x, (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k / T x ^ (2 * k) ≤
      c / ((2:ℝ) ^ x.1) ^ (2 + 1) := by
    intro x
    have hM : (1:ℝ) ≤ (2:ℝ) ^ x.1 := one_le_pow₀ (by norm_num)
    have h := budget_term (K := K) (C₁ := C₁) (h := (x.2.2.val.2.val : ℝ)) (k := k) (m := 2) hM
      (Nat.cast_nonneg _) hK hC₁ hε₁ hk
    have hs : ((R x).scale : ℝ) = (2:ℝ) ^ x.1 := by simp [R]
    rw [hs]
    refine h.trans ?_
    exact div_le_div_of_nonneg_right hratio (by positivity)
  have hcard : ∀ l, (Fintype.card (J l) : ℝ) ≤ (4 * Fintype.card ι) * ((2:ℝ) ^ l) ^ 2 := by
    intro l
    have h1 : Fintype.card (J l) ≤ Fintype.card ι * (2 ^ l + 1) ^ 2 := by
      simp only [J, Fintype.card_prod]
      apply Nat.mul_le_mul_left
      exact (Fintype.card_subtype_le _).trans (by simp [sq])
    have h2 : ((2 ^ l + 1 : ℕ) : ℝ) ≤ 2 * (2:ℝ) ^ l := by
      push_cast; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := l) (by norm_num)]
    calc (Fintype.card (J l) : ℝ) ≤ Fintype.card ι * ((2 ^ l + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
      _ ≤ Fintype.card ι * (2 * (2:ℝ) ^ l) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
      _ = _ := by ring
  have hb0 : ∀ x, 0 ≤ (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k / T x ^ (2 * k) :=
    fun x => by have := hT x; positivity
  obtain ⟨hsum, htot⟩ := budget_sigma _ hb0 (by positivity) hc.le hcard (fun l j => hbudget ⟨l, j⟩)
  obtain ⟨P, hPb, hPgood⟩ := hK' R T hcoef hT hsum
  refine ⟨_, P, ?_, fun ε hε i l s h hs hsh => ?_⟩
  · simp only [hPb]
    refine htot.trans ?_
    dsimp [c]
    rw [show 2 * (β / (8 * (Fintype.card ι : ℝ) + 1) * (4 * Fintype.card ι)) =
      β * (8 * Fintype.card ι / (8 * Fintype.card ι + 1)) by ring]
    exact mul_le_of_le_one_right hβ.le ((div_le_one (by positivity)).mpr (by linarith))
  · rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    have hsh' : (s - 2 ^ l) + h ≤ 2 ^ l := by omega
    let x : Σ l, J l := ⟨l, i, ⟨(⟨s - 2 ^ l, by omega⟩, ⟨h, by omega⟩), hsh'⟩⟩
    have hx := hPgood ε hε x
    have hstart : (R x).start = s := by simp [R, x]; omega
    have hlen : (R x).length = h := by simp [R, x]
    have heval : (R x).eval ε = ∑ n ∈ Ico s (s + h), signedKernel ε n • D₀ i n := by
      simp only [SignTest.eval, hstart, hlen]
      rfl
    rw [heval] at hx
    refine hx.trans ?_
    dsimp [T, x]
    have hh1 : √((h:ℝ) + 1) ≤ 2 * √h := by
      rw [show (2:ℝ) * √h = √(4 * h) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      apply Real.sqrt_le_sqrt
      have : (1:ℝ) ≤ h := by exact_mod_cast hh
      linarith
    calc C₁ * ((2:ℝ) ^ l) ^ ε₁ * √((h:ℝ) + 1) ≤ C₁ * ((2:ℝ) ^ l) ^ ε₁ * (2 * √h) :=
          mul_le_mul_of_nonneg_left hh1 (by positivity)
      _ = 2 * C₁ * ((2:ℝ) ^ l) ^ ε₁ * √h := by ring

theorem phaseCoeff_sub_le {A : ℕ → ℂ} {ψ : ℝ → ℝ} {d : ℕ} (hd : 1 ≤ d) {M r v r' v' σ : ℝ}
    (hσ : |σ| = 1) {n : ℕ} (hM : 0 < M) (hn : (n:ℝ) ≤ 2 * M) {Bψ Lψ : ℝ} (hL : 0 ≤ Lψ)
    (hψ : ∀ x, |ψ x| ≤ Bψ) (hψL : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|) :
    ‖phaseCoeff A ψ d M r v σ n - phaseCoeff A ψ d M r' v' σ n‖ ≤
      ‖A n‖ * (Lψ * 2 * |r - r'| + Bψ * (4 * π) * |v - v'|) := by
  have hn0 : 0 ≤ (n:ℝ) / M := div_nonneg (Nat.cast_nonneg n) hM.le
  have hn2 : (n:ℝ) / M ≤ 2 := (div_le_iff₀ hM).mpr (by linarith)
  have hpow : ((n:ℝ) / M) ^ (2 / (d:ℝ)) ≤ 4 := by
    have hd' : (0:ℝ) ≤ 2 / d := by positivity
    have hd'' : 2 / (d:ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by exact_mod_cast hd)]
      have : (1:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    calc ((n:ℝ) / M) ^ (2 / (d:ℝ)) ≤ (2:ℝ) ^ (2 / (d:ℝ)) := rpow_le_rpow hn0 hn2 hd'
      _ ≤ (2:ℝ) ^ (2:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hd''
      _ = 4 := by norm_num
  have hpow0 : 0 ≤ ((n:ℝ) / M) ^ (2 / (d:ℝ)) := rpow_nonneg hn0 _
  unfold phaseCoeff
  have hfac : ∀ a b c b' c' : ℂ, a * b * c - a * b' * c' = a * (b * c - b' * c') :=
    fun _ _ _ _ _ => by ring
  rw [hfac, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  set e := Complex.exp (Complex.I * ↑(σ * π * v * ((n:ℝ) / M) ^ (2 / (d:ℝ))))
  set e' := Complex.exp (Complex.I * ↑(σ * π * v' * ((n:ℝ) / M) ^ (2 / (d:ℝ))))
  have he : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hee : ‖e - e'‖ ≤ π * 4 * |v - v'| := by
    refine (phase_sub_le _ _).trans ?_
    rw [show σ * π * v * ((n:ℝ) / M) ^ (2 / (d:ℝ)) - σ * π * v' * ((n:ℝ) / M) ^ (2 / (d:ℝ)) =
      σ * (π * ((n:ℝ) / M) ^ (2 / (d:ℝ)) * (v - v')) by ring, abs_mul, hσ, one_mul, abs_mul, abs_mul,
      abs_of_pos pi_pos, abs_of_nonneg hpow0]
    gcongr
  have hψd : ‖(ψ (r * n / M) : ℂ) - (ψ (r' * n / M) : ℂ)‖ ≤ Lψ * 2 * |r - r'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (hψL _ _).trans ?_
    rw [show r * n / M - r' * n / M = (r - r') * ((n:ℝ) / M) by ring, abs_mul, abs_of_nonneg hn0]
    calc Lψ * (|r - r'| * ((n:ℝ) / M)) ≤ Lψ * (|r - r'| * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn2 (abs_nonneg _)) hL
      _ = Lψ * 2 * |r - r'| := by ring
  have hB : 0 ≤ Bψ := (abs_nonneg _).trans (hψ 0)
  calc ‖(ψ (r * n / M) : ℂ) * e - (ψ (r' * n / M) : ℂ) * e'‖
      = ‖((ψ (r * n / M) : ℂ) - (ψ (r' * n / M) : ℂ)) * e + (ψ (r' * n / M) : ℂ) * (e - e')‖ := by
        congr 1; ring
    _ ≤ ‖(ψ (r * n / M) : ℂ) - (ψ (r' * n / M) : ℂ)‖ * ‖e‖ + ‖(ψ (r' * n / M) : ℂ)‖ * ‖e - e'‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ Lψ * 2 * |r - r'| * 1 + Bψ * (π * 4 * |v - v'|) := by
        rw [he]
        gcongr
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hψ _
    _ = Lψ * 2 * |r - r'| + Bψ * (4 * π) * |v - v'| := by ring

private theorem phase_grid_distance {M r : ℝ} (hM : 0 < M) (hr : 1 / 2 ≤ r) :
    |r - (1 / 2 + 3 / 2 * ((⌊(r - 1 / 2) * (2 * M / 3)⌋₊ : ℕ) / M))| ≤ 2 / M := by
  let a := ⌊(r - 1 / 2) * (2 * M / 3)⌋₊
  have h0 : 0 ≤ (r - 1 / 2) * (2 * M / 3) := mul_nonneg (sub_nonneg.mpr hr) (by positivity)
  have hlo : (a : ℝ) ≤ (r - 1 / 2) * (2 * M / 3) := Nat.floor_le h0
  have hhi : (r - 1 / 2) * (2 * M / 3) < a + 1 := Nat.lt_floor_add_one _
  have hdist : r - (1 / 2 + 3 / 2 * (a / M)) =
      ((r - 1 / 2) * (2 * M / 3) - a) * (3 / 2) / M := by
    field_simp
    ring
  have hdist0 : 0 ≤ ((r - 1 / 2) * (2 * M / 3) - a) * (3 / 2) / M :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (by norm_num)) hM.le
  change |r - (1 / 2 + 3 / 2 * (a / M))| ≤ 2 / M
  rw [hdist, abs_of_nonneg hdist0, div_le_div_iff_of_pos_right hM]
  nlinarith only [hhi]

theorem phase_problem {ι : Type} [Fintype ι] (ψ : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) {C₀ : ℝ} (hC₀ : 0 < C₀) {Bψ Lψ : ℝ} (hL : 0 ≤ Lψ)
    (hψ : ∀ x, |ψ x| ≤ Bψ) (hψL : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ι → ℕ → ℂ, (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n:ℝ) ^ (3 * ε₁ / 8)) →
      ∃ (I : Type) (P : SignCylinderProblem I), ∑' j, P.bound j ≤ β ∧
      ∀ ε, P.Satisfied ε → ∀ i l (σ : Bool) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v →
        v ≤ ((2:ℝ) ^ l) ^ 4 →
        ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
          signedKernel ε n • phaseCoeff (A₀ i) ψ d ((2:ℝ) ^ l) r v (if σ then 1 else -1) n‖ ≤
          C * ((2:ℝ) ^ l) ^ (1 / 2 + ε₁) := by
  classical
  obtain ⟨k, hk0, hk⟩ := exists_k_budget hε₁ 6
  have hB : 0 ≤ Bψ := (abs_nonneg _).trans (hψ 0)
  set A : ℝ := C₀ * 2 ^ (3 * ε₁ / 8) * (Bψ + 1)
  have hA : 0 < A := by positivity
  obtain ⟨K, hK, hK'⟩ := sign_problem_of_tests hk0 (show 0 < 3 * ε₁ / 2 by positivity) hA
  let J (l : ℕ) := ι × Bool × Fin (2 ^ l + 1) × Fin ((2 ^ l) ^ 5 + 1)
  let c : ℝ := β / (32 * Fintype.card ι + 1)
  have hc : 0 < c := by positivity
  let C₁ : ℝ := √(K * (1 / c + 1))
  have hC₁ : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hC₁sq : C₁ ^ 2 = K * (1 / c + 1) := Real.sq_sqrt (by positivity)
  have hratio : (K / C₁ ^ 2) ^ k ≤ c := by
    rw [hC₁sq]
    have h1 : K / (K * (1 / c + 1)) = c / (1 + c) := by field_simp
    rw [h1]
    have h2 : c / (1 + c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc (c / (1 + c)) ^ k ≤ c / (1 + c) := pow_le_of_le_one (by positivity) h2 hk0.ne'
      _ ≤ c := div_le_self hc.le (by linarith)
  let E : ℝ := C₀ * 2 ^ (3 * ε₁ / 8) * (Lψ * 2 * 2 + Bψ * (4 * π) * 1)
  have hB0 : 0 ≤ Bψ := (abs_nonneg _).trans (hψ 0)
  refine ⟨2 * C₁ + E + 1, by positivity, fun A₀ hA₀ => ?_⟩
  let gr (l : ℕ) (a : ℕ) : ℝ := 1 / 2 + 3 / 2 * (a / (2:ℝ) ^ l)
  let gv (l : ℕ) (b : ℕ) : ℝ := b / (2:ℝ) ^ l
  let sg (σ : Bool) : ℝ := if σ then 1 else -1
  let R : (Σ l, J l) → SignTest := fun x =>
    { scale := 2 ^ x.1
      start := 2 ^ x.1
      length := 2 ^ x.1
      scale_pos := by positivity
      start_ge := le_rfl
      end_le := by omega
      coeff := phaseCoeff (A₀ x.2.1) ψ d ((2:ℝ) ^ x.1) (gr x.1 x.2.2.2.1) (gv x.1 x.2.2.2.2) (sg x.2.2.1) }
  let T : (Σ l, J l) → ℝ := fun x => C₁ * ((2:ℝ) ^ x.1) ^ ε₁ * √(((2:ℝ) ^ x.1) + 1)
  have hT : ∀ x, 0 < T x := fun x => by dsimp [T]; positivity
  have hcoef : ∀ x n, n ∈ Ico (R x).start ((R x).start + (R x).length) →
      ‖(R x).coeff n‖ ≤ A * ((R x).scale : ℝ) ^ (3 * ε₁ / 2 / 4) := by
    intro x n hn
    have hn' := mem_Ico.mp hn
    have hMn : 2 ^ x.1 ≤ n := hn'.1
    have hn2 : n < 2 * 2 ^ x.1 := by have := hn'.2; simp [R] at this; omega
    have hpos : 0 < n := (Nat.pos_of_ne_zero (by positivity)).trans_le hMn
    rw [show 3 * ε₁ / 2 / 4 = 3 * ε₁ / 8 by ring]
    have hle : (n:ℝ) ≤ 2 * ((2 ^ x.1 : ℕ) : ℝ) := by exact_mod_cast hn2.le
    have hAn : ‖A₀ x.2.1 n‖ ≤ C₀ * 2 ^ (3 * ε₁ / 8) * ((2 ^ x.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8) := by
      refine (hA₀ x.2.1 n hpos).trans ?_
      calc C₀ * (n:ℝ) ^ (3 * ε₁ / 8) ≤ C₀ * (2 * ((2 ^ x.1 : ℕ) : ℝ)) ^ (3 * ε₁ / 8) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)) hC₀.le
        _ = _ := by rw [mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
    simp only [R, phaseCoeff, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    calc ‖A₀ x.2.1 n‖ * |ψ (gr x.1 x.2.2.2.1 * n / (2:ℝ) ^ x.1)| ≤
        (C₀ * 2 ^ (3 * ε₁ / 8) * ((2 ^ x.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8)) * (Bψ + 1) :=
          mul_le_mul hAn ((hψ _).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = A * ((2 ^ x.1 : ℕ) : ℝ) ^ (3 * ε₁ / 8) := by ring
  have hbudget : ∀ x, (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k / T x ^ (2 * k) ≤
      c / ((2:ℝ) ^ x.1) ^ (6 + 1) := by
    intro x
    have hM : (1:ℝ) ≤ (2:ℝ) ^ x.1 := one_le_pow₀ (by norm_num)
    have h := budget_term (K := K) (C₁ := C₁) (h := (2:ℝ) ^ x.1) (k := k) (m := 6) hM
      (by positivity) hK hC₁ hε₁ hk
    have hs : ((R x).scale : ℝ) = (2:ℝ) ^ x.1 := by simp [R]
    rw [hs]
    refine h.trans ?_
    exact div_le_div_of_nonneg_right hratio (by positivity)
  have hcard : ∀ l, (Fintype.card (J l) : ℝ) ≤ (8 * Fintype.card ι) * ((2:ℝ) ^ l) ^ 6 := by
    intro l
    have hM : (1:ℝ) ≤ (2:ℝ) ^ l := one_le_pow₀ (by norm_num)
    have h1 : (Fintype.card (J l) : ℝ) = Fintype.card ι * 2 * ((2:ℝ) ^ l + 1) * (((2:ℝ) ^ l) ^ 5 + 1) := by
      simp only [J, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      ring
    rw [h1]
    have h2 : ((2:ℝ) ^ l + 1) * (((2:ℝ) ^ l) ^ 5 + 1) ≤ 4 * ((2:ℝ) ^ l) ^ 6 := by
      have h5 : (1:ℝ) ≤ ((2:ℝ) ^ l) ^ 5 := one_le_pow₀ hM
      nlinarith
    calc (Fintype.card ι : ℝ) * 2 * ((2:ℝ) ^ l + 1) * (((2:ℝ) ^ l) ^ 5 + 1) =
        Fintype.card ι * 2 * (((2:ℝ) ^ l + 1) * (((2:ℝ) ^ l) ^ 5 + 1)) := by ring
      _ ≤ Fintype.card ι * 2 * (4 * ((2:ℝ) ^ l) ^ 6) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hb0 : ∀ x, 0 ≤ (K * ((R x).scale : ℝ) ^ (3 * ε₁ / 2) * (R x).length) ^ k / T x ^ (2 * k) :=
    fun x => by have := hT x; positivity
  obtain ⟨hsum, htot⟩ := budget_sigma _ hb0 (by positivity) hc.le hcard (fun l j => hbudget ⟨l, j⟩)
  obtain ⟨P, hPb, hPgood⟩ := hK' R T hcoef hT hsum
  refine ⟨_, P, ?_, fun ε hε i l σb r v hr1 hr2 hv0 hv1 => ?_⟩
  · simp only [hPb]
    refine htot.trans ?_
    dsimp [c]
    rw [show 2 * (β / (32 * (Fintype.card ι : ℝ) + 1) * (8 * Fintype.card ι)) =
      β * (16 * Fintype.card ι / (32 * Fintype.card ι + 1)) by ring]
    exact mul_le_of_le_one_right hβ.le ((div_le_one (by positivity)).mpr (by linarith))
  set M : ℝ := (2:ℝ) ^ l
  have hM1 : (1:ℝ) ≤ M := one_le_pow₀ (by norm_num)
  have hM0 : 0 < M := by positivity
  have hMnat : ((2 ^ l : ℕ) : ℝ) = M := by push_cast; rfl
  set a : ℕ := ⌊(r - 1 / 2) * (2 * M / 3)⌋₊
  set b : ℕ := ⌊v * M⌋₊
  have ha0 : 0 ≤ (r - 1 / 2) * (2 * M / 3) := mul_nonneg (by linarith) (by positivity)
  have hb0' : 0 ≤ v * M := mul_nonneg hv0 hM0.le
  have ha : a < 2 ^ l + 1 := by
    have h1 : (a:ℝ) ≤ (r - 1 / 2) * (2 * M / 3) := Nat.floor_le ha0
    have h2 : (r - 1 / 2) * (2 * M / 3) ≤ M := by nlinarith
    have h3 : (a:ℝ) < M + 1 := by linarith
    rw [← hMnat] at h3
    exact_mod_cast h3
  have hb : b < (2 ^ l) ^ 5 + 1 := by
    have h1 : (b:ℝ) ≤ v * M := Nat.floor_le hb0'
    have h2 : v * M ≤ M ^ 5 := by
      calc v * M ≤ M ^ 4 * M := mul_le_mul_of_nonneg_right hv1 hM0.le
        _ = M ^ 5 := by ring
    have h3 : (b:ℝ) < M ^ 5 + 1 := by linarith
    rw [← hMnat] at h3
    exact_mod_cast h3
  have hra : |r - gr l a| ≤ 2 / M := phase_grid_distance hM0 hr1
  have hvb : |v - gv l b| ≤ 1 / M := by
    have h1 : (b:ℝ) ≤ v * M := Nat.floor_le hb0'
    have h2 : v * M < b + 1 := Nat.lt_floor_add_one _
    have he : gv l b = b / M := rfl
    rw [he, abs_le]
    constructor
    · have : (b:ℝ) / M ≤ v := by rw [div_le_iff₀ hM0]; linarith
      have h4 : 0 ≤ 1 / M := by positivity
      linarith
    · rw [show v - (b:ℝ) / M = (v * M - b) / M by field_simp]
      rw [div_le_div_iff_of_pos_right hM0]
      linarith
  set σ : ℝ := if σb then 1 else -1
  have hσ : |σ| = 1 := by cases σb <;> simp [σ]
  let x : Σ l, J l := ⟨l, i, σb, ⟨a, ha⟩, ⟨b, hb⟩⟩
  have hx := hPgood ε hε x
  have heval : (R x).eval ε = ∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
      signedKernel ε n • phaseCoeff (A₀ i) ψ d M (gr l a) (gv l b) σ n := by
    simp only [SignTest.eval, R, x]
    rw [show 2 ^ l + 2 ^ l = 2 * 2 ^ l by ring]
  rw [heval] at hx
  have hdiff : ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M r v σ n -
      ∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M (gr l a) (gv l b) σ n‖ ≤
      E * M ^ (3 * ε₁ / 8) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
        ‖signedKernel ε n • phaseCoeff (A₀ i) ψ d M r v σ n -
          signedKernel ε n • phaseCoeff (A₀ i) ψ d M (gr l a) (gv l b) σ n‖ ≤ E * M ^ (3 * ε₁ / 8) / M := by
      intro n hn
      have hn' := mem_Ico.mp hn
      have hpos : 0 < n := (Nat.pos_of_ne_zero (by positivity)).trans_le hn'.1
      have hle : (n:ℝ) ≤ 2 * M := by rw [← hMnat]; exact_mod_cast hn'.2.le
      rw [← smul_sub, norm_smul, norm_signedKernel, one_mul]
      refine (phaseCoeff_sub_le hd hσ hM0 hle hL hψ hψL).trans ?_
      have hAn : ‖A₀ i n‖ ≤ C₀ * 2 ^ (3 * ε₁ / 8) * M ^ (3 * ε₁ / 8) := by
        refine (hA₀ i n hpos).trans ?_
        calc C₀ * (n:ℝ) ^ (3 * ε₁ / 8) ≤ C₀ * (2 * M) ^ (3 * ε₁ / 8) :=
              mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)) hC₀.le
          _ = _ := by rw [mul_rpow (by norm_num) hM0.le]; ring
      have hin : Lψ * 2 * |r - gr l a| + Bψ * (4 * π) * |v - gv l b| ≤
          (Lψ * 2 * 2 + Bψ * (4 * π) * 1) / M := by
        have e1 := mul_le_mul_of_nonneg_left hra (show 0 ≤ Lψ * 2 by positivity)
        have e2 := mul_le_mul_of_nonneg_left hvb (show 0 ≤ Bψ * (4 * π) by positivity)
        calc _ ≤ Lψ * 2 * (2 / M) + Bψ * (4 * π) * (1 / M) := add_le_add e1 e2
          _ = _ := by ring
      calc ‖A₀ i n‖ * (Lψ * 2 * |r - gr l a| + Bψ * (4 * π) * |v - gv l b|) ≤
          (C₀ * 2 ^ (3 * ε₁ / 8) * M ^ (3 * ε₁ / 8)) * ((Lψ * 2 * 2 + Bψ * (4 * π) * 1) / M) :=
            mul_le_mul hAn hin (by positivity) (by positivity)
        _ = E * M ^ (3 * ε₁ / 8) / M := by dsimp [E]; ring
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * 2 ^ l - 2 ^ l = 2 ^ l by omega, hMnat]
    field_simp
    rfl
  have hfin : ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M r v σ n‖ ≤
      C₁ * M ^ ε₁ * √(M + 1) + E * M ^ (3 * ε₁ / 8) := by
    have := norm_le_norm_sub_add (∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M r v σ n)
      (∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M (gr l a) (gv l b) σ n)
    have hxT : ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), signedKernel ε n • phaseCoeff (A₀ i) ψ d M (gr l a) (gv l b) σ n‖ ≤
        C₁ * M ^ ε₁ * √(M + 1) := hx
    linarith
  refine hfin.trans ?_
  have hsq : √(M + 1) ≤ 2 * M ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show (2:ℝ) * √M = √(4 * M) by
      rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp1 : M ^ ε₁ * M ^ (1 / 2 : ℝ) = M ^ (1 / 2 + ε₁) := by
    rw [← rpow_add hM0]; ring_nf
  have hp2 : M ^ (3 * ε₁ / 8) ≤ M ^ (1 / 2 + ε₁) := rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hp3 : 0 ≤ M ^ (1 / 2 + ε₁) := by positivity
  calc C₁ * M ^ ε₁ * √(M + 1) + E * M ^ (3 * ε₁ / 8) ≤
      C₁ * M ^ ε₁ * (2 * M ^ (1 / 2 : ℝ)) + E * M ^ (1 / 2 + ε₁) := by
        gcongr
    _ = 2 * C₁ * M ^ (1 / 2 + ε₁) + E * M ^ (1 / 2 + ε₁) := by rw [← hp1]; ring
    _ ≤ (2 * C₁ + E + 1) * M ^ (1 / 2 + ε₁) := by nlinarith

end Selberg.Interpolation
