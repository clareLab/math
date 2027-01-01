module

public import B0077.Choi.Factorization
public import B0077.Choi.PairVector
public import B0077.Choi.Sampling
public import B0077.Determinant.CutEntropy

@[expose] public section

namespace B0077

open Matrix Finset

variable {n q : ℕ}

theorem frobeniusNorm_sq_smul {κ μ : Type*} [Fintype κ] [Fintype μ] (a : ℂ) (A : Matrix κ μ ℂ) :
    frobeniusNorm (a • A) ^ 2 = ‖a‖ ^ 2 * frobeniusNorm A ^ 2 := by
  simp only [frobeniusNorm_sq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem exists_sum_productOperator_approximation (hq : 0 < q) (hn : 0 < n) {X : Type*}
    [Fintype X] (L : Finset X) (c : X → ℂ) (T : X → ℝ)
    (V : X → (Fin n → Fin 2) → Fin n → Matrix (Fin q) (Fin q) ℂ) (hc : ∀ x ∈ L, c x ≠ 0)
    (hT : ∀ x ∈ L, 0 < T x) (hV : ∀ x ∈ L, ∀ b i, V x b i ∈ unitaryGroup (Fin q) ℂ) :
    ∃ (M : ℕ) (c' : Fin M → ℂ) (V' : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ a i, V' a i ∈ unitaryGroup (Fin q) ℂ) ∧
      (M : ℝ) ≤ n * (∑ x ∈ L, ‖c x‖ * T x) ^ 2 + 2 ∧
      ∑ a, ‖c' a‖ ≤ ∑ x ∈ L, ‖c x‖ * T x ∧
      frobeniusNorm (∑ a, c' a • productOperator (V' a) -
        ∑ x ∈ L, c x • (((T x / 2 ^ n : ℝ) : ℂ) • ∑ b, productOperator (V x b))) ^ 2 ≤
          (q : ℝ) ^ n / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases L.eq_empty_or_nonempty with hL | hL
  · refine ⟨1, fun _ => 0, fun _ _ => 1, fun _ _ => one_mem _, ?_, ?_, ?_⟩
    · simp [hL]
    · simp [hL]
    · simp only [hL, Finset.sum_empty, zero_smul, Finset.sum_const_zero, sub_zero]
      rw [frobeniusNorm_sq]
      simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero]
      positivity
  set S := ∑ x ∈ L, ‖c x‖ * T x with hS
  have hS0 : 0 < S := Finset.sum_pos (fun x hx => mul_pos (norm_pos_iff.mpr (hc x hx)) (hT x hx))
    hL
  let w : {x // x ∈ L} × (Fin n → Fin 2) → ℝ := fun ω => ‖c ω.1‖ * T ω.1 / (2 ^ n * S)
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω =>
    div_nonneg (mul_nonneg (norm_nonneg _) (hT ω.1 ω.1.2).le) (by positivity)
  have hw1 : ∑ ω, w ω = 1 := by
    rw [Fintype.sum_prod_type]
    have e : ∀ x : {x // x ∈ L}, ∑ b : Fin n → Fin 2, w (x, b) = ‖c x.1‖ * T x.1 / S :=
      fun x => by
        simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_coe_sort L (fun x => ‖c x‖ * T x / S),
      ← Finset.sum_div, ← hS, div_self hS0.ne']
  let Z : {x // x ∈ L} × (Fin n → Fin 2) → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ :=
    fun ω => ((S : ℂ) * (c ω.1 / (‖c ω.1‖ : ℂ))) • productOperator (V ω.1 ω.2)
  have hnc : ∀ x ∈ L, ‖(S : ℂ) * (c x / (‖c x‖ : ℂ))‖ = S := fun x hx => by
    have h0 : ‖c x‖ ≠ 0 := norm_ne_zero_iff.mpr (hc x hx)
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hS0, abs_norm, div_self h0, mul_one]
  have hZ : ∀ ω, frobeniusNorm (Z ω) ^ 2 ≤ S ^ 2 * (q : ℝ) ^ n := fun ω => by
    simp only [Z]
    rw [frobeniusNorm_sq_smul, hnc ω.1 ω.1.2,
      frobeniusNorm_sq_of_mem_unitaryGroup (productOperator_mem_unitaryGroup (hV ω.1 ω.1.2 ω.2)),
      Fintype.card_fun, Fintype.card_fin]
    exact le_of_eq (by simp [Fintype.card_fin])
  have hΦ : ∑ ω, (w ω : ℂ) • Z ω =
      ∑ x ∈ L, c x • (((T x / 2 ^ n : ℝ) : ℂ) • ∑ b, productOperator (V x b)) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [w, Z, smul_smul]
    congr 1
    have h0 : (‖c x.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hc x.1 x.2)
    have hS1 : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
    push_cast
    field_simp
  set M := ⌈(n : ℝ) * S ^ 2⌉₊ + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hM1 : (n : ℝ) * S ^ 2 ≤ M := by
    rw [hMdef]
    push_cast
    linarith [Nat.le_ceil ((n : ℝ) * S ^ 2)]
  have hM2 : (M : ℝ) ≤ n * S ^ 2 + 2 := by
    rw [hMdef]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ n * S ^ 2)]
  obtain ⟨γ, hγ⟩ := exists_sample_frobeniusNorm_le hw0 hw1 Z hZ hM
  refine ⟨M, fun a => (M : ℂ)⁻¹ * ((S : ℂ) * (c (γ a).1 / (‖c (γ a).1‖ : ℂ))),
    fun a => V (γ a).1 (γ a).2, fun a i => hV _ (γ a).1.2 _ i, hM2, ?_, ?_⟩
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    calc ∑ a, ‖(M : ℂ)⁻¹ * ((S : ℂ) * (c (γ a).1 / (‖c (γ a).1‖ : ℂ)))‖
        = ∑ _a : Fin M, (M : ℝ)⁻¹ * S := Finset.sum_congr rfl fun a _ => by
          rw [norm_mul, hnc _ (γ a).1.2, norm_inv, Complex.norm_natCast]
      _ = S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ ≤ S := le_rfl
  · have he : ∑ a, ((M : ℂ)⁻¹ * ((S : ℂ) * (c (γ a).1 / (‖c (γ a).1‖ : ℂ)))) •
        productOperator (V (γ a).1 (γ a).2) = (M : ℂ)⁻¹ • ∑ t, Z (γ t) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [Z, smul_smul]
    rw [he, ← hΦ]
    refine hγ.trans ?_
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    rw [div_le_div_iff₀ hMpos hn']
    have hq' : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hM1 hq']

end B0077
