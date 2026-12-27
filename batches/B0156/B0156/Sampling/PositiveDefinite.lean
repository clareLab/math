module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import B0156.Concentration.MatrixChernoff
public import B0156.Elementary.AboveThreshold

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma conj_le_conj {X X' : Matrix ι ι ℂ} (h : X ≤ X') (C : Matrix ι ι ℂ) :
    Cᴴ * X * C ≤ Cᴴ * X' * C := by
  rw [Matrix.le_iff] at h ⊢
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact h.conjTranspose_mul_mul_same C

lemma conj_conj_cancel {C B : Matrix ι ι ℂ} (hCB : C * B = 1) (X : Matrix ι ι ℂ) :
    Bᴴ * (Cᴴ * X * C) * B = X := by
  calc Bᴴ * (Cᴴ * X * C) * B = (C * B)ᴴ * X * (C * B) := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = X := by rw [hCB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

lemma exists_congruence_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hAc : (c : ℂ) • 1 ≤ A) : ∃ C B : Matrix ι ι ℂ, Cᴴ * A * C = 1 ∧ C * B = 1 := by
  set U := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U * star U = 1 := (unitary_mul_star hA)
  have hU' : star U * U = 1 := (star_mul_unitary hA)
  have hAe := (eq_conj_diagonal hA)
  set lam := hA.eigenvalues
  have hpos : ∀ i, 0 < lam i := by
    intro i
    refine lt_of_lt_of_le hc (le_of_smul_one_le_of_eigen hAc
      ((WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)) ?_)
    rw [hA.mulVec_eigenvectorBasis i]
    ext j
    simp [Complex.real_smul, lam]
  have hs : ∀ i, (Real.sqrt (lam i) : ℂ) ≠ 0 := fun i =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hpos i)).ne'
  have hss : ∀ i, (Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ) = (lam i : ℂ) := fun i => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos i).le]
  set D := diagonal (fun i => (lam i : ℂ))
  set Dinv := diagonal (fun i => ((Real.sqrt (lam i) : ℂ))⁻¹)
  set Dsq := diagonal (fun i => (Real.sqrt (lam i) : ℂ))
  have hDinv : Dinvᴴ = Dinv := by
    simp only [Dinv, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  refine ⟨U * Dinv, Dsq * star U, ?_, ?_⟩
  · calc (U * Dinv)ᴴ * A * (U * Dinv) = Dinv * (star U * U) * D * (star U * U) * Dinv := by
          rw [conjTranspose_mul, hDinv, ← star_eq_conjTranspose, hAe]
          simp only [Matrix.mul_assoc]
          rfl
      _ = Dinv * D * Dinv := by rw [hU', Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
          simp only [Dinv, D, diagonal_mul_diagonal]
          rw [← diagonal_one]
          congr 1
          funext i
          rw [← hss i]
          field_simp [hs i]
  · have hd : Dinv * Dsq = 1 := by
      simp only [Dinv, Dsq, diagonal_mul_diagonal]
      rw [← diagonal_one]
      congr 1
      funext i
      exact inv_mul_cancel₀ (hs i)
    calc U * Dinv * (Dsq * star U) = U * (Dinv * Dsq) * star U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd, Matrix.mul_one, hU]

lemma two_pow_mul_exp_lt_one (n : ℕ) :
    2 * (2 : ℝ) ^ n * Real.exp (-(3 * ((n : ℝ) + 3) / 4)) < 1 := by
  have h2 : 2 * (2 : ℝ) ^ n = Real.exp (((n + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos, pow_succ]
    ring
  rw [h2, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
  have hl := Real.log_two_lt_d9
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm := mul_lt_mul_of_pos_left hl (by positivity : (0 : ℝ) < n + 1)
  push_cast
  linarith

theorem positiveDefiniteUpperBound : PositiveDefiniteUpperBound := by
  intro M a b ε hM hab hε0 hε1 n H hH w₀ hw₀
  obtain ⟨ha, -, hb⟩ := eigen_data hM hab
  obtain ⟨ha1, hb1, -, -⟩ := hab
  set x := 3 * (b / a) * (n + 3) / ε ^ 2
  have hx : 0 < x := by positivity
  have hceil0 : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx.le
  set W := ∑ T ∈ H, w₀ T
  by_cases hW : W = 0
  · have hz : ∀ T ∈ H, w₀ T = 0 := (sum_eq_zero_iff_of_nonneg fun T _ => hw₀ T).mp hW
    have h0 : hamiltonian M H w₀ = 0 := hamiltonian_eq_zero M hz
    have h1 : hamiltonian M H (fun _ => 0) = 0 := hamiltonian_eq_zero M fun _ _ => rfl
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
    · rw [h0, h1, smul_zero]
    · rw [h0, h1, smul_zero]
    · simpa [supportCard] using (by exact_mod_cast hceil0 : (0 : ℝ) ≤ ⌈x⌉)
  have hWpos : 0 < W := lt_of_le_of_ne (sum_nonneg fun T _ => hw₀ T) (Ne.symm hW)
  set A := hamiltonian M H w₀
  have hAlow : ((W * a : ℝ) : ℂ) • (1 : Operator n) ≤ A :=
    smul_one_le_hamiltonian ha1 H hH w₀ hw₀
  have hAupp : A ≤ ((W * b : ℝ) : ℂ) • (1 : Operator n) :=
    hamiltonian_le_smul_one hb1 H hH w₀ hw₀
  have hWa : 0 < W * a := mul_pos hWpos ha
  have hAh : A.IsHermitian := by
    have h1 := (Matrix.le_iff.mp hAlow).1
    have h2 := (PosSemidef.one.smul (Complex.zero_le_real.mpr hWa.le) :
      (((W * a : ℝ) : ℂ) • (1 : Operator n)).PosSemidef).1
    simpa using h1.add h2
  obtain ⟨C, B, hCA, hCB⟩ := exists_congruence_one hAh hWa hAlow
  set K := b / a
  have hK : 0 < K := div_pos hb ha
  set p : Fin n × Fin n → ℝ := fun T => w₀ T / W
  set Y : Fin n × Fin n → Operator n := fun T => (W : ℂ) • (Cᴴ * localTerm M T.1 T.2 * C)
  have hp : ∀ T ∈ H, 0 ≤ p T := fun T _ => div_nonneg (hw₀ T) hWpos.le
  have hp1 : ∑ T ∈ H, p T = 1 := by
    simp only [p]
    rw [← sum_div]
    exact div_self hW
  have hY : ∀ T ∈ H, (Y T).PosSemidef := fun T hT =>
    ((posSemidef_localTerm hM.posSemidef (hH T hT)).conjTranspose_mul_mul_same C).smul
      (Complex.zero_le_real.mpr hWpos.le)
  have hCC : ((W * a : ℝ) : ℂ) • (Cᴴ * C) ≤ 1 := by
    have h := conj_le_conj hAlow C
    rwa [hCA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  have hYK : ∀ T ∈ H, Y T ≤ (K : ℂ) • 1 := by
    intro T hT
    have hMT : localTerm M T.1 T.2 ≤ (b : ℂ) • (1 : Operator n) := by
      rw [← localTerm_one (hH T hT), ← localTerm_smul]
      exact localTerm_mono hb1 (hH T hT)
    have h1 := conj_le_conj hMT C
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h1
    calc Y T ≤ (W : ℂ) • ((b : ℂ) • (Cᴴ * C)) := smul_le_smul_of_nonneg_real h1 hWpos.le
      _ = (K : ℂ) • (((W * a : ℝ) : ℂ) • (Cᴴ * C)) := by
          rw [real_smul_smul, real_smul_smul]
          congr 2
          simp only [K]
          field_simp
      _ ≤ (K : ℂ) • 1 := smul_le_smul_of_nonneg_real hCC hK.le
  have hmean : ∑ T ∈ H, (p T : ℂ) • Y T = 1 := by
    calc ∑ T ∈ H, (p T : ℂ) • Y T = ∑ T ∈ H, Cᴴ * ((w₀ T : ℂ) • localTerm M T.1 T.2) * C := by
          refine sum_congr rfl fun T _ => ?_
          simp only [p, Y]
          rw [real_smul_smul, Matrix.mul_smul, Matrix.smul_mul]
          congr 2
          field_simp
      _ = Cᴴ * A * C := by
          rw [← Matrix.sum_mul, ← Matrix.mul_sum]
          rfl
      _ = 1 := hCA
  set N := ⌈x⌉.toNat
  have hNZ : ((N : ℕ) : ℤ) = ⌈x⌉ := Int.toNat_of_nonneg hceil0
  have hNR : (N : ℝ) = (⌈x⌉ : ℝ) := by
    rw [← hNZ]
    norm_cast
  have hNx : x ≤ N := hNR ▸ Int.le_ceil x
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hx hNx
  have hN : 2 * (Fintype.card (Config n) : ℝ) * Real.exp (-(N * ε ^ 2 / (4 * K))) < 1 := by
    rw [Fintype.card_finset, Fintype.card_fin]
    push_cast
    have h1 : 3 * ((n : ℝ) + 3) / 4 ≤ N * ε ^ 2 / (4 * K) := by
      rw [le_div_iff₀ (by positivity)]
      have : x * ε ^ 2 = 3 * K * (n + 3) := by
        simp only [x, K]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_right hNx (sq_nonneg ε)]
    calc 2 * (2 : ℝ) ^ n * Real.exp (-(N * ε ^ 2 / (4 * K)))
        ≤ 2 * (2 : ℝ) ^ n * Real.exp (-(3 * ((n : ℝ) + 3) / 4)) := by
          gcongr
      _ < 1 := two_pow_mul_exp_lt_one n
  obtain ⟨s, hs, hlow, hupp⟩ := exists_sample_two_sided hp hp1 hK hY hYK hmean hε0 hε1 N hN
  set c : Fin n × Fin n → ℕ := fun T => (univ.filter fun k => s k = T).card
  set w : Fin n × Fin n → ℝ := fun T => W / N * c T
  set Msum := ∑ k, localTerm M (s k).1 (s k).2
  have hfib : ∑ T ∈ H, ((c T : ℕ) : ℂ) • localTerm M T.1 T.2 = Msum := by
    simp only [Msum]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := H) (g := s) (fun k _ => hs k)
      (f := fun k => localTerm M (s k).1 (s k).2)]
    refine sum_congr rfl fun T _ => ?_
    show ((univ.filter fun k => s k = T).card : ℂ) • localTerm M T.1 T.2 = _
    rw [Nat.cast_smul_eq_nsmul, ← sum_const]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  have hham : hamiltonian M H w = ((W / N : ℝ) : ℂ) • Msum := by
    rw [hamiltonian, ← hfib, smul_sum]
    refine sum_congr rfl fun T _ => ?_
    simp only [w]
    rw [Complex.ofReal_mul, mul_smul, Complex.ofReal_natCast]
  have hYsum : ∑ k, Y (s k) = (W : ℂ) • (Cᴴ * Msum * C) := by
    simp only [Y, Msum]
    rw [← smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hBA : Bᴴ * B = A := by
    have h := conj_conj_cancel hCB A
    rwa [hCA, Matrix.mul_one] at h
  have hconj : ∀ t : ℝ, Bᴴ * ((t : ℂ) • (1 : Operator n)) * B = (t : ℂ) • A := by
    intro t
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hBA]
  have hconjY : Bᴴ * (∑ k, Y (s k)) * B = (W : ℂ) • Msum := by
    rw [hYsum, Matrix.mul_smul, Matrix.smul_mul, conj_conj_cancel hCB]
  have h1 := conj_le_conj hlow B
  rw [hconj, hconjY] at h1
  have h2 := conj_le_conj hupp B
  rw [hconj, hconjY] at h2
  have hNinv : 0 ≤ 1 / (N : ℝ) := by positivity
  have hwN : ((W / N : ℝ) : ℂ) • Msum = ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum) := by
    rw [real_smul_smul]
    congr 2
    ring
  refine ⟨w, ⟨fun T => mul_nonneg (div_nonneg hWpos.le hNpos.le) (Nat.cast_nonneg _),
    fun T hT => ?_, ?_, ?_⟩, ?_⟩
  · simp only [w, c]
    have : (univ.filter fun k => s k = T) = ∅ := by
      rw [filter_eq_empty_iff]
      intro k _ hk
      exact hT (hk ▸ hs k)
    rw [this, card_empty, Nat.cast_zero, mul_zero]
  · rw [hham, hwN]
    calc ((1 - ε : ℝ) : ℂ) • A = ((1 / N : ℝ) : ℂ) • ((((1 - ε) * N : ℝ) : ℂ) • A) := by
          rw [real_smul_smul]
          congr 2
          field_simp
      _ ≤ ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum) := smul_le_smul_of_nonneg_real h1 hNinv
  · rw [hham, hwN]
    calc ((1 / N : ℝ) : ℂ) • ((W : ℂ) • Msum)
        ≤ ((1 / N : ℝ) : ℂ) • ((((1 + ε) * N : ℝ) : ℂ) • A) :=
          smul_le_smul_of_nonneg_real h2 hNinv
      _ = ((1 + ε : ℝ) : ℂ) • A := by
          rw [real_smul_smul]
          congr 2
          field_simp
  · have hsub : H.filter (fun T => w T ≠ 0) ⊆ univ.image s := by
      intro T hT
      rw [mem_filter] at hT
      rw [mem_image]
      by_contra hc
      push Not at hc
      apply hT.2
      simp only [w, c]
      have : (univ.filter fun k => s k = T) = ∅ := by
        rw [filter_eq_empty_iff]
        intro k _ hk
        exact hc k (mem_univ k) hk
      rw [this, card_empty, Nat.cast_zero, mul_zero]
    have hcard : supportCard H w ≤ N :=
      (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ, Fintype.card_fin]))
    rw [← hNR]
    exact_mod_cast hcard

end B0156
