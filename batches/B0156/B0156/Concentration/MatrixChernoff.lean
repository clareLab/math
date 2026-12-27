module

public import B0156.Concentration.GoldenThompson

@[expose] public section

namespace B0156

open Matrix Finset NormedSpace
open scoped MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}

noncomputable def iteratedAverage (G : Finset κ) (p : κ → ℝ) (Y : κ → Matrix ι ι ℂ)
    (Φ : Matrix ι ι ℂ → ℝ) : ℕ → Matrix ι ι ℂ → ℝ
  | 0 => Φ
  | N + 1 => fun S => ∑ T ∈ G, p T * iteratedAverage G p Y Φ N (S + Y T)

variable (G : Finset κ) (p : κ → ℝ) (Y : κ → Matrix ι ι ℂ)

omit [Fintype ι] [DecidableEq ι] in
lemma iteratedAverage_add (Φ₁ Φ₂ : Matrix ι ι ℂ → ℝ) (N : ℕ) (S : Matrix ι ι ℂ) :
    iteratedAverage G p Y (fun S => Φ₁ S + Φ₂ S) N S =
      iteratedAverage G p Y Φ₁ N S + iteratedAverage G p Y Φ₂ N S := by
  induction N generalizing S with
  | zero => rfl
  | succ N ih =>
    simp only [iteratedAverage, ih, mul_add, sum_add_distrib]

omit [Fintype ι] [DecidableEq ι] in
lemma iteratedAverage_le (hp : ∀ T ∈ G, 0 ≤ p T) (hY : ∀ T ∈ G, (Y T).IsHermitian)
    (Φ : Matrix ι ι ℂ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ S : Matrix ι ι ℂ, S.IsHermitian → ∑ T ∈ G, p T * Φ (S + Y T) ≤ ρ * Φ S)
    (N : ℕ) {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    iteratedAverage G p Y Φ N S ≤ ρ ^ N * Φ S := by
  induction N generalizing S with
  | zero => simp [iteratedAverage]
  | succ N ih =>
    simp only [iteratedAverage]
    calc ∑ T ∈ G, p T * iteratedAverage G p Y Φ N (S + Y T)
        ≤ ∑ T ∈ G, p T * (ρ ^ N * Φ (S + Y T)) :=
          sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (ih (hS.add (hY T hT))) (hp T hT)
      _ = ρ ^ N * ∑ T ∈ G, p T * Φ (S + Y T) := by
          rw [mul_sum]
          exact sum_congr rfl fun T _ => by ring
      _ ≤ ρ ^ N * (ρ * Φ S) := mul_le_mul_of_nonneg_left (hstep S hS) (pow_nonneg hρ N)
      _ = ρ ^ (N + 1) * Φ S := by ring

omit [Fintype ι] [DecidableEq ι] in
lemma exists_sample_of_iteratedAverage_lt (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1)
    (Φ : Matrix ι ι ℂ → ℝ) (N : ℕ) (S : Matrix ι ι ℂ) (h : iteratedAverage G p Y Φ N S < 1) :
    ∃ s : Fin N → κ, (∀ k, s k ∈ G) ∧ Φ (S + ∑ k, Y (s k)) < 1 := by
  induction N generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun k => k.elim0, by simpa [iteratedAverage] using h⟩
  | succ N ih =>
    simp only [iteratedAverage] at h
    obtain ⟨T, hT, hlt⟩ : ∃ T ∈ G, iteratedAverage G p Y Φ N (S + Y T) < 1 := by
      by_contra hc
      push Not at hc
      have : ∑ T ∈ G, p T * 1 ≤ ∑ T ∈ G, p T * iteratedAverage G p Y Φ N (S + Y T) :=
        sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hc T hT) (hp T hT)
      simp only [mul_one, hp1] at this
      linarith
    obtain ⟨s, hs, hΦ⟩ := ih (S + Y T) hlt
    refine ⟨Fin.cons T s, fun k => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · simpa using hT
      · simpa using hs k
    · rw [Fin.sum_univ_succ]
      simpa [add_assoc] using hΦ

variable {G p Y}

lemma sum_smul_exp_le (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1) {K : ℝ} (hK : 0 < K)
    (hY : ∀ T ∈ G, (Y T).PosSemidef) (hYK : ∀ T ∈ G, Y T ≤ (K : ℂ) • 1)
    (hmean : ∑ T ∈ G, (p T : ℂ) • Y T = 1) (θ : ℝ) :
    ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T) ≤
      (Real.exp ((Real.exp (θ * K) - 1) / K) : ℂ) • (1 : Matrix ι ι ℂ) := by
  set c := (Real.exp (θ * K) - 1) / K
  calc ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T)
      ≤ ∑ T ∈ G, (p T : ℂ) • (1 + (c : ℂ) • Y T) :=
        sum_le_sum fun T hT =>
          smul_le_smul_of_nonneg_real (exp_smul_le_one_add (hY T hT) hK (hYK T hT) θ) (hp T hT)
    _ = ∑ T ∈ G, ((p T : ℂ) • 1 + (c : ℂ) • ((p T : ℂ) • Y T)) :=
        sum_congr rfl fun T _ => by rw [smul_add, smul_comm]
    _ = (∑ T ∈ G, (p T : ℂ)) • 1 + (c : ℂ) • ∑ T ∈ G, (p T : ℂ) • Y T := by
        rw [sum_add_distrib, sum_smul, smul_sum]
    _ = ((1 + c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        rw [hmean, ← Complex.ofReal_sum, hp1, Complex.ofReal_add, add_smul]
    _ ≤ (Real.exp c : ℂ) • (1 : Matrix ι ι ℂ) :=
        smul_one_le_smul_one (by linarith [Real.add_one_le_exp c])

lemma sum_re_trace_exp_le (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1) {K : ℝ}
    (hK : 0 < K) (hY : ∀ T ∈ G, (Y T).PosSemidef) (hYK : ∀ T ∈ G, Y T ≤ (K : ℂ) • 1)
    (hmean : ∑ T ∈ G, (p T : ℂ) • Y T = 1) (θ : ℝ) {S : Matrix ι ι ℂ} (hS : S.IsHermitian) :
    ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re ≤
      Real.exp ((Real.exp (θ * K) - 1) / K) * (exp (θ • S)).trace.re := by
  calc ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re
      ≤ ∑ T ∈ G, p T * (exp (θ • S) * exp (θ • Y T)).trace.re := by
        refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (hp T hT)
        rw [smul_add]
        exact golden_thompson (isHermitian_real_smul hS θ) (isHermitian_real_smul (hY T hT).1 θ)
    _ = (exp (θ • S) * ∑ T ∈ G, (p T : ℂ) • exp (θ • Y T)).trace.re := by
        rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
        refine sum_congr rfl fun T _ => ?_
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    _ ≤ Real.exp ((Real.exp (θ * K) - 1) / K) * (exp (θ • S)).trace.re :=
        re_trace_mul_le ((posSemidef_exp_smul hS) θ) (sum_smul_exp_le hp hp1 hK hY hYK hmean θ)

lemma exp_mul_sq_le {s : ℝ} (hs : |s| ≤ 1) : Real.exp s ≤ 1 + s + s ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hs
  have := (abs_le.mp h).2
  linarith

theorem exists_sample_two_sided (hp : ∀ T ∈ G, 0 ≤ p T) (hp1 : ∑ T ∈ G, p T = 1) {K : ℝ}
    (hK : 0 < K) (hY : ∀ T ∈ G, (Y T).PosSemidef) (hYK : ∀ T ∈ G, Y T ≤ (K : ℂ) • 1)
    (hmean : ∑ T ∈ G, (p T : ℂ) • Y T = 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (N : ℕ)
    (hN : 2 * (Fintype.card ι : ℝ) * Real.exp (-(N * ε ^ 2 / (4 * K))) < 1) :
    ∃ s : Fin N → κ, (∀ k, s k ∈ G) ∧
      (((1 - ε) * N : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) ≤ ∑ k, Y (s k) ∧
      ∑ k, Y (s k) ≤ (((1 + ε) * N : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  set θ := ε / 2 / K
  have hθ : 0 < θ := by positivity
  set u := (1 + ε) * N
  set l := (1 - ε) * N
  set c₁ := (Real.exp (θ * K) - 1) / K
  set c₂ := (Real.exp ((-θ) * K) - 1) / K
  set Φ₁ : Matrix ι ι ℂ → ℝ := fun S => Real.exp (-(θ * u)) * (exp (θ • S)).trace.re
  set Φ₂ : Matrix ι ι ℂ → ℝ := fun S => Real.exp (θ * l) * (exp ((-θ) • S)).trace.re
  have hYh : ∀ T ∈ G, (Y T).IsHermitian := fun T hT => (hY T hT).1
  have hstep₁ : ∀ S : Matrix ι ι ℂ, S.IsHermitian →
      ∑ T ∈ G, p T * Φ₁ (S + Y T) ≤ Real.exp c₁ * Φ₁ S := by
    intro S hS
    have h := sum_re_trace_exp_le hp hp1 hK hY hYK hmean θ hS
    have e : ∑ T ∈ G, p T * Φ₁ (S + Y T) =
        Real.exp (-(θ * u)) * ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re := by
      rw [mul_sum]
      exact sum_congr rfl fun T _ => by simp only [Φ₁]; ring
    rw [e]
    calc Real.exp (-(θ * u)) * ∑ T ∈ G, p T * (exp (θ • (S + Y T))).trace.re
        ≤ Real.exp (-(θ * u)) * (Real.exp c₁ * (exp (θ • S)).trace.re) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp c₁ * Φ₁ S := by simp only [Φ₁]; ring
  have hstep₂ : ∀ S : Matrix ι ι ℂ, S.IsHermitian →
      ∑ T ∈ G, p T * Φ₂ (S + Y T) ≤ Real.exp c₂ * Φ₂ S := by
    intro S hS
    have h := sum_re_trace_exp_le hp hp1 hK hY hYK hmean (-θ) hS
    have e : ∑ T ∈ G, p T * Φ₂ (S + Y T) =
        Real.exp (θ * l) * ∑ T ∈ G, p T * (exp ((-θ) • (S + Y T))).trace.re := by
      rw [mul_sum]
      exact sum_congr rfl fun T _ => by simp only [Φ₂]; ring
    rw [e]
    calc Real.exp (θ * l) * ∑ T ∈ G, p T * (exp ((-θ) • (S + Y T))).trace.re
        ≤ Real.exp (θ * l) * (Real.exp c₂ * (exp ((-θ) • S)).trace.re) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = Real.exp c₂ * Φ₂ S := by simp only [Φ₂]; ring
  have h0 : ((0 : Matrix ι ι ℂ)).IsHermitian := isHermitian_zero
  have htr0 : ∀ r : ℝ, (exp (r • (0 : Matrix ι ι ℂ))).trace.re = Fintype.card ι := by
    intro r
    simp [exp_zero, trace_one]
  have hbound : iteratedAverage G p Y (fun S => Φ₁ S + Φ₂ S) N 0 < 1 := by
    rw [iteratedAverage_add]
    have h1 := iteratedAverage_le G p Y hp hYh Φ₁ (Real.exp_pos c₁).le hstep₁ N h0
    have h2 := iteratedAverage_le G p Y hp hYh Φ₂ (Real.exp_pos c₂).le hstep₂ N h0
    have hΦ₁0 : Φ₁ 0 = Real.exp (-(θ * u)) * Fintype.card ι := by simp only [Φ₁]; rw [htr0]
    have hΦ₂0 : Φ₂ 0 = Real.exp (θ * l) * Fintype.card ι := by simp only [Φ₂]; rw [htr0]
    rw [hΦ₁0] at h1
    rw [hΦ₂0] at h2
    rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add] at h1 h2
    have hs : |ε / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hs' : |-(ε / 2)| ≤ 1 := by rwa [abs_neg]
    have e1 := exp_mul_sq_le hs
    have e2 := exp_mul_sq_le hs'
    have hNK : 0 ≤ (N : ℝ) / K := by positivity
    have hE1 : (N : ℝ) * c₁ + -(θ * u) ≤ -(N * ε ^ 2 / (4 * K)) := by
      have : (N : ℝ) * c₁ + -(θ * u) =
          (N / K) * (Real.exp (ε / 2) - 1 - ε / 2 * (1 + ε)) := by
        simp only [c₁, u, θ]
        rw [div_mul_cancel₀ (ε / 2) hK.ne']
        ring
      rw [this]
      have h3 : Real.exp (ε / 2) - 1 - ε / 2 * (1 + ε) ≤ -(ε ^ 2 / 4) := by linarith
      calc (N / K) * (Real.exp (ε / 2) - 1 - ε / 2 * (1 + ε)) ≤ (N / K) * (-(ε ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left h3 hNK
        _ = -(N * ε ^ 2 / (4 * K)) := by ring
    have hE2 : (N : ℝ) * c₂ + θ * l ≤ -(N * ε ^ 2 / (4 * K)) := by
      have : (N : ℝ) * c₂ + θ * l =
          (N / K) * (Real.exp (-(ε / 2)) - 1 + ε / 2 * (1 - ε)) := by
        simp only [c₂, l, θ]
        rw [neg_mul, div_mul_cancel₀ (ε / 2) hK.ne']
        ring
      rw [this]
      have h3 : Real.exp (-(ε / 2)) - 1 + ε / 2 * (1 - ε) ≤ -(ε ^ 2 / 4) := by linarith
      calc (N / K) * (Real.exp (-(ε / 2)) - 1 + ε / 2 * (1 - ε)) ≤ (N / K) * (-(ε ^ 2 / 4)) :=
            mul_le_mul_of_nonneg_left h3 hNK
        _ = -(N * ε ^ 2 / (4 * K)) := by ring
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hx1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE1) hd
    have hx2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hE2) hd
    linarith
  obtain ⟨s, hs, hΦ⟩ := exists_sample_of_iteratedAverage_lt G p Y hp hp1 _ N 0 hbound
  rw [zero_add] at hΦ
  set S := ∑ k, Y (s k)
  have hSh : S.IsHermitian := by
    simp only [S]
    exact (posSemidef_sum _ fun k _ => hY (s k) (hs k)).1
  have hΦ₁ : 0 ≤ Φ₁ S :=
    mul_nonneg (Real.exp_pos _).le (Complex.le_def.mp ((posSemidef_exp_smul hSh) θ).trace_nonneg).1
  have hΦ₂ : 0 ≤ Φ₂ S :=
    mul_nonneg (Real.exp_pos _).le
      (Complex.le_def.mp ((posSemidef_exp_smul hSh) (-θ)).trace_nonneg).1
  refine ⟨s, hs, ?_, ?_⟩
  · refine (smul_one_le_of_re_trace_exp_le hSh) hθ ?_
    have h : Real.exp (θ * l) * (exp ((-θ) • S)).trace.re < 1 := by
      simp only [Φ₁, Φ₂] at hΦ hΦ₁ hΦ₂
      linarith
    have hm : Real.exp (θ * l) * Real.exp (-(θ * l)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (θ * l)]
  · refine (le_smul_one_of_re_trace_exp_le hSh) hθ ?_
    have h : Real.exp (-(θ * u)) * (exp (θ • S)).trace.re < 1 := by
      simp only [Φ₁, Φ₂] at hΦ hΦ₁ hΦ₂
      linarith
    have hm : Real.exp (-(θ * u)) * Real.exp (θ * u) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-(θ * u))]

end B0156
