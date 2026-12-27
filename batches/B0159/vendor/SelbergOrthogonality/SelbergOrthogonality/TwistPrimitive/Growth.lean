module

public import SelbergOrthogonality.TwistPrimitive.Completed

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

def ExpBound (f : ℂ → ℂ) (S : Set ℂ) (D : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ S, ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ D)

lemma one_le_base (s : ℂ) : (1 : ℝ) ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]

namespace ExpBound

variable {f g : ℂ → ℂ} {S : Set ℂ} {D E : ℕ}

lemma mono (hDE : D ≤ E) (h : ExpBound f S D) : ExpBound f S E := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C, hC, fun s hs => (hf s hs).trans ?_⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_base s) hDE) hC)

lemma mul (hf : ExpBound f S D) (hg : ExpBound g S D) : ExpBound (fun s => f s * g s) S D := by
  obtain ⟨C₁, h₁, hf⟩ := hf
  obtain ⟨C₂, h₂, hg⟩ := hg
  refine ⟨C₁ + C₂, by linarith, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hf s hs) (hg s hs) (norm_nonneg _) (Real.exp_pos _).le

lemma prod {ι : Type*} (t : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i ∈ t, ExpBound (F i) S D) :
    ExpBound (fun s => ∏ i ∈ t, F i s) S D := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, le_refl _, fun s _ => by simp⟩
  | insert i t hi ih =>
    have := (h i (Finset.mem_insert_self i t)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.prod_insert hi] using this

lemma pow_self (m : ℕ) : ExpBound (fun s => s ^ m) univ 1 := by
  refine ⟨m, Nat.cast_nonneg m, fun s _ => ?_⟩
  rw [norm_pow, pow_one]
  calc ‖s‖ ^ m ≤ Real.exp ‖s‖ ^ m := by
        gcongr; linarith [Real.add_one_le_exp ‖s‖]
    _ = Real.exp (m * ‖s‖) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (m * (1 + ‖s‖)) := by gcongr; linarith

lemma cpow_const {Q : ℝ} (hQ : 0 < Q) : ExpBound (fun s => (Q : ℂ) ^ s) univ 1 := by
  refine ⟨|Real.log Q|, abs_nonneg _, fun s _ => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hQ, Real.rpow_def_of_pos hQ, pow_one, Real.exp_le_exp]
  calc Real.log Q * s.re ≤ |Real.log Q * s.re| := le_abs_self _
    _ = |Real.log Q| * |s.re| := abs_mul _ _
    _ ≤ |Real.log Q| * (1 + ‖s‖) := by
        gcongr; linarith [Complex.abs_re_le_norm s]

end ExpBound

lemma real_gamma_le {x : ℝ} (hx : 0 < x) : Real.Gamma x ≤ 2 / x + Real.exp ((x + 1) ^ 2) := by
  by_cases h2 : x < 2
  · have hrec : Real.Gamma x = Real.Gamma (x + 1) / x := by
      rw [Real.Gamma_add_one hx.ne']; field_simp
    have hg : Real.Gamma (x + 1) ≤ 2 := by
      by_cases h1 : x + 1 ≤ 2
      · linarith [Real.Gamma.le_one_of_mem_Icc (by linarith : (1 : ℝ) ≤ x + 1) h1]
      · push Not at h1
        have h3 : Real.Gamma (x + 1) ≤ Real.Gamma 3 :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (by simp; linarith) (by simp; norm_num)
            (by linarith)
        have h4 : Real.Gamma 3 = 2 := by
          rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
          norm_num [Nat.factorial]
        linarith
    rw [hrec]
    have : Real.Gamma (x + 1) / x ≤ 2 / x := by gcongr
    linarith [Real.exp_pos ((x + 1) ^ 2)]
  · push Not at h2
    set n : ℕ := ⌈x⌉₊ with hn
    have hxn : x ≤ n := Nat.le_ceil x
    have hn2 : (2 : ℝ) ≤ n := le_trans h2 hxn
    have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
    have hnx : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    have hmono : Real.Gamma x ≤ Real.Gamma n :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (show x ∈ Ici 2 from h2)
        (show (n : ℝ) ∈ Ici 2 from hn2) hxn
    have hfac : Real.Gamma n = ((n - 1).factorial : ℝ) := by
      have := Real.Gamma_nat_eq_factorial (n - 1)
      rw [Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel] at this
      exact this
    have hfac2 : ((n - 1).factorial : ℝ) ≤ (n : ℝ) ^ n := by
      have h1 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
      have h2 : n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      exact_mod_cast h1.trans h2
    have hpow : (n : ℝ) ^ n ≤ Real.exp ((x + 1) ^ 2) := by
      have hnpos : (0 : ℝ) < n := by linarith
      rw [← Real.exp_log (pow_pos hnpos n), Real.log_pow]
      gcongr
      have hlog : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
      calc (n : ℝ) * Real.log n ≤ n * n := by gcongr
        _ ≤ (x + 1) ^ 2 := by nlinarith
    have : 0 ≤ 2 / x := by positivity
    linarith

lemma gamma_expBound (w : ℝ) (μ : ℂ) (hw : 0 < w) (hμ : 0 ≤ μ.re) :
    ExpBound (fun s => Complex.Gamma (w * s + μ)) {s | 1 / 2 ≤ s.re} 2 := by
  set K : ℝ := w + ‖μ‖ + 1
  refine ⟨Real.log (4 / w + 1) + K ^ 2, ?_, fun s hs => ?_⟩
  · have : 0 ≤ Real.log (4 / w + 1) := Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ 4 / w)])
    positivity
  simp only [mem_ofPred_eq] at hs
  set x : ℝ := (w * s + μ).re with hxdef
  have hxe : x = w * s.re + μ.re := by simp [hxdef]
  have hx : w / 2 ≤ x := by rw [hxe]; nlinarith
  have hxpos : 0 < x := by linarith [half_pos hw]
  have h1 : ‖Complex.Gamma (w * s + μ)‖ ≤ Real.Gamma x := Complex.Gamma.norm_le_Gamma_re hxpos
  have h2 := real_gamma_le hxpos
  have h3 : 2 / x ≤ 4 / w := by
    rw [div_le_div_iff₀ hxpos hw]; linarith
  have hxK : x + 1 ≤ K * (1 + ‖s‖) := by
    rw [hxe]
    have hre : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have hμr : μ.re ≤ ‖μ‖ := Complex.re_le_norm μ
    have : w * s.re ≤ w * ‖s‖ := by gcongr
    nlinarith [norm_nonneg s, norm_nonneg μ]
  have h4 : (x + 1) ^ 2 ≤ K ^ 2 * (1 + ‖s‖) ^ 2 := by
    rw [← mul_pow]; gcongr
  have hlog : 0 ≤ Real.log (4 / w + 1) := Real.log_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ 4 / w)])
  calc ‖Complex.Gamma (w * s + μ)‖ ≤ 4 / w + Real.exp ((x + 1) ^ 2) := by linarith
    _ ≤ (4 / w + 1) * Real.exp ((x + 1) ^ 2) := by
        have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ (x + 1) ^ 2)
        have : 0 ≤ 4 / w := by positivity
        nlinarith
    _ = Real.exp (Real.log (4 / w + 1) + (x + 1) ^ 2) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ Real.exp ((Real.log (4 / w + 1) + K ^ 2) * (1 + ‖s‖) ^ 2) := by
        gcongr
        have : 1 ≤ (1 + ‖s‖) ^ 2 := one_le_pow₀ (one_le_base s)
        nlinarith

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

lemma xiR_expBound (hC : Continuation a A m g) :
    ∃ D : ℕ, ExpBound (xiR A m g) {s | 1 / 2 ≤ s.re} D := by
  obtain ⟨C, hC0, d, hg⟩ := hC.order
  refine ⟨max d 2, ?_⟩
  have hS : ∀ {f : ℂ → ℂ} {D : ℕ}, ExpBound f univ D → ExpBound f {s | 1 / 2 ≤ s.re} D :=
    fun ⟨C, hC, h⟩ => ⟨C, hC, fun s _ => h s (mem_univ s)⟩
  have hgB : ExpBound g {s | 1 / 2 ≤ s.re} d := ⟨C, hC0.le, fun s _ => hg s⟩
  have hfac : ExpBound A.factor {s | 1 / 2 ≤ s.re} 2 := by
    have := (hS (ExpBound.cpow_const A.hQ)).mono (by norm_num : 1 ≤ 2) |>.mul
      (ExpBound.prod Finset.univ _ fun j _ => gamma_expBound (A.weight j) (A.shift j) (A.hw j)
        (A.hs j))
    exact this
  have := (((hS (ExpBound.pow_self m)).mono (by omega : 1 ≤ max d 2)).mul
    (hfac.mono (by omega))).mul (hgB.mono (by omega))
  exact this

lemma xi_bound (hC : Continuation a A m g) :
    ∃ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, ‖xi A m g s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ D) := by
  obtain ⟨D, C, hC0, hB⟩ := xiR_expBound hC
  refine ⟨D, C * 2 ^ D + 1, by positivity, fun s => ?_⟩
  have hmono : Real.exp (C * 2 ^ D * (1 + ‖s‖) ^ D) ≤
      Real.exp ((C * 2 ^ D + 1) * (1 + ‖s‖) ^ D) := by
    gcongr
    have : 0 ≤ (1 + ‖s‖) ^ D := by positivity
    nlinarith
  refine le_trans ?_ hmono
  by_cases hs : 1 / 2 ≤ s.re
  · rw [xi_eq_of_re_pos (by linarith)]
    refine (hB s hs).trans ?_
    gcongr
    have : 1 ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have : 0 ≤ (1 + ‖s‖) ^ D := by positivity
    nlinarith
  · push Not at hs
    rw [xi_eq_of_re_lt_one hC (by linarith), norm_mul, A.hr, one_mul, Complex.norm_conj]
    refine (hB _ (by simp; linarith)).trans ?_
    rw [Real.exp_le_exp, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    calc (1 + ‖1 - conj s‖) ^ D ≤ (2 * (1 + ‖s‖)) ^ D := by
          gcongr
          have := norm_sub_le (1 : ℂ) (conj s)
          rw [norm_one, Complex.norm_conj] at this
          linarith [norm_nonneg s]
      _ = 2 ^ D * (1 + ‖s‖) ^ D := mul_pow _ _ _

end Selberg.Explicit
