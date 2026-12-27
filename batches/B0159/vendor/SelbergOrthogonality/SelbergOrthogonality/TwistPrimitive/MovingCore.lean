module

public import SelbergOrthogonality.TwistPrimitive.MovingBasic

@[expose] public section

noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Topology

namespace Selberg.Explicit

lemma famR1_le {T : ℕ} (hT : 0 < T) (t : ℝ) : |famR1 T t| ≤ Lam 0 := by
  have := famR1_decay hT 0 t
  simpa using this

lemma famR2_le {T : ℕ} (hT : 0 < T) (t : ℝ) : |famR2 T t| ≤ Lam 0 := by
  have := famR2_decay hT 0 t
  simpa using this

lemma famR1_lip {T : ℕ} (hT : 0 < T) (a b : ℝ) : |famR1 T a - famR1 T b| ≤ Lam 0 * |a - b| := by
  obtain ⟨ξ, -, -, he⟩ := phase_mvt (famR1_hasDerivAt T) b a
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right (famR2_le hT ξ) (abs_nonneg _)

lemma famR1_zero {T : ℕ} (hT : 0 < T) : famR1 T 0 = 1 :=
  (famR_hasDerivAt hT 0).unique famR_hasDerivAt_zero

lemma famR1_far {T : ℕ} (hT : 0 < T) (N : ℕ) {A x : ℝ} (hA : 0 < A) (hx : A ≤ x ^ 2) :
    |famR1 T x| ≤ (Lam (2 * N) + (2 * N : ℕ) * Lam (2 * N - 1)) / A ^ N := by
  have h := famR1_decay hT (2 * N) x
  rw [le_div_iff₀ (pow_pos hA N)]
  have e : |x| ^ (2 * N) = (x ^ 2) ^ N := by rw [pow_mul, sq_abs]
  rw [e] at h
  calc |famR1 T x| * A ^ N ≤ |famR1 T x| * (x ^ 2) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hx N) (abs_nonneg _)
    _ = (x ^ 2) ^ N * |famR1 T x| := mul_comm _ _
    _ ≤ _ := h

lemma famR1_ge {T : ℕ} (hT : 0 < T) (x : ℝ) : 1 - Lam 0 * |x| ≤ famR1 T x := by
  have := famR1_lip hT x 0
  rw [famR1_zero hT, sub_zero] at this
  linarith [neg_abs_le (famR1 T x - 1), abs_le.1 this]

namespace Moving

variable {ι : Type*} (H : Moving ι)

def MT (T : ℕ) : ℕ := ⌈Real.log T ^ 2⌉₊

def hh (T : ℕ) : ℝ := (T : ℝ) ^ (-(2 * H.K + 3))

def Np : ℕ := ⌈3 / H.ρ⌉₊ + ⌈H.K⌉₊ + 3

def Dd : ℝ := Lam (2 * H.Np) + (2 * H.Np : ℕ) * Lam (2 * H.Np - 1)

def RR (T : ℕ) : ℝ := (T : ℝ) ^ (H.ρ / 2)

def cI (T : ℕ) : ℝ := (H.IT T).card

def Pm (T : ℕ) : ℝ := (H.m / 2 - H.κ) * Real.log T

def Pp (T : ℕ) : ℝ := (H.m / 2 + H.κ) * Real.log T

def Sg (T : ℕ) : ℝ :=
  Lam 0 * (2 * H.RR T * H.Pp T / Real.pi + 1) + H.cI T * H.Dd / H.RR T ^ (2 * H.Np)

def Xc (T : ℕ) : ℝ := H.cI T * H.C * H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np + 4 * H.C / T * H.Sg T

def tau (T : ℕ) : ℝ := (T : ℝ) ^ (-H.ρ) * MT T

def lam (T : ℕ) : ℝ := (T : ℝ) ^ H.K * MT T / H.c

def om (T : ℕ) : ℝ := H.cI T * H.Dd * 16 ^ H.Np / (T : ℝ) ^ (2 * H.Np) * H.lam T

def err (T : ℕ) : ℝ :=
  MT T * H.Xc T / H.Pm T + H.tau T * H.Sg T / H.Pm T +
    Lam 0 * H.cI T * H.lam T ^ 2 * (2 * H.hh T) + H.om T

structure Good (T : ℕ) : Prop where
  T_ge : (16 : ℝ) ≤ T
  sp : ∀ y ∈ cube ι, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
    (H.m / 2 - H.κ) * Real.log T ≤ H.Φ' y t ∧ H.Φ' y t ≤ (H.m / 2 + H.κ) * Real.log T
  rs : ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
    y + dirSum (fun k => H.v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
    (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) →
    ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      |H.Φ (y + dirSum (fun k => H.v T (Y k)) σ) t - H.Φ y t -
        ∑ k, σ k * H.φ ((t - Y k) * Real.log T)| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k|
  cr : ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
    y + dirSum (fun k => H.v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
    (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) →
    ∀ t, |t| ≤ (T : ℝ) ^ 2 →
      |H.Φ (y + dirSum (fun k => H.v T (Y k)) σ) t - H.Φ y t| ≤ (T : ℝ) ^ H.K * ∑ k, |σ k|
  tw : ∀ y ∈ cube ι, ∀ a : ℤ, H.γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
    ∀ x, |x - H.γ y a| ≤ 1 / T → ∀ J : Finset ℤ, (∀ n ∈ J, H.γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
      ∑ n ∈ J, |H.φ ((H.γ y n - x) * Real.log T) -
        ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ H.ε₀
  cardS : ((H.S T).card : ℝ) ≤ (T : ℝ) ^ H.K
  err_le : H.err T ≤ 1 / (4 * H.m * Real.log T)
  ga : Lam 0 * (4 * Real.pi / (H.m * Real.log T) + 2 / T) ≤ 1 / 4
  disp : (T : ℝ) ^ H.K * MT T * (2 * H.hh T) / H.c ≤ 1
  range : (H.NT T * Real.pi + 2 * H.C + |H.c₀|) / H.c ≤ (T : ℝ) ^ 2
  gap : 4 * Real.pi / (H.m * Real.log T) ≤ (T : ℝ) - 1
  Rle : H.RR T ≤ (T : ℝ) / 2
  M_pos : 1 ≤ MT T

variable {H}

lemma Good.T_pos {T : ℕ} (hg : H.Good T) : 0 < T := by
  have := hg.T_ge
  exact_mod_cast (show (0 : ℝ) < T by linarith)

lemma Good.log_ge {T : ℕ} (hg : H.Good T) : 1 ≤ Real.log T := by
  have h16 := hg.T_ge
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma Good.Pm_ge {T : ℕ} (hg : H.Good T) : H.m / 4 * Real.log T ≤ H.Pm T := by
  unfold Pm
  have := H.κ_le
  have := hg.log_ge
  nlinarith

lemma Good.Pm_pos {T : ℕ} (hg : H.Good T) : 0 < H.Pm T :=
  lt_of_lt_of_le (mul_pos (by linarith [H.m_pos]) (by linarith [hg.log_ge])) hg.Pm_ge

lemma Good.disp_le {T : ℕ} (hg : H.Good T) {y₁ y₂ : ι → ℝ} (hy₁ : y₁ ∈ cube ι)
    (hy₂ : y₂ ∈ cube ι) {M : ℕ} {Y σ : Fin M → ℝ}
    (he : y₂ = y₁ + dirSum (fun k => H.v T (Y k)) σ) (hY : ∀ k, Y k ∈ Icc (T : ℝ) (2 * T))
    (hσ : ∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) {n : ℤ} (hn : n ∈ H.IT T) :
    |H.γ y₂ n - H.γ y₁ n| ≤ (T : ℝ) ^ H.K * (∑ k, |σ k|) / H.c := by
  rw [le_div_iff₀ H.c_pos, mul_comm]
  have h1 := H.Φ_diff_ge hy₂ (H.γ y₁ n) (H.γ y₂ n)
  have hph : H.Φ y₂ (H.γ y₂ n) = H.Φ y₁ (H.γ y₁ n) := by
    rw [H.phase y₂ hy₂, H.phase y₁ hy₁]
  rw [hph] at h1
  have hr : |H.γ y₁ n| ≤ (T : ℝ) ^ 2 := (H.gamma_le_of_mem hy₁ hn).trans hg.range
  have h2 := hg.cr M Y σ y₁ hy₁ (he ▸ hy₂) hY hσ (H.γ y₁ n) hr
  rw [← he, abs_sub_comm] at h2
  linarith

lemma Good.resp {T : ℕ} (hg : H.Good T) {y₁ y₂ : ι → ℝ} (hy₁ : y₁ ∈ cube ι)
    (hy₂ : y₂ ∈ cube ι) {M : ℕ} {Y σ : Fin M → ℝ}
    (he : y₂ = y₁ + dirSum (fun k => H.v T (Y k)) σ) (hY : ∀ k, Y k ∈ Icc (T : ℝ) (2 * T))
    (hσ : ∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * H.K + 3))) {n : ℤ} (hc : H.γ y₁ n ∈ Icc ((T : ℝ) / 2) (3 * T)) (hd : |H.γ y₂ n - H.γ y₁ n| ≤ 1) :
    ∃ P e, H.Pm T ≤ P ∧ P ≤ H.Pp T ∧
      P * (H.γ y₂ n - H.γ y₁ n) = -(∑ k, σ k * H.φ ((H.γ y₁ n - Y k) * Real.log T)) - e ∧
      |e| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k| := by
  have hT := hg.T_ge
  obtain ⟨ξ, h1, h2, hmv⟩ := phase_mvt (H.hasDeriv y₂ hy₂) (H.γ y₁ n) (H.γ y₂ n)
  have hξ : ξ ∈ Icc ((T : ℝ) / 4) (4 * T) := by
    have := abs_le.1 hd
    constructor
    · refine le_trans ?_ h1
      rw [le_min_iff]
      constructor <;> linarith [hc.1]
    · refine h2.trans ?_
      rw [max_le_iff]
      constructor <;> linarith [hc.2]
  obtain ⟨hlo, hhi⟩ := hg.sp y₂ hy₂ ξ hξ
  have ht : H.γ y₁ n ∈ Icc ((T : ℝ) / 4) (4 * T) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hr := hg.rs M Y σ y₁ hy₁ (he ▸ hy₂) hY hσ (H.γ y₁ n) ht
  rw [← he] at hr
  refine ⟨H.Φ' y₂ ξ, H.Φ y₂ (H.γ y₁ n) - H.Φ y₁ (H.γ y₁ n) -
    ∑ k, σ k * H.φ ((H.γ y₁ n - Y k) * Real.log T), hlo, hhi, ?_, hr⟩
  have hph : H.Φ y₂ (H.γ y₂ n) = H.Φ y₁ (H.γ y₁ n) := by
    rw [H.phase y₂ hy₂, H.phase y₁ hy₁]
  rw [← hmv, hph]
  ring

lemma Good.Pp_le {T : ℕ} (hg : H.Good T) : H.Pp T ≤ 3 * H.m / 4 * Real.log T := by
  unfold Pp
  have := H.κ_le
  have := hg.log_ge
  nlinarith

lemma RR_pos (T : ℕ) (hT : 0 < T) : 0 < H.RR T := Real.rpow_pos_of_pos (by exact_mod_cast hT) _

lemma Dd_nonneg : 0 ≤ H.Dd := by
  unfold Dd
  have := Lam_nonneg (2 * H.Np)
  have := Lam_nonneg (2 * H.Np - 1)
  positivity

lemma Good.sum_f1 {T : ℕ} (hg : H.Good T) {y : ι → ℝ} (hy : y ∈ cube ι) {Y : ℝ}
    (hY : Y ∈ Icc (T : ℝ) (2 * T)) (J : Finset ℤ) (hJ : J ⊆ H.IT T) :
    ∑ n ∈ J, |famR1 T (H.γ y n - Y)| ≤ H.Sg T := by
  have hT := hg.T_pos
  have hR := H.RR_pos T hT
  set R := H.RR T
  rw [← sum_filter_add_sum_filter_not J (fun n => H.γ y n ∈ Icc (Y - R) (Y + R))]
  have hnear : ∑ n ∈ J.filter (fun n => H.γ y n ∈ Icc (Y - R) (Y + R)), |famR1 T (H.γ y n - Y)| ≤
      Lam 0 * (2 * R * H.Pp T / Real.pi + 1) := by
    calc _ ≤ ∑ n ∈ J.filter (fun n => H.γ y n ∈ Icc (Y - R) (Y + R)), Lam 0 :=
          sum_le_sum fun n _ => famR1_le hT _
      _ = (J.filter (fun n => H.γ y n ∈ Icc (Y - R) (Y + R))).card * Lam 0 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * R * H.Pp T / Real.pi + 1) * Lam 0 := by
          apply mul_le_mul_of_nonneg_right _ (Lam_nonneg 0)
          have hRle := hg.Rle
          exact H.count_near hy (fun t ht => (hg.sp y hy t ht).2) J hR.le
            (by linarith [hY.1]) (by linarith [hY.2])
      _ = _ := mul_comm _ _
  have hfar : ∑ n ∈ J.filter (fun n => ¬ H.γ y n ∈ Icc (Y - R) (Y + R)),
      |famR1 T (H.γ y n - Y)| ≤ H.cI T * H.Dd / R ^ (2 * H.Np) := by
    have hb : ∀ n ∈ J.filter (fun n => ¬ H.γ y n ∈ Icc (Y - R) (Y + R)),
        |famR1 T (H.γ y n - Y)| ≤ H.Dd / R ^ (2 * H.Np) := by
      intro n hn
      rw [Finset.mem_filter, Set.mem_Icc, not_and_or, not_le, not_le] at hn
      have hx : R ^ 2 ≤ (H.γ y n - Y) ^ 2 := by
        rcases hn.2 with h | h <;> nlinarith
      have := famR1_far hT H.Np (pow_pos hR 2) hx
      rw [← pow_mul] at this
      exact this
    calc _ ≤ ∑ n ∈ J.filter (fun n => ¬ H.γ y n ∈ Icc (Y - R) (Y + R)), H.Dd / R ^ (2 * H.Np) :=
          sum_le_sum hb
      _ = (J.filter (fun n => ¬ H.γ y n ∈ Icc (Y - R) (Y + R))).card * (H.Dd / R ^ (2 * H.Np)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ H.cI T * (H.Dd / R ^ (2 * H.Np)) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg H.Dd_nonneg (by positivity))
          unfold cI
          exact_mod_cast (card_filter_le _ _).trans (Finset.card_le_card hJ)
      _ = _ := by ring
  unfold Sg
  linarith

lemma Sg_nonneg {T : ℕ} (hT : 0 < T) : 0 ≤ H.Sg T := by
  unfold Sg Pp cI
  have := Lam_nonneg 0
  have := H.Dd_nonneg
  have := H.RR_pos T hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  have : 0 ≤ H.m / 2 + H.κ := by linarith [H.m_pos, H.κ_nonneg]
  positivity

lemma Good.cross {T : ℕ} (hg : H.Good T) {y : ι → ℝ} (hy : y ∈ cube ι) {Yj Yk : ℝ}
    (hY : Yj ∈ Icc (T : ℝ) (2 * T)) (hsep : (T : ℝ) ≤ (Yj - Yk) ^ 2) (J : Finset ℤ)
    (hJ : J ⊆ H.IT T) :
    ∑ n ∈ J, |famR1 T (H.γ y n - Yj)| * |H.φ ((H.γ y n - Yk) * Real.log T)| ≤ H.Xc T := by
  have hT := hg.T_pos
  have hT16 := hg.T_ge
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hC := H.C_pos
  have hL := hg.log_ge
  have hterm : ∀ n ∈ J, |famR1 T (H.γ y n - Yj)| * |H.φ ((H.γ y n - Yk) * Real.log T)| ≤
      H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np) + |famR1 T (H.γ y n - Yj)| * (4 * H.C / T) := by
    intro n _
    by_cases hA : (T : ℝ) / 4 ≤ (H.γ y n - Yj) ^ 2
    · have h1 := famR1_far hT H.Np (by positivity) hA
      have e : H.Dd / ((T : ℝ) / 4) ^ H.Np = H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np := by
        rw [div_pow]; field_simp
      have h1' : |famR1 T (H.γ y n - Yj)| ≤ H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np := by
        rw [← e]; exact h1
      have h2 : |H.φ ((H.γ y n - Yk) * Real.log T)| ≤ H.C := by
        refine (H.φ_dec _).trans ?_
        exact div_le_self hC.le (by nlinarith [sq_nonneg ((H.γ y n - Yk) * Real.log T)])
      have h3 : 0 ≤ |famR1 T (H.γ y n - Yj)| * (4 * H.C / T) := by positivity
      calc _ ≤ (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np) * H.C :=
            mul_le_mul h1' h2 (abs_nonneg _) ((abs_nonneg _).trans h1')
        _ ≤ _ := by linarith
    · push Not at hA
      have hB : (T : ℝ) / 4 ≤ (H.γ y n - Yk) ^ 2 := by
        by_contra hB
        push Not at hB
        nlinarith [sq_nonneg (H.γ y n - Yj + (H.γ y n - Yk))]
      have h2 : |H.φ ((H.γ y n - Yk) * Real.log T)| ≤ 4 * H.C / T := by
        refine (H.φ_dec _).trans ?_
        rw [div_le_div_iff₀ (by positivity) hT0]
        have : (T : ℝ) / 4 ≤ ((H.γ y n - Yk) * Real.log T) ^ 2 := by
          rw [mul_pow]
          have hL2 : 1 ≤ Real.log T ^ 2 := by nlinarith
          nlinarith [sq_nonneg (H.γ y n - Yk)]
        nlinarith
      have h3 : 0 ≤ H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np) := by
        have := H.Dd_nonneg
        positivity
      have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (famR1 T (H.γ y n - Yj)))
      linarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  have hs := hg.sum_f1 hy hY J hJ
  have hcard : (J.card : ℝ) ≤ H.cI T := by unfold cI; exact_mod_cast Finset.card_le_card hJ
  have hD : 0 ≤ H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np) := by
    have := H.Dd_nonneg
    positivity
  unfold Xc
  have h1 : (J.card : ℝ) * (H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np)) ≤
      H.cI T * (H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np)) := mul_le_mul_of_nonneg_right hcard hD
  have h2 : (∑ n ∈ J, |famR1 T (H.γ y n - Yj)|) * (4 * H.C / T) ≤ H.Sg T * (4 * H.C / T) :=
    mul_le_mul_of_nonneg_right hs (by positivity)
  have e1 : H.cI T * (H.C * (H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np)) =
      H.cI T * H.C * H.Dd * 4 ^ H.Np / (T : ℝ) ^ H.Np := by ring
  have e2 : H.Sg T * (4 * H.C / T) = 4 * H.C / T * H.Sg T := by ring
  linarith

lemma Good.next {T : ℕ} (hg : H.Good T) {y : ι → ℝ} (hy : y ∈ cube ι) {a : ℤ}
    (ha : H.γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1)) :
    H.γ y (a + 1) ≤ H.γ y a + 4 * Real.pi / (H.m * Real.log T) := by
  by_contra hcon
  push Not at hcon
  have hT := hg.T_ge
  have hL := hg.log_ge
  have hm := H.m_pos
  set δ := 4 * Real.pi / (H.m * Real.log T) with hδ
  have hδ0 : 0 < δ := by positivity
  have hgap := hg.gap
  obtain ⟨ξ, h1, h2, he1⟩ := phase_mvt (H.hasDeriv y hy) (H.γ y a) (H.γ y a + δ)
  rw [min_eq_left (by linarith)] at h1
  rw [max_eq_right (by linarith)] at h2
  have hξ := (hg.sp y hy ξ ⟨by linarith [ha.1], by linarith [ha.2]⟩).1
  obtain ⟨ξ', -, -, he2⟩ := phase_mvt (H.hasDeriv y hy) (H.γ y a + δ) (H.γ y (a + 1))
  have hξ' := H.lower y hy ξ'
  have hPm := hg.Pm_ge
  have hpd : H.Pm T * δ ≥ Real.pi := by
    have : H.m / 4 * Real.log T * δ = Real.pi := by
      rw [hδ]; field_simp
    have h0 : H.m / 4 * Real.log T * δ ≤ H.Pm T * δ := mul_le_mul_of_nonneg_right hPm hδ0.le
    unfold Pm at h0 ⊢
    linarith
  have hph : H.Φ y (H.γ y (a + 1)) - H.Φ y (H.γ y a) = Real.pi := by
    rw [H.phase y hy, H.phase y hy]; push_cast; ring
  have hpos : 0 < H.Φ' y ξ' * (H.γ y (a + 1) - (H.γ y a + δ)) :=
    mul_pos (H.c_pos.trans_le hξ') (by linarith)
  have hge : H.Pm T * δ ≤ H.Φ' y ξ * (H.γ y a + δ - H.γ y a) := by
    rw [show H.γ y a + δ - H.γ y a = δ by ring]
    unfold Pm
    exact mul_le_mul_of_nonneg_right hξ hδ0.le
  linarith

lemma Good.out {T : ℕ} (hg : H.Good T) {y₁ y₂ : ι → ℝ} {Yj : ℝ}
    (hYj : Yj ∈ Icc (T : ℝ) (2 * T)) {w : ℤ → ℝ} (hw : ∀ n, |w n| ≤ 1) {s : ℝ}
    (hd : ∀ n ∈ H.IT T, |H.γ y₂ n - H.γ y₁ n| ≤ H.lam T * s)
    (hd1 : ∀ n ∈ H.IT T, |H.γ y₂ n - H.γ y₁ n| ≤ 1) :
    |∑ n ∈ H.IT T \ (H.IT T).filter (fun n => H.γ y₁ n ∈ Icc ((T : ℝ) / 2) (3 * T)),
        w n * (famR T (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n)) - famR T (H.γ y₁ n - Yj))| ≤
      H.om T * s := by
  have hT := hg.T_pos
  have hT16 := hg.T_ge
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set B := H.Dd * 16 ^ H.Np / (T : ℝ) ^ (2 * H.Np)
  have hB : 0 ≤ B := by have := H.Dd_nonneg; positivity
  have hterm : ∀ n ∈ H.IT T \ (H.IT T).filter (fun n => H.γ y₁ n ∈ Icc ((T : ℝ) / 2) (3 * T)),
      |w n * (famR T (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n)) - famR T (H.γ y₁ n - Yj))| ≤
        B * (H.lam T * s) := by
    intro n hn
    rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hn
    have hnC := hn.2 hn.1
    have hd' := hd1 n hn.1
    have hx : (T : ℝ) / 2 ≤ |H.γ y₁ n - Yj| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnC
      rcases hnC with h | h
      · rw [abs_of_neg (by linarith [hYj.1])]; linarith [hYj.1]
      · rw [abs_of_pos (by linarith [hYj.2])]; linarith [hYj.2]
    obtain ⟨ξ, h1, h2, hmv⟩ := phase_mvt (fun t => famR_hasDerivAt hT t) (H.γ y₁ n - Yj)
      (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n))
    have hξ : (T : ℝ) / 4 ≤ |ξ| := by
      have hΔ := abs_le.1 hd'
      rcases le_abs'.1 hx with h | h
      · have hm : max (H.γ y₁ n - Yj) (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n)) ≤
            -((T : ℝ) / 2) + 1 := max_le (by linarith) (by linarith)
        have : ξ ≤ -((T : ℝ) / 2) + 1 := h2.trans hm
        rw [abs_of_neg (by linarith)]
        linarith
      · have hm : (T : ℝ) / 2 - 1 ≤ min (H.γ y₁ n - Yj) (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n)) :=
          le_min (by linarith) (by linarith)
        have : (T : ℝ) / 2 - 1 ≤ ξ := hm.trans h1
        rw [abs_of_pos (by linarith)]
        linarith
    have hf1 : |famR1 T ξ| ≤ B := by
      have h : |famR1 T ξ| ≤ H.Dd / ((T : ℝ) ^ 2 / 16) ^ H.Np :=
        famR1_far hT H.Np (A := (T : ℝ) ^ 2 / 16) (x := ξ) (by positivity) (by
        have := sq_le_sq' (by linarith [abs_nonneg ξ]) hξ
        rw [sq_abs] at this
        linarith [this, show ((T : ℝ) / 4) ^ 2 = (T : ℝ) ^ 2 / 16 by ring])
      refine h.trans (le_of_eq ?_)
      simp only [B]
      rw [div_pow, ← pow_mul]
      field_simp
    have e : famR T (H.γ y₁ n - Yj + (H.γ y₂ n - H.γ y₁ n)) - famR T (H.γ y₁ n - Yj) =
        famR1 T ξ * (H.γ y₂ n - H.γ y₁ n) := by
      rw [hmv]; ring
    rw [e, abs_mul, abs_mul]
    calc |w n| * (|famR1 T ξ| * |H.γ y₂ n - H.γ y₁ n|) ≤ 1 * (B * (H.lam T * s)) :=
          mul_le_mul (hw n) (mul_le_mul hf1 (hd n hn.1) (abs_nonneg _) hB) (by positivity)
            zero_le_one
      _ = B * (H.lam T * s) := one_mul _
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hc : ((H.IT T \ (H.IT T).filter
      (fun n => H.γ y₁ n ∈ Icc ((T : ℝ) / 2) (3 * T))).card : ℝ) ≤ H.cI T := by
    unfold cI; exact_mod_cast Finset.card_le_card sdiff_subset
  have hls : 0 ≤ H.lam T * s := (abs_nonneg _).trans ((hd 0 (by
    unfold IT; simp)).trans le_rfl) |>.trans' le_rfl
  calc _ ≤ H.cI T * (B * (H.lam T * s)) := mul_le_mul_of_nonneg_right hc (mul_nonneg hB hls)
    _ = H.om T * s := by simp only [B, om]; ring

theorem Good.core {T : ℕ} (hg : H.Good T) {y₁ y₂ : ι → ℝ} (hy₁ : y₁ ∈ cube ι)
    (hy₂ : y₂ ∈ cube ι) {Y σ : Fin (MT T) → ℝ}
    (he : y₂ = y₁ + dirSum (fun k => H.v T (Y k)) σ) (hY : ∀ k, Y k ∈ Icc (T : ℝ) (2 * T))
    (hsep : ∀ k k', k ≠ k' → (T : ℝ) ≤ (Y k - Y k') ^ 2) (hσ : ∀ k, |σ k| ≤ 2 * H.hh T)
    (P : Finset ℤ) (nn : Fin (MT T) → ℤ) (hlab : ∀ k, (nn k ∈ P ↔ nn k + 1 ∉ P))
    (hcl : ∀ k, |H.γ y₁ (nn k) - Y k| ≤ 1 / T) (j : Fin (MT T)) (hj : ∀ k, |σ k| ≤ |σ j|) :
    |σ j| / (4 * H.m * Real.log T) ≤
      |∑ n ∈ H.IT T, (if n ∈ P then (1 : ℝ) else 0) *
        (famR T (H.γ y₂ n - Y j) - famR T (H.γ y₁ n - Y j))| := by
  have hT := hg.T_pos
  have hT16 := hg.T_ge
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hL := hg.log_ge
  have hm := H.m_pos
  have hc := H.c_pos
  set I := H.IT T
  set C := I.filter (fun n => H.γ y₁ n ∈ Icc ((T : ℝ) / 2) (3 * T)) with hCdef
  set w : ℤ → ℝ := fun n => if n ∈ P then 1 else 0 with hwdef
  have hw : ∀ n, w n = 0 ∨ w n = 1 := fun n => by
    simp only [hwdef]; split_ifs <;> simp
  have hw1 : ∀ n, |w n| ≤ 1 := fun n => by rcases hw n with h | h <;> simp [h]
  have hsumσ : ∑ k, |σ k| ≤ (MT T : ℝ) * |σ j| := by
    calc ∑ k, |σ k| ≤ ∑ _k : Fin (MT T), |σ j| := sum_le_sum fun k _ => hj k
      _ = (MT T : ℝ) * |σ j| := by simp
  have hsumσ2 : ∑ k, |σ k| ≤ (MT T : ℝ) * (2 * H.hh T) := by
    calc ∑ k, |σ k| ≤ ∑ _k : Fin (MT T), 2 * H.hh T := sum_le_sum fun k _ => hσ k
      _ = (MT T : ℝ) * (2 * H.hh T) := by simp
  have hKpos : 0 ≤ (T : ℝ) ^ H.K := by positivity
  have hdisp : ∀ n ∈ I, |H.γ y₂ n - H.γ y₁ n| ≤ H.lam T * |σ j| := by
    intro n hn
    refine (hg.disp_le hy₁ hy₂ he hY hσ hn).trans ?_
    unfold lam
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
    calc (T : ℝ) ^ H.K * ∑ k, |σ k| ≤ (T : ℝ) ^ H.K * ((MT T : ℝ) * |σ j|) :=
          mul_le_mul_of_nonneg_left hsumσ hKpos
      _ = _ := by ring
  have hd1 : ∀ n ∈ I, |H.γ y₂ n - H.γ y₁ n| ≤ 1 := by
    intro n hn
    refine (hg.disp_le hy₁ hy₂ he hY hσ hn).trans ?_
    refine le_trans ?_ hg.disp
    apply div_le_div_of_nonneg_right _ hc.le
    calc (T : ℝ) ^ H.K * ∑ k, |σ k| ≤ (T : ℝ) ^ H.K * ((MT T : ℝ) * (2 * H.hh T)) :=
          mul_le_mul_of_nonneg_left hsumσ2 hKpos
      _ = _ := by ring
  have hex : ∀ n ∈ C, ∃ Pn e, H.Pm T ≤ Pn ∧ Pn ≤ H.Pp T ∧
      Pn * (H.γ y₂ n - H.γ y₁ n) = -(∑ k, σ k * H.φ ((H.γ y₁ n - Y k) * Real.log T)) - e ∧
      |e| ≤ (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k| := by
    intro n hn
    rw [Finset.mem_filter] at hn
    exact hg.resp hy₁ hy₂ he hY hσ hn.2 (hd1 n hn.1)
  choose! Pf ef hPf using hex
  set a := nn j
  have hga_mem : H.γ y₁ a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) := by
    have h1 := abs_le.1 (hcl j)
    have h2 : 1 / (T : ℝ) ≤ 1 := by rw [div_le_one hT0]; linarith
    exact ⟨by linarith [(hY j).1], by linarith [(hY j).2]⟩
  have hnext := hg.next hy₁ hga_mem
  have hgap := hg.gap
  have hδ0 : 0 ≤ 4 * Real.pi / (H.m * Real.log T) := by positivity
  have hmono := H.mono y₁ hy₁
  have ha1 : H.γ y₁ a < H.γ y₁ (a + 1) := hmono (lt_add_one a)
  have haC : a ∈ C := by
    rw [hCdef, Finset.mem_filter]
    refine ⟨H.mem_IT hy₁ ?_, ⟨by linarith [hga_mem.1], by linarith [hga_mem.2]⟩⟩
    rw [abs_le]; constructor <;> linarith [hga_mem.1, hga_mem.2]
  have hbC : a + 1 ∈ C := by
    rw [hCdef, Finset.mem_filter]
    refine ⟨H.mem_IT hy₁ ?_, ⟨by linarith [hga_mem.1], by linarith [hga_mem.2]⟩⟩
    rw [abs_le]; constructor <;> linarith [hga_mem.1, hga_mem.2]
  have hpair : w a + w (a + 1) = 1 := by
    have := hlab j
    simp only [hwdef]
    by_cases h : a ∈ P
    · have h' : a + 1 ∉ P := this.1 h
      simp [h, h']
    · have h' : a + 1 ∈ P := by
        by_contra h''
        exact h (this.2 h'')
      simp [h, h']
  have hLam := Lam_nonneg 0
  have hga2 := hg.ga
  have hgaa : 3 / 4 ≤ famR1 T (H.γ y₁ a - Y j) := by
    refine le_trans ?_ (famR1_ge hT _)
    have h1 : |H.γ y₁ a - Y j| ≤ 4 * Real.pi / (H.m * Real.log T) + 2 / T := by
      have := hcl j
      have : 1 / (T : ℝ) ≤ 2 / T := by gcongr; norm_num
      linarith
    have := mul_le_mul_of_nonneg_left h1 hLam
    linarith
  have hgab : 3 / 4 ≤ famR1 T (H.γ y₁ (a + 1) - Y j) := by
    refine le_trans ?_ (famR1_ge hT _)
    have h1 : |H.γ y₁ (a + 1) - Y j| ≤ 4 * Real.pi / (H.m * Real.log T) + 2 / T := by
      have h2 := abs_le.1 (hcl j)
      have h3 : 1 / (T : ℝ) ≤ 2 / T := by gcongr; norm_num
      rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left h1 hLam
    linarith
  have htwo := hg.tw y₁ hy₁ a hga_mem (Y j) (by rw [abs_sub_comm]; exact hcl j) C
    (fun n hn => (Finset.mem_filter.1 hn).2)
  have hX : 0 ≤ H.Xc T := by
    unfold Xc cI
    have := H.Dd_nonneg
    have := H.Sg_nonneg hT
    have := H.C_pos
    positivity
  have hτ : 0 ≤ H.tau T := by unfold tau; positivity
  have key := Selberg.Core.core_bound I C (Finset.filter_subset _ _) hw
    (fun t => famR_hasDerivAt hT t) (famR1_lip hT) (x := fun n => H.γ y₁ n - Y j)
    (Δ := fun n => H.γ y₂ n - H.γ y₁ n) (P := Pf) (e := ef) hj
    (ψ := fun n k => H.φ ((H.γ y₁ n - Y k) * Real.log T)) (Pm := H.Pm T) (Pp := H.Pp T)
    (τ := H.tau T) (X := H.Xc T) (Sg := H.Sg T) (lam := H.lam T) (s₀ := 2 * H.hh T)
    (ω := H.om T) (ε₀ := H.ε₀) (S₁ := Lam 0) hg.Pm_pos hX hτ
    (fun n hn => ⟨(hPf n hn).1, (hPf n hn).2.1⟩) (fun n hn => (hPf n hn).2.2.1)
    (fun n hn => by
      refine (hPf n hn).2.2.2.trans ?_
      unfold tau
      calc (T : ℝ) ^ (-H.ρ) * ∑ k, |σ k| ≤ (T : ℝ) ^ (-H.ρ) * ((MT T : ℝ) * |σ j|) :=
            mul_le_mul_of_nonneg_left hsumσ (by positivity)
        _ = _ := by ring)
    (fun k hk => hg.cross hy₁ (hY j) (hsep j k (Ne.symm hk)) C (Finset.filter_subset _ _))
    (hg.sum_f1 hy₁ (hY j) C (Finset.filter_subset _ _))
    (fun n hn => hdisp n (Finset.filter_subset _ _ hn)) (hσ j)
    (hg.out (hY j) hw1 hdisp hd1) (a := a) (b := a + 1) (by omega) haC hbC hpair
    (fun n _ => famR1_le hT _) hgaa hgab htwo
  have e : ∑ n ∈ I, w n * (famR T (H.γ y₁ n - Y j + (H.γ y₂ n - H.γ y₁ n)) -
      famR T (H.γ y₁ n - Y j)) = ∑ n ∈ H.IT T, (if n ∈ P then (1 : ℝ) else 0) *
        (famR T (H.γ y₂ n - Y j) - famR T (H.γ y₁ n - Y j)) := by
    refine sum_congr rfl fun n _ => ?_
    simp only [hwdef]
    congr 3
    ring
  rw [← e]
  refine le_trans ?_ key
  have hPp := hg.Pp_le
  have hPm := hg.Pm_ge
  have hPp0 : 0 < H.Pp T := by
    unfold Pp; have := H.κ_nonneg; positivity
  have hmL : 0 < H.m * Real.log T := by positivity
  have h1 : 1 / (H.m * Real.log T) ≤ 3 / 4 / H.Pp T := by
    rw [div_div, div_le_div_iff₀ hmL (by positivity)]
    nlinarith only [hPp, hL, hm]
  have h2 : Lam 0 * H.ε₀ / H.Pm T ≤ 1 / (2 * (H.m * Real.log T)) := by
    have hε := H.ε₀_le
    have h8 : Lam 0 * H.ε₀ ≤ 1 / 8 := by
      rcases le_total 0 H.ε₀ with h | h
      · nlinarith only [hε, h, hLam]
      · nlinarith only [hε, h, hLam]
    rcases le_total (Lam 0 * H.ε₀) 0 with h | h
    · have h9 : Lam 0 * H.ε₀ / H.Pm T ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hg.Pm_pos.le
      have h10 : 0 < 1 / (2 * (H.m * Real.log T)) := by positivity
      linarith only [h9, h10]
    · calc Lam 0 * H.ε₀ / H.Pm T ≤ (1 / 8) / (H.m / 4 * Real.log T) :=
            div_le_div₀ (by norm_num) h8 (by positivity) hPm
        _ = 1 / (2 * (H.m * Real.log T)) := by field_simp; ring
  have h3 : Lam 0 * C.card * H.lam T ^ 2 * (2 * H.hh T) ≤
      Lam 0 * H.cI T * H.lam T ^ 2 * (2 * H.hh T) := by
    have hcC : (C.card : ℝ) ≤ H.cI T := by
      unfold cI; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h11 : 0 ≤ H.lam T ^ 2 * (2 * H.hh T) := by unfold hh; positivity
    have h12 := mul_le_mul_of_nonneg_right hcC (mul_nonneg hLam h11)
    nlinarith only [h12]
  have herr := hg.err_le
  unfold err at herr
  have e4 : 1 / (4 * H.m * Real.log T) = 1 / (H.m * Real.log T) - 1 / (2 * (H.m * Real.log T)) -
      1 / (4 * H.m * Real.log T) := by
    field_simp; ring
  rw [div_eq_mul_one_div (|σ j|)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [h1, h2, h3, herr, e4]

end Moving

end Selberg.Explicit
