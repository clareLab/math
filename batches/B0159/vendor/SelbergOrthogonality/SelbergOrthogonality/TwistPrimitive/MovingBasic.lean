-- Changed for B0159: the pole order mF of F is a field (it was 0).
module

public import SelbergDefinitions.TwistPrimitive.MovingBasic
public import SelbergOrthogonality.TwistPrimitive.Data
public import SelbergOrthogonality.TwistPrimitive.Core
public import SelbergOrthogonality.TwistPrimitive.Phase
public import SelbergOrthogonality.TwistPrimitive.Average
public import SelbergOrthogonality.TwistPrimitive.DegreeCmp

@[expose] public section

noncomputable section

open Complex Filter Set Finset MeasureTheory
open scoped Topology

namespace Selberg.Explicit

def dirSum {ι : Type*} {M : ℕ} (v : Fin M → ι → ℝ) (σ : Fin M → ℝ) : ι → ℝ :=
  fun i => ∑ k, σ k * v k i

def SmallAt {ι : Type*} (F : (ι → ℝ) → Coeff) (γ : (ι → ℝ) → ℤ → ℝ) (Mz : ℂ → ℂ) (degM : ℝ)
    (y : ι → ℝ) : Prop :=
  ∀ (b c : Coeff) (Ab Ac : Archimedean) (mb mc : ℕ) (gb gc : ℂ → ℂ),
    SelbergClass b → SelbergClass c → Continuation b Ab mb gb → Continuation c Ac mc gc →
    F y = b * c → b ≠ 1 → c ≠ 1 → Ab.degree ≤ degM →
    ∃ W₀ : ℝ, ∀ W, W₀ ≤ W → ∃ n : ℤ,
      analyticOrderNatAt Mz (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) <
        analyticOrderNatAt gb (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) ∧
      |γ y n - W ^ 4| ≤ W ^ 2 / 4

structure Moving (ι : Type*) where
  A : Archimedean
  F : (ι → ℝ) → Coeff
  g : (ι → ℝ) → ℂ → ℂ
  mF : ℕ
  γ : (ι → ℝ) → ℤ → ℝ
  Φ : (ι → ℝ) → ℝ → ℝ
  Φ' : (ι → ℝ) → ℝ → ℝ
  φ : ℝ → ℝ
  v : ℕ → ℝ → ι → ℝ
  S : ℕ → Finset ι
  c₀ : ℝ
  m : ℝ
  κ : ℝ
  ε₀ : ℝ
  C : ℝ
  c : ℝ
  K : ℝ
  ρ : ℝ
  sel : ∀ y ∈ cube ι, SelbergClass (F y)
  ne_one : ∀ y ∈ cube ι, F y ≠ 1
  cont : ∀ y ∈ cube ι, Continuation (F y) A mF (g y)
  Mz : ℂ → ℂ
  degM : ℝ
  ord_mov : ∀ y ∈ cube ι, ∀ n, analyticOrderAt (xi A mF (g y)) (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) =
    analyticOrderAt Mz (((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) + 1
  ord_fix : ∀ y ∈ cube ι, ∀ s, (∀ n, s ≠ ((1 / 2 : ℝ) : ℂ) + (γ y n : ℂ) * I) →
    analyticOrderAt (xi A mF (g y)) s = analyticOrderAt Mz s
  Mz_diff : Differentiable ℂ Mz
  Mz_ne : ∃ c, Mz c ≠ 0
  Mz_line : ∀ s, Mz s = 0 → s.re = 1 / 2
  Mz_rvm : ∃ C₀ T₁ : ℝ, ∀ t₀ U : ℝ, T₁ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
    zerosIn Mz t₀ U ≤ degM / (2 * Real.pi) * U * Real.log t₀ + C₀ * (U + Real.log t₀)
  Mz_count : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → zerosIn Mz (-t) (2 * t) ≤ C * t * Real.log (2 + t)
  Mz_summ : Summable fun ρ : {ρ : ℂ // Mz ρ = 0} =>
    (analyticOrderNatAt Mz ρ.1 : ℝ) / (1 + |ρ.1.im|) ^ 2
  small : ∀ᵐ y ∂(Measure.infinitePi fun _ : ι => unif), y ∈ cube ι → SmallAt F γ Mz degM y
  mono : ∀ y ∈ cube ι, StrictMono (γ y)
  meas : ∀ n, Measurable fun y => γ y n
  hasDeriv : ∀ y ∈ cube ι, ∀ t, HasDerivAt (Φ y) (Φ' y t) t
  phase : ∀ y ∈ cube ι, ∀ n : ℤ, Φ y (γ y n) = c₀ + n * Real.pi
  c_pos : 0 < c
  lower : ∀ y ∈ cube ι, ∀ t, c ≤ Φ' y t
  upper : ∀ y ∈ cube ι, ∀ t, Φ' y t ≤ C * Real.log (2 + |t|)
  origin : ∀ y ∈ cube ι, |Φ y 0| ≤ C
  m_pos : 0 < m
  κ_nonneg : 0 ≤ κ
  κ_le : κ ≤ m / 4
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1
  K_nonneg : 0 ≤ K
  spacing : ∀ᶠ T : ℕ in atTop, ∀ y ∈ cube ι, ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
    (m / 2 - κ) * Real.log T ≤ Φ' y t ∧ Φ' y t ≤ (m / 2 + κ) * Real.log T
  supp : ∀ T Y i, i ∉ S T → v T Y i = 0
  v_le : ∀ T Y i, |v T Y i| ≤ (T : ℝ) ^ K
  card_le : ∀ᶠ T : ℕ in atTop, ((S T).card : ℝ) ≤ (T : ℝ) ^ K
  response : ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
    y + dirSum (fun k => v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
    (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * K + 3))) →
    ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T),
      |Φ (y + dirSum (fun k => v T (Y k)) σ) t - Φ y t -
        ∑ k, σ k * φ ((t - Y k) * Real.log T)| ≤ (T : ℝ) ^ (-ρ) * ∑ k, |σ k|
  crude : ∀ᶠ T : ℕ in atTop, ∀ (M : ℕ) (Y σ : Fin M → ℝ) (y : ι → ℝ), y ∈ cube ι →
    y + dirSum (fun k => v T (Y k)) σ ∈ cube ι → (∀ k, Y k ∈ Icc (T : ℝ) (2 * T)) →
    (∀ k, |σ k| ≤ 2 * (T : ℝ) ^ (-(2 * K + 3))) →
    ∀ t, |t| ≤ (T : ℝ) ^ 2 →
      |Φ (y + dirSum (fun k => v T (Y k)) σ) t - Φ y t| ≤ (T : ℝ) ^ K * ∑ k, |σ k|
  φ_dec : ∀ x, |φ x| ≤ C / (1 + x ^ 2)
  two : ∀ᶠ T : ℕ in atTop, ∀ y ∈ cube ι, ∀ a : ℤ, γ y a ∈ Icc ((T : ℝ) - 1) (2 * T + 1) →
    ∀ x, |x - γ y a| ≤ 1 / T → ∀ J : Finset ℤ, (∀ n ∈ J, γ y n ∈ Icc ((T : ℝ) / 2) (3 * T)) →
      ∑ n ∈ J, |φ ((γ y n - x) * Real.log T) -
        ((if n = a then 1 else 0) - (if n = a + 1 then 1 else 0))| ≤ ε₀
  ε₀_le : ε₀ * (8 * (Lam 0 + 1)) ≤ 1

namespace Moving

variable {ι : Type*} (H : Moving ι)

lemma C_pos : 0 < H.C := by
  have hc := H.c_pos
  by_contra hC
  push Not at hC
  have h0 : (fun _ : ι => (0 : ℝ)) ∈ cube ι := fun i => by simp
  have h1 := (H.lower _ h0 0).trans (H.upper _ h0 0)
  have h2 : 0 ≤ Real.log (2 + |(0 : ℝ)|) := Real.log_nonneg (by simp)
  nlinarith

lemma Φ_mono {y : ι → ℝ} (hy : y ∈ cube ι) : Monotone (H.Φ y) :=
  monotone_of_hasDerivAt_nonneg (H.hasDeriv y hy) fun t => H.c_pos.le.trans (H.lower y hy t)

lemma Φ_diff_le {y : ι → ℝ} (hy : y ∈ cube ι) {R : ℝ} (hR : 0 ≤ R) {t : ℝ} (ht : |t| ≤ R) :
    |H.Φ y t - H.Φ y 0| ≤ H.C * Real.log (2 + R) * |t| := by
  have hC := H.C_pos
  have hhi : ∀ s ∈ Icc (min 0 t) (max 0 t), H.Φ' y s ≤ H.C * Real.log (2 + R) := by
    intro s hs
    refine (H.upper y hy s).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have : |s| ≤ R := by
      rcases le_total 0 t with h | h
      · rw [min_eq_left h, max_eq_right h] at hs
        rw [abs_of_nonneg hs.1]
        exact hs.2.trans ((le_abs_self t).trans ht)
      · rw [min_eq_right h, max_eq_left h] at hs
        rw [abs_le]
        constructor
        · have := neg_abs_le t
          linarith [hs.1, abs_le.1 ht]
        · linarith [hs.2]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlo : ∀ s ∈ Icc (min 0 t) (max 0 t), H.c ≤ H.Φ' y s := fun s _ => H.lower y hy s
  have hb := phase_bounds (H.hasDeriv y hy) (min_le_max (a := 0) (b := t)) hlo hhi
  rcases le_total 0 t with h | h
  · rw [min_eq_left h, max_eq_right h] at hb
    rw [abs_of_nonneg h]
    have := hb.2
    have h1 : 0 ≤ H.Φ y t - H.Φ y 0 := by nlinarith [H.c_pos, hb.1]
    rw [abs_of_nonneg h1]
    linarith
  · rw [min_eq_right h, max_eq_left h] at hb
    rw [abs_of_nonpos h]
    have h1 : 0 ≤ H.Φ y 0 - H.Φ y t := by nlinarith [H.c_pos, hb.1]
    rw [abs_sub_comm, abs_of_nonneg h1]
    linarith [hb.2]

lemma Φ_diff_ge {y : ι → ℝ} (hy : y ∈ cube ι) (a b : ℝ) :
    H.c * |b - a| ≤ |H.Φ y b - H.Φ y a| := by
  obtain ⟨ξ, -, -, he⟩ := phase_mvt (H.hasDeriv y hy) a b
  rw [he, abs_mul, abs_of_pos (H.c_pos.trans_le (H.lower y hy ξ))]
  exact mul_le_mul_of_nonneg_right (H.lower y hy ξ) (abs_nonneg _)

def NT (T : ℕ) : ℕ :=
  ⌈(H.C * Real.log (2 + 4 * T) * (4 * T) + H.C + |H.c₀|) / Real.pi⌉₊

def IT (T : ℕ) : Finset ℤ := Finset.Icc (-(H.NT T : ℤ)) (H.NT T)

lemma n_le {y : ι → ℝ} (hy : y ∈ cube ι) (n : ℤ) {R : ℝ} (hR : 0 ≤ R) (hn : |H.γ y n| ≤ R) :
    |(n : ℝ)| * Real.pi ≤ H.C * Real.log (2 + R) * R + H.C + |H.c₀| := by
  have h1 := H.Φ_diff_le hy hR hn
  have h2 := H.phase y hy n
  have h3 := H.origin y hy
  have hC := H.C_pos
  have hlog : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have h4 : H.C * Real.log (2 + R) * |H.γ y n| ≤ H.C * Real.log (2 + R) * R :=
    mul_le_mul_of_nonneg_left hn (by positivity)
  have e : (n : ℝ) * Real.pi = (H.Φ y (H.γ y n) - H.Φ y 0) + H.Φ y 0 - H.c₀ := by
    rw [h2]; ring
  rw [← abs_of_pos Real.pi_pos, ← abs_mul, e]
  calc |H.Φ y (H.γ y n) - H.Φ y 0 + H.Φ y 0 - H.c₀|
      ≤ |H.Φ y (H.γ y n) - H.Φ y 0| + |H.Φ y 0| + |H.c₀| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma mem_IT {y : ι → ℝ} (hy : y ∈ cube ι) {T : ℕ} {n : ℤ} (hn : |H.γ y n| ≤ 4 * T) :
    n ∈ H.IT T := by
  have h := H.n_le hy n (by positivity) hn
  have hpi := Real.pi_pos
  have h2 : |(n : ℝ)| ≤ H.NT T := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hpi]
    exact h
  rw [IT, Finset.mem_Icc]
  have h3 : |n| ≤ (H.NT T : ℤ) := by exact_mod_cast h2
  exact abs_le.1 h3

lemma gamma_le_of_mem {y : ι → ℝ} (hy : y ∈ cube ι) {T : ℕ} {n : ℤ} (hn : n ∈ H.IT T) :
    |H.γ y n| ≤ (H.NT T * Real.pi + 2 * H.C + |H.c₀|) / H.c := by
  rw [le_div_iff₀ H.c_pos]
  have h1 := H.Φ_diff_ge hy 0 (H.γ y n)
  rw [sub_zero] at h1
  have h2 := H.phase y hy n
  have h3 := H.origin y hy
  rw [IT, Finset.mem_Icc] at hn
  have h4 : |(n : ℝ)| ≤ H.NT T := by
    have : |n| ≤ (H.NT T : ℤ) := abs_le.2 hn
    exact_mod_cast this
  have h5 : |H.Φ y (H.γ y n) - H.Φ y 0| ≤ H.NT T * Real.pi + 2 * H.C + |H.c₀| := by
    rw [h2]
    calc |H.c₀ + n * Real.pi - H.Φ y 0| ≤ |H.c₀| + |(n : ℝ)| * Real.pi + |H.Φ y 0| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) le_rfl)
          rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ _ := by nlinarith [Real.pi_pos, H.C_pos]
  rw [mul_comm]
  linarith

lemma gamma_sq_ge {y : ι → ℝ} (hy : y ∈ cube ι) {n : ℤ} (h1 : 1 ≤ |H.γ y n|) :
    |(n : ℝ)| * Real.pi ≤ (3 * H.C + |H.c₀|) * H.γ y n ^ 2 := by
  have hC := H.C_pos
  have h := H.n_le hy n (abs_nonneg _) le_rfl
  have hl : Real.log (2 + |H.γ y n|) ≤ 2 * |H.γ y n| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 + |H.γ y n| by positivity)
    linarith
  have hsq : |H.γ y n| ^ 2 = H.γ y n ^ 2 := sq_abs _
  have h2 : 1 ≤ H.γ y n ^ 2 := by nlinarith
  calc |(n : ℝ)| * Real.pi ≤ H.C * Real.log (2 + |H.γ y n|) * |H.γ y n| + H.C + |H.c₀| := h
    _ ≤ H.C * (2 * |H.γ y n|) * |H.γ y n| + H.C * H.γ y n ^ 2 + |H.c₀| * H.γ y n ^ 2 := by
        gcongr
        · nlinarith
        · nlinarith [abs_nonneg H.c₀]
    _ = (3 * H.C + |H.c₀|) * H.γ y n ^ 2 := by rw [← hsq]; ring

lemma count_near {y : ι → ℝ} (hy : y ∈ cube ι) {T : ℕ}
    (hsp : ∀ t ∈ Icc ((T : ℝ) / 4) (4 * T), H.Φ' y t ≤ (H.m / 2 + H.κ) * Real.log T)
    (J : Finset ℤ) {Y R : ℝ} (hR : 0 ≤ R) (h1 : (T : ℝ) / 4 ≤ Y - R) (h2 : Y + R ≤ 4 * T) :
    ((J.filter fun n => H.γ y n ∈ Icc (Y - R) (Y + R)).card : ℝ) ≤
      2 * R * ((H.m / 2 + H.κ) * Real.log T) / Real.pi + 1 := by
  refine (count_le (H.phase y hy) (H.Φ_mono hy) J (by linarith)).trans ?_
  have hb := phase_bounds (H.hasDeriv y hy) (show Y - R ≤ Y + R by linarith)
    (lo := H.c) (hi := (H.m / 2 + H.κ) * Real.log T) (fun t _ => H.lower y hy t)
    (fun t ht => hsp t ⟨h1.trans ht.1, ht.2.trans h2⟩)
  have hpi := Real.pi_pos
  have : (H.Φ y (Y + R) - H.Φ y (Y - R)) / Real.pi ≤
      2 * R * ((H.m / 2 + H.κ) * Real.log T) / Real.pi := by
    apply div_le_div_of_nonneg_right _ hpi.le
    linarith [hb.2]
  linarith

end Moving

end Selberg.Explicit
