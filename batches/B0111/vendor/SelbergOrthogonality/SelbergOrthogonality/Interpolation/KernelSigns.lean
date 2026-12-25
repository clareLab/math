module

public import SelbergOrthogonality.Interpolation.SignShort
public import SelbergOrthogonality.Interpolation.KernelWeights

@[expose] public section

noncomputable section

open Finset Real Set

namespace Selberg.Interpolation

theorem sigma_budget {N : Type} {Fb : N → Type} [∀ n, Fintype (Fb n)] (b : (Σ n, Fb n) → ℝ)
    (hb0 : ∀ x, 0 ≤ b x) (g : N → ℝ) (hg : Summable g) (hfib : ∀ n, ∑ j, b ⟨n, j⟩ ≤ g n) :
    Summable b ∧ ∑' x, b x ≤ ∑' n, g n := by
  have hper (n : N) : (∑' j : Fb n, b ⟨n, j⟩) ≤ g n := by rw [tsum_fintype]; exact hfib n
  have hs : Summable (fun n => ∑' j : Fb n, b ⟨n, j⟩) :=
    hg.of_nonneg_of_le (fun n => tsum_nonneg fun j => hb0 ⟨n, j⟩) hper
  have hbs : Summable b := (summable_sigma_of_nonneg hb0).2 ⟨fun _ => Summable.of_finite, hs⟩
  refine ⟨hbs, ?_⟩
  rw [hbs.tsum_sigma' (fun _ => Summable.of_finite)]
  exact hs.tsum_le_tsum hper hg

theorem exists_C1 {K c : ℝ} (hK : 0 < K) {k : ℕ} (hk : 0 < k) (hc : 0 < c) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ (K / C₁ ^ 2) ^ k ≤ c := by
  refine ⟨√(K * (1 / c + 1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have h1 : K / (K * (1 / c + 1)) = c / (1 + c) := by field_simp
  rw [h1]
  have h2 : c / (1 + c) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  calc (c / (1 + c)) ^ k ≤ c / (1 + c) := pow_le_of_le_one (by positivity) h2 hk.ne'
    _ ≤ c := div_le_self hc.le (by linarith)

theorem grid_point {lo W s : ℝ} {N : ℕ} (hN : 0 < N) (h₀ : lo ≤ s) (h₁ : s ≤ lo + 4 * W) :
    ⌊(s - lo) * N⌋₊ < ⌈4 * W * N⌉₊ + 1 ∧ lo + (⌊(s - lo) * N⌋₊ : ℝ) / N ≤ s ∧
      s ≤ lo + (⌊(s - lo) * N⌋₊ : ℝ) / N + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : 0 ≤ (s - lo) * N := mul_nonneg (by linarith) hN'.le
  have hf := Nat.floor_le ha
  have hf' := Nat.lt_floor_add_one ((s - lo) * N)
  refine ⟨?_, ?_, ?_⟩
  · have : ⌊(s - lo) * N⌋₊ ≤ ⌈4 * W * N⌉₊ := by
      apply Nat.floor_le_of_le
      calc (s - lo) * N ≤ 4 * W * N := mul_le_mul_of_nonneg_right (by linarith) hN'.le
        _ ≤ ⌈4 * W * N⌉₊ := Nat.le_ceil _
    omega
  · have : (⌊(s - lo) * N⌋₊ : ℝ) / N ≤ s - lo := by rw [div_le_iff₀ hN']; linarith
    linarith
  · have : s - lo ≤ (⌊(s - lo) * N⌋₊ : ℝ) / N + 1 / N := by
      rw [← add_div, le_div_iff₀ hN']; linarith
    linarith

theorem grid_count {W₀ Z : ℝ} (hW₀ : 0 ≤ W₀) (hZ : 1 ≤ Z) :
    ((⌈4 * (W₀ * √Z) * (⌈Z⌉₊ ^ 4 : ℕ)⌉₊ : ℕ) + 1 : ℝ) ≤ (64 * W₀ + 2) * Z ^ 5 := by
  have hZ0 : 0 ≤ Z := by linarith
  have hc : (⌈Z⌉₊ : ℝ) ≤ Z + 1 := (Nat.ceil_lt_add_one hZ0).le
  have hN : ((⌈Z⌉₊ ^ 4 : ℕ) : ℝ) ≤ 16 * Z ^ 4 := by
    push_cast
    calc (⌈Z⌉₊ : ℝ) ^ 4 ≤ (Z + 1) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4
      _ ≤ (2 * Z) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = 16 * Z ^ 4 := by ring
  have hs : √Z ≤ Z := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : (⌈4 * (W₀ * √Z) * (⌈Z⌉₊ ^ 4 : ℕ)⌉₊ : ℝ) ≤ 4 * (W₀ * √Z) * (⌈Z⌉₊ ^ 4 : ℕ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : 4 * (W₀ * √Z) * ((⌈Z⌉₊ ^ 4 : ℕ) : ℝ) ≤ 4 * (W₀ * Z) * (16 * Z ^ 4) := by
    gcongr
  have h3 : (1 : ℝ) ≤ Z ^ 5 := one_le_pow₀ hZ
  nlinarith

theorem double_geom {T : ℕ → ℝ} (hT1 : ∀ k, 1 ≤ T k) (hT : ∀ k, (2 : ℝ) ^ k ≤ 2 * T k) :
    Summable (fun n : ℕ × ℕ => 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3) ∧
      ∑' n : ℕ × ℕ, 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3 ≤ 64 := by
  set a : ℕ → ℝ := fun μ => (1 / 8 : ℝ) ^ μ
  set b : ℕ → ℝ := fun k => 8 * (1 / 8 : ℝ) ^ k
  have ha : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hb : Summable b := ha.mul_left 8
  have hab : Summable (fun n : ℕ × ℕ => a n.1 * b n.2) :=
    ha.mul_of_nonneg hb (fun _ => by positivity) (fun _ => by positivity)
  have hle : ∀ n : ℕ × ℕ, 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3 ≤ a n.1 * b n.2 := by
    intro n
    have hT0 : 0 < T n.2 := by linarith [hT1 n.2]
    have e1 : ∀ μ : ℕ, ((2 : ℝ) ^ μ) ^ 3 = 8 ^ μ := fun μ => by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : (8 : ℝ) ^ n.2 ≤ 8 * T n.2 ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) (hT n.2) 3
      rw [e1] at this
      nlinarith
    simp only [a, b]
    rw [mul_pow, e1, one_div_pow, one_div_pow]
    have h8p : (0 : ℝ) < 8 ^ n.1 := by positivity
    have h8q : (0 : ℝ) < 8 ^ n.2 := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h8 h8p.le]
  have hs := hab.of_nonneg_of_le (fun n => by have := hT1 n.2; positivity) hle
  refine ⟨hs, ?_⟩
  calc ∑' n : ℕ × ℕ, 1 / ((2 : ℝ) ^ n.1 * T n.2) ^ 3 ≤ ∑' n : ℕ × ℕ, a n.1 * b n.2 :=
        hs.tsum_le_tsum hle hab
    _ = (∑' μ, a μ) * ∑' k, b k := (ha.tsum_mul_tsum hb hab).symm
    _ ≤ 64 := by
        simp only [a, b, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num : (1 / 8 : ℝ) < 1)]
        norm_num

namespace KernelFamily

structure Good (F : KernelFamily) (Cb K₀ : ℝ) : Prop where
  ϖ_nonneg : 0 ≤ F.ϖ
  ϖ_le : F.ϖ ≤ 1
  Cb_pos : 0 < Cb
  K₀_nonneg : 0 ≤ K₀
  one_le_T : ∀ k, 1 ≤ F.T k
  T_ge : ∀ k, (2 : ℝ) ^ k ≤ 2 * F.T k
  B_pos : ∀ k, 0 < F.B k
  bound : ∀ k v, 0 < v → ‖F.K₁ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k * F.B k ∧
      ‖F.K₂ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 2 * F.B k
  decay : ∀ k v, 0 < v → K₀ ≤ |log v - F.c k| →
      ‖F.K₁ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 4 * F.B k * (F.T k * |log v - F.c k|) ^ (-14 : ℝ) ∧
      ‖F.K₂ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 4 * F.B k * (F.T k * |log v - F.c k|) ^ (-14 : ℝ)

variable {F : KernelFamily} {Cb K₀ : ℝ}

theorem Good.inB (hF : F.Good Cb K₀) {k : ℕ} {v v₀ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) :
    ‖F.K₁ k v‖ ≤ Cb * v₀ ^ (-F.ϖ) * F.B k * F.T k ∧ ‖F.K₂ k v‖ ≤ Cb * v₀ ^ (-F.ϖ) * F.B k * F.T k ^ 2 := by
  have hv0 : 0 < v := hv₀.trans_le hv
  have hr : v ^ (-F.ϖ) ≤ v₀ ^ (-F.ϖ) := rpow_le_rpow_of_nonpos hv₀ hv (by linarith [hF.ϖ_nonneg])
  have hB := hF.B_pos k
  have hT := hF.one_le_T k
  have hC := hF.Cb_pos
  obtain ⟨h1, h2⟩ := hF.bound k v hv0
  constructor
  · calc ‖F.K₁ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k * F.B k := h1
      _ ≤ Cb * v₀ ^ (-F.ϖ) * F.T k * F.B k := by gcongr
      _ = _ := by ring
  · calc ‖F.K₂ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 2 * F.B k := h2
      _ ≤ Cb * v₀ ^ (-F.ϖ) * F.T k ^ 2 * F.B k := by gcongr
      _ = _ := by ring

theorem Good.outB (hF : F.Good Cb K₀) {k : ℕ} {v v₀ W : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v)
    (hW : 1 ≤ W) (hWK : K₀ ≤ W) (hlog : W ≤ |log v - F.c k|) :
    ‖F.K₁ k v‖ ≤ (Cb * v₀ ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W ^ (-14 : ℝ)) * F.T k ∧
      ‖F.K₂ k v‖ ≤ (Cb * v₀ ^ (-F.ϖ) * F.B k * F.T k ^ 3 * W ^ (-14 : ℝ)) * F.T k ^ 2 := by
  have hv0 : 0 < v := hv₀.trans_le hv
  have hr : v ^ (-F.ϖ) ≤ v₀ ^ (-F.ϖ) := rpow_le_rpow_of_nonpos hv₀ hv (by linarith [hF.ϖ_nonneg])
  have hB := hF.B_pos k
  have hT := hF.one_le_T k
  have hC := hF.Cb_pos
  have hW0 : 0 < W := by linarith
  have hTW : W ≤ F.T k * |log v - F.c k| := by nlinarith [abs_nonneg (log v - F.c k)]
  have hd : (F.T k * |log v - F.c k|) ^ (-14 : ℝ) ≤ W ^ (-14 : ℝ) :=
    rpow_le_rpow_of_nonpos hW0 hTW (by norm_num)
  obtain ⟨h1, h2⟩ := hF.decay k v hv0 (hWK.trans hlog)
  have hWp : 0 ≤ W ^ (-14 : ℝ) := by positivity
  have hT4 : F.T k ^ 4 ≤ F.T k ^ 3 * F.T k ^ 2 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hT (by norm_num)
  constructor
  · calc ‖F.K₁ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 4 * F.B k * (F.T k * |log v - F.c k|) ^ (-14 : ℝ) := h1
      _ ≤ Cb * v₀ ^ (-F.ϖ) * F.T k ^ 4 * F.B k * W ^ (-14 : ℝ) := by gcongr
      _ = _ := by ring
  · calc ‖F.K₂ k v‖ ≤ Cb * v ^ (-F.ϖ) * F.T k ^ 4 * F.B k * (F.T k * |log v - F.c k|) ^ (-14 : ℝ) := h2
      _ ≤ Cb * v₀ ^ (-F.ϖ) * (F.T k ^ 3 * F.T k ^ 2) * F.B k * W ^ (-14 : ℝ) := by gcongr
      _ = _ := by ring

theorem log_window {a v c W : ℝ} (ha : 0 < a) (hv : a ≤ v) (hv' : v ≤ 4 * a) (hW : 3 ≤ W)
    (h : 2 * W ≤ |log a - c|) : W ≤ |log v - c| := by
  have hv0 : 0 < v := ha.trans_le hv
  have h1 : log a ≤ log v := log_le_log ha hv
  have h2 : log v ≤ log a + 3 := by
    have : log v ≤ log (4 * a) := log_le_log hv0 hv'
    rw [log_mul (by norm_num) ha.ne'] at this
    have h4 : log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    linarith
  rcases le_total 0 (log a - c) with hc | hc
  · rw [abs_of_nonneg hc] at h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos hc] at h
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem min_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : min (a ^ 2) a ≤ min (b ^ 2) b :=
  min_le_min (pow_le_pow_left₀ ha hab 2) hab

theorem T_le_min {l T : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hT : 1 ≤ T) : T ≤ min ((l * T) ^ 2) (l * T) / l ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_min ?_ ?_
  · nlinarith [sq_nonneg l, mul_pos hl hl]
  · have := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ l * T)
    nlinarith

end KernelFamily

end Selberg.Interpolation
