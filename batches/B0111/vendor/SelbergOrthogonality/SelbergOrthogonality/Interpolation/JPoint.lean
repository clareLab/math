module

public import SelbergDefinitions.Interpolation.JPoint
public import SelbergOrthogonality.Interpolation.JAbel
public import SelbergOrthogonality.Interpolation.ELin

@[expose] public section

noncomputable section

open Finset Real MeasureTheory
open scoped Classical

namespace Selberg.Interpolation

def cvec (X H : ℝ) (z : Fin 2 → ℂ) : Fin 2 → ℂ := Matrix.mulVec ((gram 2 X H)⁻¹.map Complex.ofReal) z

theorem cvec_le {X H K : ℝ} (hK : 0 ≤ K) (hinv : ∀ r r', |(gram 2 X H)⁻¹ r r'| ≤ K)
    (z : Fin 2 → ℂ) (r : Fin 2) : ‖cvec X H z r‖ ≤ 2 * K * ‖z‖ := by
  unfold cvec
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply]
  have h0 := hinv r 0
  have h1 := hinv r 1
  have hz0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
  have hz1 : ‖z 1‖ ≤ ‖z‖ := norm_le_pi_norm z 1
  have hn : 0 ≤ ‖z‖ := norm_nonneg _
  calc ‖((gram 2 X H)⁻¹ r 0 : ℂ) * z 0 + ((gram 2 X H)⁻¹ r 1 : ℂ) * z 1‖
      ≤ |(gram 2 X H)⁻¹ r 0| * ‖z 0‖ + |(gram 2 X H)⁻¹ r 1| * ‖z 1‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
    _ ≤ K * ‖z‖ + K * ‖z‖ := by
        gcongr
    _ = 2 * K * ‖z‖ := by ring

theorem recover_affine (X H : ℝ) (z : Fin 2 → ℂ) (y : ℝ) :
    recover 2 X H z y = ((Real.log X / H : ℝ) : ℂ) *
      (cvec X H z 0 + (((y - X) / H : ℝ) : ℂ) * cvec X H z 1) := by
  unfold recover cvec coord
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]

theorem recover_cont (X H : ℝ) (z : Fin 2 → ℂ) : Continuous fun y => recover 2 X H z y := by
  have e : (fun y => recover 2 X H z y) = fun y => ((Real.log X / H : ℝ) : ℂ) *
      (cvec X H z 0 + (((y - X) / H : ℝ) : ℂ) * cvec X H z 1) := funext (recover_affine X H z)
  rw [e]
  fun_prop

theorem recover_smul2 (X H c : ℝ) (z : Fin 2 → ℂ) (y : ℝ) :
    recover 2 X H (c • z) y = c • recover 2 X H z y := recover_smul 2 X H c z y

namespace Data

variable (D : Data)

theorem piece_eq (I : Idx) :
    mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 = Set.Ico (D.X I) (D.X I + D.H I) := rfl

theorem mem_piece_m (I : Idx) {x : ℝ} (hx : 0 < x) (m : ℕ) :
    (m : ℝ) * x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 ↔
      m ∈ Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊ := by
  rw [D.piece_eq, Set.mem_Ico, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hx,
    lt_div_iff₀ hx]

theorem Jp_eq (I : Idx) (z : Fin 2 → ℂ) {x : ℝ} (hx : 0 < x) (hxL : (D.L : ℝ) ≤ x) :
    D.Jp I z x = ∑ m ∈ Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊,
      D.b m * recover 2 (D.X I) (D.H I) z (m * x) := by
  unfold Jp
  rw [ite_eq_right (not_lt.mpr hxL)]
  rw [tsum_eq_sum (s := Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊)]
  · refine sum_congr rfl fun m hm => ?_
    rw [Set.indicator_of_mem ((D.mem_piece_m I hx m).mpr hm)]
  · intro m hm
    rw [Set.indicator_of_notMem (fun h => hm ((D.mem_piece_m I hx m).mp h)), mul_zero]

theorem Jp_low (I : Idx) (z : Fin 2 → ℂ) {x : ℝ} (hx : x < D.L) : D.Jp I z x = 0 := by
  unfold Jp
  rw [ite_eq_left hx]

theorem Jp_add (hL : 1 ≤ D.L) (I : Idx) (z w : Fin 2 → ℂ) (x : ℝ) :
    D.Jp I (z + w) x = D.Jp I z x + D.Jp I w x := by
  rcases lt_or_ge x D.L with hx | hx
  · rw [D.Jp_low I _ hx, D.Jp_low I _ hx, D.Jp_low I _ hx, add_zero]
  · have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hL) hx
    rw [D.Jp_eq I _ hx0 hx, D.Jp_eq I _ hx0 hx, D.Jp_eq I _ hx0 hx, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [recover_add, mul_add]

theorem Jp_smul (hL : 1 ≤ D.L) (I : Idx) (c : ℝ) (z : Fin 2 → ℂ) (x : ℝ) :
    D.Jp I (c • z) x = c • D.Jp I z x := by
  rcases lt_or_ge x D.L with hx | hx
  · rw [D.Jp_low I _ hx, D.Jp_low I _ hx, smul_zero]
  · have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hL) hx
    rw [D.Jp_eq I _ hx0 hx, D.Jp_eq I _ hx0 hx, smul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [recover_smul2, Complex.real_smul, Complex.real_smul]
    ring

theorem Jp_measurable (hL : 1 ≤ D.L) (I : Idx) (z : Fin 2 → ℂ) : Measurable (D.Jp I z) := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  set N := ⌈(D.X I + D.H I) / D.L⌉₊
  set ind := (mainLevels.piece (D.bigP I.1) I.2.1 I.2.2).indicator
    (fun y => recover 2 (D.X I) (D.H I) z y)
  have hind : Measurable ind := (recover_cont _ _ z).measurable.indicator measurableSet_Ico
  have e : D.Jp I z = fun x : ℝ => if x < (D.L : ℝ) then 0 else ∑ m ∈ range N, D.b m * ind (m * x) := by
    funext x
    unfold Jp
    split_ifs with hx
    · rfl
    · push Not at hx
      have hx0 : 0 < x := lt_of_lt_of_le hL0 hx
      rw [tsum_eq_sum (s := range N)]
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      have hmr : (D.X I + D.H I) / D.L ≤ m := (Nat.ceil_le).mp hm
      rw [div_le_iff₀ hL0] at hmr
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have : D.X I + D.H I ≤ m * x := hmr.trans (mul_le_mul_of_nonneg_left hx hm0)
      have hn : (m : ℝ) * x ∉ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 := by
        rw [D.piece_eq]
        intro h
        exact absurd h.2 (not_lt.mpr this)
      rw [Set.indicator_of_notMem hn, mul_zero]
  rw [e]
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  exact Finset.measurable_sum _ fun m _ => measurable_const.mul (hind.comp (measurable_const_mul _))

theorem Jp_le (I : Idx) (z : Fin 2 → ℂ) {Cb ε : ℝ} (hb : ShortB D.b Cb ε) (hCb : 0 ≤ Cb) (hε : 0 ≤ ε)
    (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK)
    {x : ℝ} (hxL : (D.L : ℝ) ≤ x) (hx1 : 1 ≤ x) :
    ‖D.Jp I z x‖ ≤ Real.log (D.X I) / D.H I * (2 * gramK * ‖z‖ * (3 + x / D.H I)) *
      (3 * Cb * (12 * D.X I) ^ ε * √(D.H I / x + 1)) := by
  have hx0 : 0 < x := by linarith
  set X := D.X I with hXd
  set H := D.H I with hHd
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hlog : 0 ≤ Real.log X / H := div_nonneg (Real.log_nonneg hX.le) hH.le
  have hRHS : 0 ≤ Real.log X / H * (2 * gramK * ‖z‖ * (3 + x / H)) *
      (3 * Cb * (12 * X) ^ ε * √(H / x + 1)) := by positivity
  rw [D.Jp_eq I z hx0 hxL]
  set s := ⌈X / x⌉₊ with hsd
  set e := ⌈(X + H) / x⌉₊ with hed
  by_cases hse : s < e
  · have hXx : 0 < X / x := div_pos (by linarith) hx0
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hXx).ne'
    have hs_ge : X / x ≤ s := Nat.le_ceil _
    have hs_lt : (s : ℝ) < (X + H) / x := Nat.lt_ceil.mp hse
    have he_lt : (e : ℝ) < (X + H) / x + 1 := Nat.ceil_lt_add_one (by positivity)
    have hs1r : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    have hx2 : x < 2 * X := by
      have h1 : 1 < (X + H) / x := lt_of_le_of_lt hs1r hs_lt
      rw [lt_div_iff₀ hx0] at h1
      linarith
    have he4 : e ≤ 4 * s := by
      have h1 : 1 ≤ 2 * X / x := by rw [le_div_iff₀ hx0]; linarith
      have h2 : (X + H) / x ≤ 2 * X / x := div_le_div_of_nonneg_right (by linarith) hx0.le
      have h3 : 2 * X / x = 2 * (X / x) := by ring
      have : (e : ℝ) ≤ 4 * s := by nlinarith
      exact_mod_cast this
    set c0 := cvec X H z 0
    set c1 := cvec X H z 1
    have hc0 : ‖c0‖ ≤ 2 * gramK * ‖z‖ := cvec_le hK hinv z 0
    have hc1 : ‖c1‖ ≤ 2 * gramK * ‖z‖ := cvec_le hK hinv z 1
    set α : ℂ := c0 + (((s * x - X) / H : ℝ) : ℂ) * c1
    set β : ℂ := ((x / H : ℝ) : ℂ) * c1
    have hterm : ∀ m ∈ Ico s e, D.b m * recover 2 X H z (m * x) =
        ((Real.log X / H : ℝ) : ℂ) * (D.b m * (α + β * ((m : ℂ) - s))) := by
      intro m _
      rw [recover_affine]
      simp only [α, β]
      push_cast
      field_simp
      ring
    rw [sum_congr rfl hterm, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlog]
    have hA := affine_sum hb hCb hε hs1 hse.le he4 α β
    have hcoord0 : 0 ≤ (s * x - X) / H := div_nonneg (by rw [div_le_iff₀ hx0] at hs_ge; linarith) hH.le
    have hcoord1 : (s * x - X) / H ≤ 1 := by
      rw [div_le_one hH]
      rw [lt_div_iff₀ hx0] at hs_lt
      linarith
    have hα : ‖α‖ ≤ ‖c0‖ + ‖c1‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoord0]
      have := norm_nonneg c1
      nlinarith
    have hβ : ‖β‖ = x / H * ‖c1‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hes : ((e - s : ℕ) : ℝ) ≤ H / x + 1 := by
      rw [Nat.cast_sub hse.le]
      have : (X + H) / x - X / x = H / x := by ring
      linarith
    have hes0 : (0 : ℝ) ≤ ((e - s : ℕ) : ℝ) := Nat.cast_nonneg _
    have hfirst : ‖α‖ + ‖β‖ * ((e - s : ℕ) : ℝ) ≤ 2 * gramK * ‖z‖ * (3 + x / H) := by
      rw [hβ]
      have h1 : x / H * ‖c1‖ * ((e - s : ℕ) : ℝ) ≤ x / H * (2 * gramK * ‖z‖) * (H / x + 1) := by
        gcongr
      have h2 : x / H * (2 * gramK * ‖z‖) * (H / x + 1) = 2 * gramK * ‖z‖ * (1 + x / H) := by
        field_simp
      nlinarith
    have he12 : 4 * (e : ℝ) ≤ 12 * X := by
      have : (X + H) / x ≤ 2 * X := by
        rw [div_le_iff₀ hx0]
        nlinarith
      linarith
    have hsecond : 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ) ≤
        3 * Cb * (12 * X) ^ ε * √(H / x + 1) := by
      have h1 : (4 * (e : ℝ)) ^ ε ≤ (12 * X) ^ ε := rpow_le_rpow (by positivity) he12 hε
      have h2 : √((e - s : ℕ) : ℝ) ≤ √(H / x + 1) := Real.sqrt_le_sqrt hes
      have : 0 ≤ 3 * Cb := by positivity
      calc 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ) ≤ 3 * Cb * (12 * X) ^ ε * √((e - s : ℕ) : ℝ) := by
            gcongr
        _ ≤ 3 * Cb * (12 * X) ^ ε * √(H / x + 1) := by gcongr
    have hB0 : 0 ≤ 3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ) := by positivity
    calc Real.log X / H * ‖∑ m ∈ Ico s e, D.b m * (α + β * ((m : ℂ) - s))‖
        ≤ Real.log X / H * ((‖α‖ + ‖β‖ * ((e - s : ℕ) : ℝ)) *
            (3 * Cb * (4 * (e : ℝ)) ^ ε * √((e - s : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hA hlog
      _ ≤ Real.log X / H * ((2 * gramK * ‖z‖ * (3 + x / H)) *
            (3 * Cb * (12 * X) ^ ε * √(H / x + 1))) := by
          gcongr
      _ = _ := by ring
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact hRHS

end Data

end Selberg.Interpolation
