module

public import B0199.Moment.Means.MajorantBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Filter Topology

theorem le_mul_one_add {C b e u v w : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) (hu : u ≤ C) (hv : v ≤ C)
    (hw : w ≤ C) : u + v * b + w * e ≤ C * (1 + b + e) := by
  nlinarith [mul_le_mul_of_nonneg_right hv hb, mul_le_mul_of_nonneg_right hw he]

theorem exp_mul_exp_le {x y z : ℝ} (hx : 0 < x) (h : Real.log x + y ≤ z) :
    x * Real.exp y ≤ Real.exp z := by
  calc x * Real.exp y = Real.exp (Real.log x + y) := by rw [Real.exp_add, Real.exp_log hx]
    _ ≤ Real.exp z := Real.exp_le_exp.mpr h

theorem exp_half_form {y : ℝ} : Real.exp (-y + -Real.log 2) = Real.exp (-y) / 2 := by
  rw [Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
  ring

theorem eventually_le_exp_rpow {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (C : ℝ) :
    ∀ᶠ b : ℝ in atTop, C * (1 + b + Real.exp (b ^ α)) ≤ Real.exp (b ^ β) := by
  have h1 := (isLittleO_log_rpow_atTop hα).bound one_pos
  have h2 := (tendsto_rpow_atTop (sub_pos.mpr hαβ)).eventually_ge_atTop 2
  have h3 := (tendsto_rpow_atTop hα).eventually_ge_atTop (Real.log (3 * |C| + 1))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with b hb1 hb2 hb3 hb
  have hb0 : 0 < b := by linarith
  have hαn : 0 ≤ b ^ α := Real.rpow_nonneg hb0.le _
  have hlog : Real.log b ≤ b ^ α := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg hb),
      abs_of_nonneg hαn] at hb1
    exact hb1
  have hbexp : b ≤ Real.exp (b ^ α) := by
    calc b = Real.exp (Real.log b) := (Real.exp_log hb0).symm
      _ ≤ Real.exp (b ^ α) := Real.exp_le_exp.mpr hlog
  have hone : 1 ≤ Real.exp (b ^ α) := Real.one_le_exp hαn
  have hsplit : b ^ β = b ^ α * b ^ (β - α) := by
    rw [← Real.rpow_add hb0]
    congr 1
    ring
  have hβ : b ^ α + Real.log (3 * |C| + 1) ≤ b ^ β := by
    have := mul_le_mul_of_nonneg_left hb2 hαn
    rw [hsplit]
    linarith
  have hexp : (3 * |C| + 1) * Real.exp (b ^ α) ≤ Real.exp (b ^ β) := by
    calc (3 * |C| + 1) * Real.exp (b ^ α) = Real.exp (Real.log (3 * |C| + 1) + b ^ α) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]
      _ ≤ Real.exp (b ^ β) := Real.exp_le_exp.mpr (by linarith)
  have hC := abs_nonneg C
  calc C * (1 + b + Real.exp (b ^ α)) ≤ |C| * (1 + b + Real.exp (b ^ α)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (3 * Real.exp (b ^ α)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ (3 * |C| + 1) * Real.exp (b ^ α) := by nlinarith [Real.exp_pos (b ^ α)]
    _ ≤ Real.exp (b ^ β) := hexp

theorem base_term_le {N α A e e' C b : ℝ} (hN : 0 < N) (hA : Real.exp e' ≤ A) (hαA : A ≤ α)
    (hC : |Real.log N| ≤ C) (hC1 : 1 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hx : C * (1 + b + e) ≤ e') : N / α ≤ Real.exp (-e) := by
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hαpos : 0 < α := lt_of_lt_of_le hApos hαA
  have hkey : Real.log N + -e' ≤ -e := by
    have h1 := le_mul_one_add (C := C) (b := b) (e := e) (u := |Real.log N|) (v := 0) (w := 1)
      hb he hC (by linarith) hC1
    linarith [le_abs_self (Real.log N)]
  have h1 := exp_mul_exp_le hN hkey
  rw [div_le_iff₀ hαpos]
  calc N = N * Real.exp (-e') * Real.exp e' := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp (-e) * A := mul_le_mul h1 hA (Real.exp_pos _).le (Real.exp_pos _).le
    _ ≤ Real.exp (-e) * α := mul_le_mul_of_nonneg_left hαA (Real.exp_pos _).le

theorem first_term_le {K₀ A B b e e' C : ℝ} (n : ℕ) (hK₀ : 0 < K₀) (hb1 : 1 ≤ b) (he : 0 ≤ e)
    (hB1 : 1 ≤ B) (hlogB : Real.log B ≤ Real.exp (b ^ (0.9 : ℝ))) (hA : Real.exp e' ≤ A)
    (hC1 : 1 ≤ C) (hCn : (n : ℝ) ≤ C) (hCl : |Real.log (2 * K₀ * 2 ^ n)| ≤ C)
    (hx : 2 * C * (1 + b + e) ≤ e') :
    K₀ * ((1 + Real.log B) ^ n / Real.sqrt A) ≤ Real.exp (-e) / 2 := by
  have hb0 : 0 ≤ b := by linarith
  have r90 : b ^ (0.9 : ℝ) ≤ b := by
    calc b ^ (0.9 : ℝ) ≤ b ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
      _ = b := Real.rpow_one b
  have hlog0 : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
  have he90 : 1 ≤ Real.exp (b ^ (0.9 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg hb0 _)
  have hp1 : (1 + Real.log B) ^ n ≤ 2 ^ n * Real.exp (n * b) := by
    calc (1 + Real.log B) ^ n ≤ (2 * Real.exp (b ^ (0.9 : ℝ))) ^ n :=
          pow_le_pow_left₀ hlog0 (by linarith) n
      _ = 2 ^ n * Real.exp (n * b ^ (0.9 : ℝ)) := by rw [mul_pow, Real.exp_nat_mul]
      _ ≤ 2 ^ n * Real.exp (n * b) := by
          gcongr
  have hApos : 0 < A := lt_of_lt_of_le (Real.exp_pos _) hA
  have hsq : Real.exp (e' / 2) ≤ Real.sqrt A := by
    rw [Real.exp_half]
    exact Real.sqrt_le_sqrt hA
  have hkey : Real.log (K₀ * 2 ^ n) + (n * b + -(e' / 2)) ≤ -e + -Real.log 2 := by
    have h1 := le_mul_one_add (C := C) (b := b) (e := e) (u := |Real.log (2 * K₀ * 2 ^ n)|)
      (v := n) (w := 1) hb0 he hCl hCn hC1
    have e2 : Real.log (2 * K₀ * 2 ^ n) = Real.log 2 + Real.log (K₀ * 2 ^ n) := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    linarith [le_abs_self (Real.log (2 * K₀ * 2 ^ n))]
  have h2 := exp_mul_exp_le (show 0 < K₀ * 2 ^ n by positivity) hkey
  calc K₀ * ((1 + Real.log B) ^ n / Real.sqrt A)
      ≤ K₀ * (2 ^ n * Real.exp (n * b) / Real.exp (e' / 2)) := by
        gcongr
    _ = K₀ * 2 ^ n * Real.exp (n * b + -(e' / 2)) := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp
    _ ≤ Real.exp (-e + -Real.log 2) := h2
    _ = Real.exp (-e) / 2 := exp_half_form

theorem second_term_le {K₀ A B Δ M c' cb b e e₁ e₂ C : ℝ} (hK₀ : 0 < K₀) (hΔA : 0 < Δ * A)
    (hB : 0 < B) (hM0 : 0 ≤ M) (hb : 0 ≤ b) (he₁ : 0 ≤ e₁) (he : e ≤ e₁)
    (hlogΔA : Real.log (Δ * A) ≤ c' + (cb + 1) * e₁) (hlogB : e₂ ≤ Real.log B)
    (hCu : |Real.log (2 * K₀)| + |M * c'| ≤ C) (hCw : M * (cb + 1) + 1 ≤ C)
    (hy : 4 * C * (1 + b + e₁) ≤ e₂) :
    K₀ * ((Δ * A) ^ M / B ^ (1 / 4 : ℝ)) ≤ Real.exp (-e) / 2 := by
  have hkey : Real.log K₀ + (Real.log (Δ * A) * M - Real.log B * (1 / 4)) ≤
      -e + -Real.log 2 := by
    have hv : (0 : ℝ) ≤ C := by
      have := abs_nonneg (Real.log (2 * K₀))
      have := abs_nonneg (M * c')
      linarith
    have h1 := le_mul_one_add (C := C) (b := b) (e := e₁)
      (u := |Real.log (2 * K₀)| + |M * c'|) (v := 0) (w := M * (cb + 1) + 1) hb he₁ hCu hv hCw
    have h3 : Real.log (Δ * A) * M ≤ M * c' + M * (cb + 1) * e₁ := by
      calc Real.log (Δ * A) * M ≤ (c' + (cb + 1) * e₁) * M :=
            mul_le_mul_of_nonneg_right hlogΔA hM0
        _ = M * c' + M * (cb + 1) * e₁ := by ring
    have e2 : Real.log (2 * K₀) = Real.log 2 + Real.log K₀ := Real.log_mul (by norm_num) hK₀.ne'
    have h4 : M * (cb + 1) * e₁ + e₁ = (M * (cb + 1) + 1) * e₁ := by ring
    linarith [le_abs_self (Real.log (2 * K₀)), le_abs_self (M * c')]
  have h2 := exp_mul_exp_le hK₀ hkey
  calc K₀ * ((Δ * A) ^ M / B ^ (1 / 4 : ℝ))
      = K₀ * Real.exp (Real.log (Δ * A) * M - Real.log B * (1 / 4)) := by
        rw [Real.rpow_def_of_pos hΔA, Real.rpow_def_of_pos hB, Real.exp_sub]
    _ ≤ Real.exp (-e + -Real.log 2) := h2
    _ = Real.exp (-e) / 2 := exp_half_form

theorem rectangle_term_le {K₀ A B Δ α β : ℝ} (n : ℕ) (C₀ : ℝ) (hK₀ : 0 < K₀) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (hΔ : 0 < Δ) (hα : A ≤ α) (hβ : B ≤ β) {e₁ e₂ : ℝ}
    (h₁ : K₀ * ((1 + Real.log B) ^ n / Real.sqrt A) ≤ e₁)
    (h₂ : K₀ * ((Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) ≤ e₂) :
    rectangleBound K₀ A B Δ n C₀ / (α * β) ≤ e₁ + e₂ := by
  unfold rectangleBound
  have hAB : 0 < A * B := by positivity
  have hαβ : A * B ≤ α * β := mul_le_mul hα hβ (by linarith) (by linarith)
  have hnn : 0 ≤ K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
      (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ)) := by
    have hlog : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB]
    refine mul_nonneg hK₀.le (add_nonneg ?_ ?_)
    · exact div_nonneg (pow_nonneg hlog n) (Real.sqrt_nonneg A)
    · exact div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by linarith) _)
  rw [div_le_iff₀ (by nlinarith)]
  calc K₀ * A * B * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))
      = (A * B) * (K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))) := by ring
    _ ≤ (α * β) * (K₀ * ((1 + Real.log B) ^ n / Real.sqrt A +
        (Δ * A) ^ (20 * (n + 1 : ℝ) * (1 + C₀)) / B ^ (1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_right hαβ hnn
    _ ≤ (e₁ + e₂) * (α * β) := by
        rw [mul_comm (α * β)]
        refine mul_le_mul_of_nonneg_right ?_ (by nlinarith)
        rw [mul_add]
        exact add_le_add h₁ h₂

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem prefix_level_lt {fr : Shape D d m} {ℓ : fr.StrictLabel 2} (hfirst : fr.IsFirstEligible ℓ)
    (hb : 1 ≤ Real.log (Real.log fr.H)) (i : Fin (m - 2)) :
    cellLevel fr.H (fr.prefixRecords i).1 < Real.log (Real.log fr.H) ^ (0.45 : ℝ) := by
  obtain ⟨hP, -, -⟩ := firstEligible_levels hfirst
  set b := Real.log (Real.log fr.H) with hbdef
  have r3545 : b ^ (0.35 : ℝ) ≤ b ^ (0.45 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hb (by norm_num)
  set δ := (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr r3545) (Nat.cast_nonneg _)
  have hm : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by exact_mod_cast Fin.pos i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast i.isLt
  have e1 : ((m - 2 : ℕ) : ℝ) * δ = b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ) := by
    rw [hδ]
    field_simp
  have h2 : (((i : ℕ) : ℝ) + 1) * δ ≤ ((m - 2 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right hi hδ0
  linarith [(hP i).2]

end B0199.Moment.Means
