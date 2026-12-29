module

public import B0182.Stability.Constant
public import B0182.HostKra.Continuity

@[expose] public section

namespace B0182

open Finset B0057
open scoped BigOperators ComplexConjugate

noncomputable def unitPart (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem norm_unitPart (z : ℂ) : ‖unitPart z‖ = 1 := by
  unfold unitPart
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 hz)]

theorem norm_sub_unitPart {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z - unitPart z‖ = 1 - ‖z‖ := by
  unfold unitPart
  split_ifs with h0
  · rw [h0, zero_sub, norm_neg, norm_one, norm_zero, sub_zero]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    have e : z - z / (‖z‖ : ℂ) = z / (‖z‖ : ℂ) * ((‖z‖ : ℂ) - 1) := by
      field_simp
    rw [e, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 h0), one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]

variable {V : Type*} [AddCommGroup V] [Fintype V]

omit [Fintype V] in
theorem norm_cubeProduct_le_norm {s : ℕ} {u : V → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) (x : V)
    (h : Fin s → V) : ‖B0057.cubeProduct (fun _ => u) x h‖ ≤ ‖u x‖ := by
  classical
  unfold B0057.cubeProduct
  rw [← Finset.mul_prod_erase univ _ (mem_univ (fun _ => false))]
  have h0 : conjPow #{i | (fun _ : Fin s => false) i} (u (x + cubeSum (fun _ => false) h)) =
      u x := by
    simp [cubeSum, conjPow_zero]
  rw [h0, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) (norm_prod_le_one _ _ fun ω _ => ?_)
  rw [norm_conjPow]
  exact hu _

theorem re_gowersAvg_le_expect_norm (s : ℕ) {u : V → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) :
    (gowersAvg s u).re ≤ 𝔼 x, ‖u x‖ := by
  have h1 : ∀ x, ‖𝔼 h : Fin s → V, B0057.cubeProduct (fun _ => u) x h‖ ≤
      ‖u x‖ := fun x =>
    norm_expect_le.trans ((expect_le_expect fun h _ => norm_cubeProduct_le_norm hu x h).trans
      (Fintype.expect_const _).le)
  calc (gowersAvg s u).re ≤ ‖gowersAvg s u‖ := Complex.re_le_norm _
    _ = ‖𝔼 x, 𝔼 h : Fin s → V, B0057.cubeProduct (fun _ => u) x h‖ := rfl
    _ ≤ 𝔼 x, ‖𝔼 h : Fin s → V, B0057.cubeProduct (fun _ => u) x h‖ := norm_expect_le
    _ ≤ 𝔼 x, ‖u x‖ := expect_le_expect fun x _ => h1 x

theorem norm_gowersAvg_sub_le (s : ℕ) {u v : V → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1)
    (hv : ∀ x, ‖v x‖ ≤ 1) :
    ‖gowersAvg s u - gowersAvg s v‖ ≤ 2 ^ s * 𝔼 x, ‖u x - v x‖ := by
  unfold gowersAvg gowersInner
  rw [← expect_sub_distrib]
  refine norm_expect_le.trans ?_
  have hpt : ∀ (x : V) (h : Fin s → V),
      ‖B0057.cubeProduct (fun _ => u) x h -
        B0057.cubeProduct (fun _ => v) x h‖ ≤
      ∑ ω : Fin s → Bool, ‖u (x + cubeSum ω h) - v (x + cubeSum ω h)‖ := fun x h => by
    unfold B0057.cubeProduct
    refine (norm_prod_sub_prod_le_sum _ _ _ (fun ω _ => ?_) fun ω _ => ?_).trans
      (sum_le_sum fun ω _ => ?_)
    · rw [norm_conjPow]
      exact hu _
    · rw [norm_conjPow]
      exact hv _
    · dsimp only
      unfold conjPow
      rw [iterate_conj_sub, iterate_conj_norm]
  calc 𝔼 x, ‖𝔼 h, B0057.cubeProduct (fun _ => u) x h -
        𝔼 h, B0057.cubeProduct (fun _ => v) x h‖
      ≤ 𝔼 x, 𝔼 h : Fin s → V, ∑ ω : Fin s → Bool,
          ‖u (x + cubeSum ω h) - v (x + cubeSum ω h)‖ := by
        refine expect_le_expect fun x _ => ?_
        rw [← expect_sub_distrib]
        exact norm_expect_le.trans (expect_le_expect fun h _ => hpt x h)
    _ = ∑ ω : Fin s → Bool, 𝔼 h : Fin s → V, 𝔼 x,
          ‖u (x + cubeSum ω h) - v (x + cubeSum ω h)‖ := by
        simp_rw [expect_sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        rw [Finset.expect_comm]
    _ = ∑ _ω : Fin s → Bool, 𝔼 x, ‖u x - v x‖ := by
        refine sum_congr rfl fun ω _ => ?_
        rw [expect_congr rfl fun h _ =>
          expect_add_right (fun x => ‖u x - v x‖) (cubeSum ω h), Fintype.expect_const]
    _ = 2 ^ s * 𝔼 x, ‖u x - v x‖ := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem exists_unit_approx {s : ℕ} {u : V → ℂ} (hu : ∀ x, ‖u x‖ ≤ 1) {δ : ℝ}
    (hA : 1 - δ ≤ (gowersAvg s u).re) :
    ∃ v : V → ℂ, (∀ x, ‖v x‖ = 1) ∧ 𝔼 x, ‖u x - v x‖ ≤ δ ∧
      1 - (1 + 2 ^ s) * δ ≤ (gowersAvg s v).re := by
  refine ⟨fun x => unitPart (u x), fun x => norm_unitPart _, ?_, ?_⟩
  · have hle := re_gowersAvg_le_expect_norm s hu
    calc 𝔼 x, ‖u x - unitPart (u x)‖ = 𝔼 x, (1 - ‖u x‖) :=
          expect_congr rfl fun x _ => norm_sub_unitPart (hu x)
      _ = 1 - 𝔼 x, ‖u x‖ := by rw [expect_sub_distrib, Fintype.expect_const]
      _ ≤ δ := by linarith
  · have hE : 𝔼 x, ‖u x - unitPart (u x)‖ ≤ δ := by
      have hle := re_gowersAvg_le_expect_norm s hu
      calc 𝔼 x, ‖u x - unitPart (u x)‖ = 𝔼 x, (1 - ‖u x‖) :=
            expect_congr rfl fun x _ => norm_sub_unitPart (hu x)
        _ = 1 - 𝔼 x, ‖u x‖ := by rw [expect_sub_distrib, Fintype.expect_const]
        _ ≤ δ := by linarith
    have hd := norm_gowersAvg_sub_le s hu (v := fun x => unitPart (u x))
      fun x => (norm_unitPart _).le
    have hre := (Complex.abs_re_le_norm (gowersAvg s u - gowersAvg s fun x => unitPart (u x)))
    rw [Complex.sub_re] at hre
    have h2 : (2 : ℝ) ^ s * 𝔼 x, ‖u x - unitPart (u x)‖ ≤ 2 ^ s * δ :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h3 := (le_abs_self _).trans hre
    nlinarith

end B0182
