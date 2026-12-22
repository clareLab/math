module

public import B0056.Gowers.Cube

@[expose] public section

namespace B0056

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]

def boxCoeff (g : A × B → ℂ) (a : A) (b : B) : ℂ :=
  𝔼 z, mulDeriv ((0 : A), b) (mulDeriv (a, (0 : B)) g) z

def boxAvg (g : A × B → ℂ) : ℂ := 𝔼 a, 𝔼 b, boxCoeff g a b

def boxMeanSq (g : A × B → ℂ) : ℝ := 𝔼 a, 𝔼 b, ‖boxCoeff g a b‖ ^ 2

def verticalDerivative (g : A × B → ℂ) (y t : B) (x : A) : ℂ := g (x, y) * conj (g (x, y + t))

theorem boxCoeff_eq (g : A × B → ℂ) (a : A) (b : B) :
    boxCoeff g a b = 𝔼 x, 𝔼 y,
      g (x, y) * conj (g (x + a, y)) * conj (g (x, y + b)) * g (x + a, y + b) := by
  rw [boxCoeff, expect_prod_type]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => ?_
  simp only [mulDeriv, Prod.mk_add_mk, add_zero, map_mul, Complex.conj_conj]
  ring

theorem boxAvg_eq (g : A × B → ℂ) :
    boxAvg g = 𝔼 y, 𝔼 t,
      (𝔼 x, verticalDerivative g y t x) * conj (𝔼 x, verticalDerivative g y t x) := by
  simp only [boxAvg, boxCoeff_eq]
  rw [Finset.expect_comm]
  calc 𝔼 b, 𝔼 a, 𝔼 x, 𝔼 y,
        g (x, y) * conj (g (x + a, y)) * conj (g (x, y + b)) * g (x + a, y + b)
      = 𝔼 b, 𝔼 y, 𝔼 x, 𝔼 a,
        g (x, y) * conj (g (x + a, y)) * conj (g (x, y + b)) * g (x + a, y + b) :=
        Finset.expect_congr rfl fun b _ => expect_comm_three _
    _ = 𝔼 y, 𝔼 b, 𝔼 x, 𝔼 a,
        g (x, y) * conj (g (x + a, y)) * conj (g (x, y + b)) * g (x + a, y + b) :=
        Finset.expect_comm _ _ _
    _ = 𝔼 y, 𝔼 t,
        (𝔼 x, verticalDerivative g y t x) * conj (𝔼 x, verticalDerivative g y t x) := by
        refine Finset.expect_congr rfl fun y _ => Finset.expect_congr rfl fun b _ => ?_
        rw [Finset.expect_mul]
        refine Finset.expect_congr rfl fun x _ => ?_
        rw [conj_expect, Finset.mul_expect]
        refine Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun a => ?_)
        simp only [verticalDerivative, Equiv.coe_addLeft, map_mul, Complex.conj_conj]
        ring

theorem boxAvg_eq_ofReal (g : A × B → ℂ) :
    boxAvg g = ((𝔼 y, 𝔼 t, ‖𝔼 x, verticalDerivative g y t x‖ ^ 2 : ℝ) : ℂ) := by
  rw [boxAvg_eq]
  simp only [Complex.ofReal_expect, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

theorem boxAvg_eq_re (g : A × B → ℂ) : boxAvg g = ((boxAvg g).re : ℂ) := by
  rw [boxAvg_eq_ofReal, Complex.ofReal_re]

theorem re_boxAvg_nonneg (g : A × B → ℂ) : 0 ≤ (boxAvg g).re := by
  rw [boxAvg_eq_ofReal, Complex.ofReal_re]
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem exists_cut_ge_boxAvg [Nonempty A] [Nonempty B] (g : A × B → ℂ)
    (hg : ∀ z, ‖g z‖ ≤ 1) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      (boxAvg g).re ≤ ‖𝔼 z : A × B, g z * u z.1 * v z.2‖ := by
  set c : B → B → ℂ := fun y y' => 𝔼 x, g (x, y) * conj (g (x, y')) with hc
  have h1 : boxAvg g = 𝔼 y', 𝔼 x', 𝔼 y, 𝔼 x,
      g (x, y) * conj (g (x, y')) * (conj (g (x', y)) * g (x', y')) := by
    rw [boxAvg_eq]
    have h2 : ∀ y, 𝔼 t, (𝔼 x, verticalDerivative g y t x) *
        conj (𝔼 x, verticalDerivative g y t x) = 𝔼 y', c y y' * conj (c y y') := fun y =>
      Fintype.expect_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
    simp only [h2]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun y' _ => ?_
    have h3 : ∀ y, c y y' * conj (c y y') =
        𝔼 x', c y y' * (conj (g (x', y)) * g (x', y')) := by
      intro y
      rw [← Finset.mul_expect, hc, conj_expect]
      simp only [map_mul, Complex.conj_conj]
    simp only [h3]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x' _ => Finset.expect_congr rfl fun y _ => ?_
    simp only [hc, Finset.expect_mul]
  have hb : (boxAvg g).re ≤ ‖boxAvg g‖ := Complex.re_le_norm _
  rw [h1] at hb ⊢
  obtain ⟨y', hy'⟩ := exists_norm_expect_le
    (fun y' => 𝔼 x', 𝔼 y, 𝔼 x, g (x, y) * conj (g (x, y')) * (conj (g (x', y)) * g (x', y')))
  obtain ⟨x', hx'⟩ := exists_norm_expect_le
    (fun x' => 𝔼 y, 𝔼 x, g (x, y) * conj (g (x, y')) * (conj (g (x', y)) * g (x', y')))
  refine ⟨fun x => conj (g (x, y')), fun y => conj (g (x', y)) * g (x', y'),
    fun a => by rw [Complex.norm_conj]; exact hg _, fun b => ?_, ?_⟩
  · exact norm_mul_le_one (by rw [Complex.norm_conj]; exact hg _) (hg _)
  · refine hb.trans (hy'.trans (hx'.trans (le_of_eq ?_)))
    rw [expect_prod_type, Finset.expect_comm]

end

end B0056
