module

public import B0072.Statements.Main
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.Products

@[expose] public section

noncomputable section

namespace B0072

open Complex
open scoped ComplexConjugate

def GammaFactor.toArchimedean (G : GammaFactor) : Selberg.Archimedean where
  Q := G.Q
  hQ := G.Q_pos
  r := G.r
  weight := G.lambda
  shift := G.mu
  hw := G.lambda_pos
  hs := G.mu_re_nonneg
  root := G.omega
  hr := G.norm_omega

def GammaFactor.ofArchimedean (A : Selberg.Archimedean) : GammaFactor where
  Q := A.Q
  r := A.r
  lambda := A.weight
  mu := A.shift
  omega := A.root
  Q_pos := A.hQ
  lambda_pos := A.hw
  mu_re_nonneg := A.hs
  norm_omega := A.hr

def GammaFactor.degree (G : GammaFactor) : ℝ :=
  2 * ∑ j, G.lambda j

theorem GammaFactor.degree_toArchimedean (G : GammaFactor) :
    G.toArchimedean.degree = G.degree :=
  rfl

theorem ne_one_of_re_ne {s : ℂ} (h : s.re ≠ 1) : s ≠ 1 := fun e => h (by rw [e, one_re])

theorem ne_one_of_im_ne {s : ℂ} (h : s.im ≠ 0) : s ≠ 1 := fun e => h (by rw [e, one_im])

theorem re_one_sub_conj_pos {s : ℂ} (h : s.re < 1) : 0 < (1 - conj s).re := by
  simp
  linarith

theorem one_sub_conj_ne_one {s : ℂ} (h : 0 < s.re) : 1 - conj s ≠ 1 := fun e => by
  have := congrArg re e
  simp at this
  linarith

theorem finiteOrder_iff (g : ℂ → ℂ) : FiniteOrder g ↔ Selberg.FiniteOrder g := by
  constructor
  · rintro ⟨C, d, h⟩
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), d, fun s => (h s).trans ?_⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rintro ⟨C, -, d, h⟩
    exact ⟨C, d, h⟩

theorem hasFunctionalEquation_iff (a : ArithmeticFunction ℂ) (G : GammaFactor) (m : ℕ)
    (g : ℂ → ℂ) :
    HasFunctionalEquation a G m g ↔ Selberg.Continuation a G.toArchimedean m g := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, (finiteOrder_iff g).mp h₂, h₃, h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁, (finiteOrder_iff g).mpr h₂, h₃, h₄⟩

theorem hasFunctionalEquation_of_continuation {a : ArithmeticFunction ℂ}
    {A : Selberg.Archimedean} {m : ℕ} {g : ℂ → ℂ} (h : Selberg.Continuation a A m g) :
    HasFunctionalEquation a (GammaFactor.ofArchimedean A) m g :=
  (hasFunctionalEquation_iff _ _ _ _).mpr h

theorem hasEulerProduct_iff (a : ArithmeticFunction ℂ) :
    HasEulerProduct a ↔ Selberg.GlobalEuler a := by
  constructor
  · rintro ⟨θ, C, b, hθ, hb, h⟩
    refine ⟨θ, max C 1, b, hθ, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp j hj => (hb p j hp hj).trans ?_, h⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · rintro ⟨θ, C, b, hθ, -, hb, h⟩
    exact ⟨θ, C, b, hθ, fun p j hp hj => hb p hp j hj, h⟩

theorem selbergClass_iff (a : ArithmeticFunction ℂ) :
    SelbergClass a ↔ Selberg.SelbergClass a := by
  constructor
  · rintro ⟨h₁, h₂, h₃, G, m, g, h₄⟩
    exact ⟨h₁, h₂, (hasEulerProduct_iff a).mp h₃, G.toArchimedean, m, g,
      (hasFunctionalEquation_iff a G m g).mp h₄⟩
  · rintro ⟨h₁, h₂, h₃, A, m, g, h₄⟩
    exact ⟨h₁, h₂, (hasEulerProduct_iff a).mpr h₃, GammaFactor.ofArchimedean A, m, g,
      hasFunctionalEquation_of_continuation h₄⟩

theorem isPrimitive_iff (a : ArithmeticFunction ℂ) :
    IsPrimitive a ↔ Selberg.PrimitiveFunction a := by
  simp only [IsPrimitive, Selberg.PrimitiveFunction, selbergClass_iff]

theorem SelbergClass.member {a : ArithmeticFunction ℂ} (h : SelbergClass a) :
    Selberg.Member a :=
  (Selberg.member_iff_selbergClass a).mpr ((selbergClass_iff a).mp h)

theorem eq_mul_pow_of_lSeriesHasSum {a : ArithmeticFunction ℂ} {m n : ℕ} {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hgs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (g s / (s - 1) ^ m))
    (hhs : ∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n => a n) s (h s / (s - 1) ^ n)) :
    (fun z => g z * (z - 1) ^ n) = fun z => h z * (z - 1) ^ m := by
  apply Selberg.entire_identity (by fun_prop) (by fun_prop) (z := 2)
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with s hs
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne hs.ne')
  exact (div_eq_div_iff (pow_ne_zero m hn) (pow_ne_zero n hn)).mp
    ((hgs s hs).LSeries_eq.symm.trans (hhs s hs).LSeries_eq)

end B0072
