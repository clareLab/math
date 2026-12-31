module

public import B0198.Criteria.ResidualImage
public import B0198.Corollaries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists Polynomial WeierstrassCurve.Affine
open scoped Classical

def cubeRootCurve : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, -2⟩

instance : cubeRootCurve.IsElliptic := ⟨by
  rw [isUnit_iff_ne_zero]
  simp only [cubeRootCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num⟩

def cubeRootPolynomial : ℚ[X] := X ^ 3 - C 2

theorem cube_ne_two (b : ℚ) : b ^ 3 ≠ 2 := by
  intro hb
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := congrArg (padicValRat 2) hb
  rw [padicValRat.pow] at h1
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) one_lt_two
    simpa using this
  rw [h2] at h1
  push_cast at h1
  omega

theorem cubeRootPolynomial_irreducible : Irreducible cubeRootPolynomial :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three cube_ne_two

theorem cubeRootPolynomial_natDegree : cubeRootPolynomial.natDegree = 3 :=
  natDegree_X_pow_sub_C _

theorem cubeRootPolynomial_ne_zero : cubeRootPolynomial ≠ 0 :=
  cubeRootPolynomial_irreducible.ne_zero

theorem cubeRootPolynomial_separable : cubeRootPolynomial.Separable :=
  separable_X_pow_sub_C _ (by norm_num) (by norm_num)

theorem mem_rootSet_iff {K : Type} [Field K] [Algebra ℚ K] (r : K) :
    r ∈ cubeRootPolynomial.rootSet K ↔ r ^ 3 = 2 := by
  rw [mem_rootSet, and_iff_right cubeRootPolynomial_ne_zero]
  simp [cubeRootPolynomial, sub_eq_zero]

theorem card_rootSet_closed (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosed K] :
    Fintype.card (cubeRootPolynomial.rootSet K) = 3 := by
  rw [card_rootSet_eq_natDegree cubeRootPolynomial_separable (IsAlgClosed.splits _),
    cubeRootPolynomial_natDegree]

theorem card_rootSet_real : Fintype.card (cubeRootPolynomial.rootSet ℝ) = 1 := by
  have hc : ((2 : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ)) ^ 3 = 2 :=
    Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)
  refine Fintype.card_eq_one_iff.mpr ⟨⟨_, (mem_rootSet_iff _).mpr hc⟩, fun y => ?_⟩
  refine Subtype.ext ((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective ?_)
  rw [(mem_rootSet_iff _).mp y.2, hc]

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

theorem galActionHom_bijective_complex :
    Function.Bijective (Gal.galActionHom cubeRootPolynomial ℂ) :=
  Gal.galActionHom_bijective_of_prime_degree cubeRootPolynomial_irreducible
    (by rw [cubeRootPolynomial_natDegree]; exact Nat.prime_three)
    (by rw [card_rootSet_closed, card_rootSet_real])

section Closure

variable (L : Type) [Field L] [Algebra ℚ L]

theorem exists_galois_perm [IsAlgClosure ℚ L] (π : Equiv.Perm (cubeRootPolynomial.rootSet L)) :
    ∃ σ : Gal(L/ℚ), ∀ r : cubeRootPolynomial.rootSet L, σ r = π r := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
  have : Fact ((cubeRootPolynomial.map (algebraMap ℚ L)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hbij : Function.Bijective (Gal.galActionHom cubeRootPolynomial L) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨Gal.galActionHom_injective _ _, ?_⟩
    rw [Fintype.card_of_bijective galActionHom_bijective_complex, Fintype.card_perm,
      Fintype.card_perm, card_rootSet_closed, card_rootSet_closed]
  obtain ⟨τ, hτ⟩ := hbij.2 π
  obtain ⟨σ, hσ⟩ := Gal.restrict_surjective cubeRootPolynomial L τ
  refine ⟨σ, fun r => ?_⟩
  rw [← Gal.restrict_smul, hσ, ← hτ]
  rfl

theorem coefficients :
    (cubeRootCurve.baseChange L).a₁ = 0 ∧ (cubeRootCurve.baseChange L).a₂ = 0 ∧
    (cubeRootCurve.baseChange L).a₃ = 0 ∧ (cubeRootCurve.baseChange L).a₄ = 0 ∧
    (cubeRootCurve.baseChange L).a₆ = -2 := by
  simp [cubeRootCurve]

theorem ofNat_three_ne_zero : (3 : L) ≠ 0 := by
  have := (algebraMap ℚ L).injective.ne (show (3 : ℚ) ≠ 0 by norm_num)
  simpa using this

theorem ofNat_two_ne_zero : (2 : L) ≠ 0 := by
  have := (algebraMap ℚ L).injective.ne (show (2 : ℚ) ≠ 0 by norm_num)
  simpa using this

theorem nonsingular_root {r : L} (hr : r ^ 3 = 2) :
    (cubeRootCurve.baseChange L).toAffine.Nonsingular r 0 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := coefficients L
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact ofNat_two_ne_zero L (by rw [← hr]; ring)
  rw [nonsingular_iff, equation_iff, h1, h2, h3, h4, h6]
  refine ⟨by linear_combination -hr, Or.inl fun h => hr0 ?_⟩
  have h3r : (3 : L) * r ^ 2 = 0 := by linear_combination -h
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp h3r).resolve_left (ofNat_three_ne_zero L))

theorem cube_of_nonsingular {x : L}
    (h : (cubeRootCurve.baseChange L).toAffine.Nonsingular x 0) :
    x ^ 3 = 2 := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := coefficients L
  have e := h.1
  rw [equation_iff, h1, h2, h3, h4, h6] at e
  linear_combination -e

theorem mem_torsion_iff (P : geometricPoints L cubeRootCurve) :
    P ∈ torsion L cubeRootCurve 1 ↔ P = 0 ∨ ∃ x h, P = .some x 0 h := by
  change 2 ^ 1 • P = 0 ↔ _
  rw [pow_one, two_nsmul, add_eq_zero_iff_eq_neg]
  rcases P with _ | ⟨x, y, h⟩
  · exact iff_of_true rfl (Or.inl rfl)
  · obtain ⟨h1, -, h3, -, -⟩ := coefficients L
    rw [Point.neg_some]
    simp only [Point.some.injEq, true_and, reduceCtorEq, false_or]
    rw [negY, h1, h3]
    constructor
    · intro hy
      have hy0 : y = 0 := by
        have h2y : (2 : L) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.mp h2y).resolve_left (ofNat_two_ne_zero L)
      subst hy0
      exact ⟨x, h, rfl, rfl⟩
    · rintro ⟨x', h', e⟩
      rw [e.2]
      ring

def rootPoint (r : cubeRootPolynomial.rootSet L) : torsion L cubeRootCurve 1 :=
  ⟨.some r.1 0 (nonsingular_root L ((mem_rootSet_iff _).mp r.2)),
    (mem_torsion_iff L _).mpr (Or.inr ⟨_, _, rfl⟩)⟩

def abscissa : geometricPoints L cubeRootCurve → L
  | .zero => 0
  | .some x _ _ => x

theorem abscissa_mem (Q : {Q : torsion L cubeRootCurve 1 // Q ≠ 0}) :
    abscissa L Q.1.1 ∈ cubeRootPolynomial.rootSet L := by
  rcases (mem_torsion_iff L _).mp Q.1.2 with h | ⟨x, h, e⟩
  · exact absurd (Subtype.ext h) Q.2
  · rw [e, mem_rootSet_iff]
    exact cube_of_nonsingular L h

theorem rootPoint_abscissa (Q : {Q : torsion L cubeRootCurve 1 // Q ≠ 0}) :
    rootPoint L ⟨_, abscissa_mem L Q⟩ = Q.1 := by
  rcases (mem_torsion_iff L _).mp Q.1.2 with h | ⟨x, h, e⟩
  · exact absurd (Subtype.ext h) Q.2
  · refine Subtype.ext ?_
    change Point.some _ _ _ = Q.1.1
    simp only [e, abscissa]

def rootEquiv : cubeRootPolynomial.rootSet L ≃ {Q : torsion L cubeRootCurve 1 // Q ≠ 0} where
  toFun r := ⟨rootPoint L r, fun h => by
    have := congrArg Subtype.val h
    simp [rootPoint] at this⟩
  invFun Q := ⟨_, abscissa_mem L Q⟩
  left_inv r := rfl
  right_inv Q := Subtype.ext (rootPoint_abscissa L Q)

theorem residual_surjective [IsAlgClosure ℚ L]
    (f : torsion L cubeRootCurve 1 ≃+ torsion L cubeRootCurve 1) :
    ∃ σ : Gal(L/ℚ), ∀ P, torsionAction L cubeRootCurve 1 σ P = f P := by
  let g : {Q : torsion L cubeRootCurve 1 // Q ≠ 0} ≃
      {Q : torsion L cubeRootCurve 1 // Q ≠ 0} :=
    f.toEquiv.subtypeEquiv fun Q => by simp
  obtain ⟨σ, hσ⟩ := exists_galois_perm L ((rootEquiv L).trans (g.trans (rootEquiv L).symm))
  refine ⟨σ, fun P => ?_⟩
  by_cases hP : P = 0
  · rw [hP, map_zero, map_zero]
  · obtain ⟨r, hr⟩ := (rootEquiv L).surjective ⟨P, hP⟩
    have hPr : P = rootPoint L r := (congrArg Subtype.val hr).symm
    have key := hσ r
    have hfr : f (rootPoint L r) = rootPoint L (((rootEquiv L).trans
        (g.trans (rootEquiv L).symm)) r) := by
      have := congrArg Subtype.val ((rootEquiv L).apply_symm_apply (g (rootEquiv L r)))
      exact this.symm
    rw [hPr, hfr]
    refine Subtype.ext ?_
    change Point.map (W' := cubeRootCurve) σ.toAlgHom (Point.some _ _ _) = Point.some _ _ _
    rw [Point.map_some]
    simp only [Point.some.injEq, map_zero, and_true]
    exact key

end Closure

theorem cubeRootCurveRanks (hG : B0198.Statements.GeneratingClasses) :
    CubeRootCurve := by
  intro 𝒜 w hE L _ _ _ U hU
  obtain ⟨h1, h2, h3⟩ := residualSymmetricImage hG 𝒜 w hE ℚ L cubeRootCurve U hU
    (residual_surjective L)
  exact ⟨residual_surjective L, h1, h2, h3⟩

end B0198.Criteria
