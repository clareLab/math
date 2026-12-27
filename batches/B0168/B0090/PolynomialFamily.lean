module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Defs

@[expose] public section

namespace B0090

open Module Polynomial

variable {K : Type*} [Field K]
variable {V Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]

def IsPolynomialFamily (L : ℕ → V →ₗ[K] Z) : Prop :=
  ∀ (x : V) (φ : Module.Dual K Z), ∃ P : K[X], ∀ n : ℕ, φ (L n x) = P.eval (n : K)

theorem isPolynomialFamily_of_quadratic {L : ℕ → V →ₗ[K] Z}
    (h : ∀ x, ∃ a b c : Z, ∀ n : ℕ, L n x = a + (n : K) • b + (n : K) ^ 2 • c) :
    IsPolynomialFamily L := by
  intro x φ
  obtain ⟨a, b, c, h⟩ := h x
  refine ⟨C (φ a) + C (φ b) * X + C (φ c) * X ^ 2, fun n => ?_⟩
  rw [h n]
  simp only [map_add, map_smul, smul_eq_mul, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem isPolynomialFamily_const (L : V →ₗ[K] Z) : IsPolynomialFamily fun _ : ℕ => L :=
  isPolynomialFamily_of_quadratic fun x => ⟨L x, 0, 0, fun n => by simp⟩

theorem IsPolynomialFamily.comp_right {V' : Type*} [AddCommGroup V'] [Module K V']
    {L : ℕ → V →ₗ[K] Z} (hL : IsPolynomialFamily L) (G : V' →ₗ[K] V) :
    IsPolynomialFamily fun n => (L n).comp G :=
  fun x φ => hL (G x) φ

theorem IsPolynomialFamily.pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → ℕ → V →ₗ[K] Z} (hL : ∀ j, IsPolynomialFamily (L j)) :
    IsPolynomialFamily fun n => LinearMap.pi fun j => L j n := by
  intro x φ
  choose P hP using fun j => hL j x (φ.comp (LinearMap.single K (fun _ : ι => Z) j))
  refine ⟨∑ j, P j, fun n => ?_⟩
  have hsum : (LinearMap.pi fun j => L j n) x = ∑ j, Pi.single j (L j n x) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum, map_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => hP j n

theorem IsPolynomialFamily.finite_setOf_not_surjective [CharZero K] [FiniteDimensional K Z]
    {L : ℕ → V →ₗ[K] Z} (hL : IsPolynomialFamily L) {n₀ : ℕ}
    (h₀ : Function.Surjective (L n₀)) : {n : ℕ | ¬ Function.Surjective (L n)}.Finite := by
  classical
  obtain ⟨G, hG⟩ := (L n₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 h₀)
  let b := Module.finBasis K Z
  have hE : ∀ i j, ∃ P : K[X], ∀ n : ℕ,
      LinearMap.toMatrix b b ((L n).comp G) i j = P.eval (n : K) := by
    intro i j
    obtain ⟨P, hP⟩ := hL (G (b j)) (b.coord i)
    exact ⟨P, fun n => by
      rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, ← Basis.coord_apply]
      exact hP n⟩
  choose P hP using hE
  have hD : ∀ n : ℕ, (Matrix.of P).det.eval (n : K) = LinearMap.det ((L n).comp G) := by
    intro n
    have h := RingHom.map_det (evalRingHom (n : K)) (Matrix.of P)
    rw [coe_evalRingHom] at h
    rw [h, ← LinearMap.det_toMatrix b]
    congr 1
    ext i j
    rw [hP]
    simp
  have hne : (Matrix.of P).det ≠ 0 := by
    intro h
    have h' := hD n₀
    rw [h, eval_zero, hG, LinearMap.det_id] at h'
    exact zero_ne_one h'
  refine ((finite_setOfPred_isRoot hne).preimage
    (fun _ _ _ _ h => Nat.cast_injective h)).subset fun n hn => ?_
  show (Matrix.of P).det.eval (n : K) = 0
  by_contra hD0
  apply hn
  have hdet : IsUnit (LinearMap.det ((L n).comp G)) := by
    rw [← hD n]
    exact Ne.isUnit hD0
  have hs := ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet)).2
  intro z
  obtain ⟨y, hy⟩ := hs z
  exact ⟨G y, hy⟩

end B0090
