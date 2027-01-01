module

public import B0199.Galois.TensorD
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Polynomial

variable (p : ℕ) [Fact p.Prime] {m : ℕ}

def tensorMapAlgHom : Module.End ℚ_[p] (SpaceP p m) →ₐ[ℚ_[p]]
    Module.End ℚ_[p] (SpaceP p (m * (p - 1))) where
  toFun := tensorMap p
  map_one' := tensorMap_one p
  map_mul' := tensorMap_mul p
  map_zero' := by
    have h := tensorMap_smul p (0 : ℚ_[p]) (1 : Module.End ℚ_[p] (SpaceP p m))
    rwa [zero_smul, zero_smul] at h
  map_add' := tensorMap_add p
  commutes' c := by
    change tensorMap p (c • 1) = c • 1
    rw [tensorMap_smul, tensorMap_one]

theorem pow_apply_of_apply_eq {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    {B Y : Module.End ℚ_[p] V} (hBY : B * Y = Y * B) {x : V} (h : B x = Y x) (j : ℕ) :
    (B ^ j) x = (Y ^ j) x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    have hc : B * Y ^ j = Y ^ j * B := ((Commute.pow_right hBY j))
    rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, h, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← pow_succ, ← pow_succ']

theorem aeval_apply_of_apply_eq {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    {B Y : Module.End ℚ_[p] V} (hBY : B * Y = Y * B) {x : V} (h : B x = Y x) (q : ℚ_[p][X]) :
    aeval B q x = aeval Y q x := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, pow_apply_of_apply_eq p hBY h]

theorem isCoprime_comp_cyclotomic (f : ℤ[X]) (hf : f.map (Int.castRingHom ℂ) ≠ 0) (N : ℝ)
    (hN : N ≠ 1) (hroots : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt N)
    (k : ℕ) : IsCoprime ((f.map (Int.castRingHom ℚ)).comp (X ^ k)) (cyclotomic p ℚ) := by
  have hp := (Fact.out : p.Prime)
  rw [isCoprime_comm,
    (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd]
  intro hdvd
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hroot : (cyclotomic p ℂ).IsRoot ζ := hζ.isRoot_cyclotomic hp.pos
  have hdvd' := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
  rw [map_cyclotomic] at hdvd'
  have h0 : ((f.map (Int.castRingHom ℚ)).comp (X ^ k)).map (algebraMap ℚ ℂ) |>.IsRoot ζ :=
    Polynomial.IsRoot.dvd hroot hdvd'
  rw [Polynomial.map_comp, Polynomial.map_map] at h0
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp, Polynomial.IsRoot, eval_comp] at h0
  simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X] at h0
  have hmem : ζ ^ k ∈ (f.map (Int.castRingHom ℂ)).roots := by
    rw [mem_roots hf]
    exact h0
  have hn := hroots _ hmem
  rw [norm_pow, hζ.norm'_eq_one hp.ne_zero, one_pow] at hn
  have hN0 : 0 ≤ N := by
    by_contra hneg
    rw [Real.sqrt_eq_zero'.mpr (le_of_lt (lt_of_not_ge hneg))] at hn
    exact one_ne_zero hn
  have := congrArg (· ^ 2) hn
  simp only [one_pow, Real.sq_sqrt hN0] at this
  exact hN this.symm

theorem eq_zero_of_tensorMap_eq_zetaOp_pow (A : Module.End ℚ_[p] (SpaceP p m)) (f : ℤ[X])
    (hA : LinearMap.charpoly A = f.map (Int.castRingHom ℚ_[p])) (N : ℝ) (hN : N ≠ 1)
    (hroots : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt N) (k : ℕ)
    (x : SpaceP p (m * (p - 1))) (hx : tensorMap p A x = (zetaOp p m ^ k) x) : x = 0 := by
  have hf : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro h0
    have hf0 : f = 0 := (Polynomial.map_eq_zero_iff (Int.cast_injective (α := ℂ))).mp h0
    have := (LinearMap.charpoly_monic A).ne_zero
    rw [hA, hf0, Polynomial.map_zero] at this
    exact this rfl
  have hcop := isCoprime_comp_cyclotomic p f hf N hN hroots k
  have hcop' := hcop.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
  simp only [coe_mapRingHom, map_cyclotomic, Polynomial.map_comp, Polynomial.map_map,
    Polynomial.map_pow, Polynomial.map_X] at hcop'
  have hcomp : (algebraMap ℚ ℚ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ_[p] :=
    RingHom.ext_int _ _
  rw [hcomp] at hcop'
  obtain ⟨a, b, hab⟩ := hcop'
  have hcomm : tensorMap p A * zetaOp p m ^ k = zetaOp p m ^ k * tensorMap p A := by
    refine LinearMap.ext fun y => ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    exact (pow_intertwine p (fun y => (zetaOp_tensorMap p A y).symm) k y)
  have hzero : aeval (zetaOp p m ^ k) (f.map (Int.castRingHom ℚ_[p])) x = 0 := by
    rw [← aeval_apply_of_apply_eq p hcomm hx, ← hA]
    change aeval (tensorMapAlgHom p A) (LinearMap.charpoly A) x = 0
    rw [aeval_algHom_apply, LinearMap.aeval_self_charpoly, map_zero, LinearMap.zero_apply]
  have hZ := aeval_zetaOp_cyclotomic p (m := m)
  have h1 := congrArg (fun q => aeval (zetaOp p m) q x) hab
  simp only [map_add, map_mul, hZ, mul_zero, add_zero, map_one, one_apply_eq_self] at h1
  rw [mul_apply_eq_comp, aeval_comp, aeval_X_pow, hzero, map_zero] at h1
  exact h1.symm

end B0199.Cyclic
