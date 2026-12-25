module

public import B0038.Blocks.CurveGenerators

@[expose] public section

namespace B0038

open Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k]

theorem ev2_map_algHom {W : Type*} [AddCommGroup W] [Module k W] {A : Type*} [Ring A]
    [Algebra k A] (φ : A →ₐ[k] Module.End k W) (a b : A) (f : k[X][X]) :
    ev2 (φ a) (φ b) f = φ (f.eval₂ (aeval a).toRingHom b) := by
  unfold ev2
  have h := Polynomial.hom_eval₂ f (aeval a).toRingHom (φ : A →+* Module.End k W) b
  rw [show (φ : A → Module.End k W) (f.eval₂ (aeval a).toRingHom b) =
    (φ : A →+* Module.End k W) (f.eval₂ (aeval a).toRingHom b) from rfl, h]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact Polynomial.aeval_algHom_apply φ a p

theorem pi_eval₂_apply {ι : Type*} {R : ι → Type*} [∀ l, CommRing (R l)] [∀ l, Algebra k (R l)]
    (t s : ∀ l, R l) (f : k[X][X]) (l : ι) :
    (f.eval₂ (aeval t).toRingHom s) l = f.eval₂ (aeval (t l)).toRingHom (s l) := by
  have h := Polynomial.hom_eval₂ f (aeval t).toRingHom (Pi.evalRingHom R l) s
  rw [show (f.eval₂ (aeval t).toRingHom s) l =
    Pi.evalRingHom R l (f.eval₂ (aeval t).toRingHom s) from rfl, h]
  congr 1
  refine RingHom.ext fun p => ?_
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Pi.evalRingHom_apply]
  exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom k R l) t p).symm

theorem adjoinRootPow_eval₂ (G : k[X]) (P : k[X][X]) (j : ℕ) (f : k[X][X]) :
    f.eval₂ (aeval (algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G))).toRingHom
        (AdjoinRoot.root _) = AdjoinRoot.mk _ (f.map (AdjoinRoot.mk G)) := by
  have h : Polynomial.eval₂RingHom
      (aeval (algebraMap (AdjoinRoot G) (AdjoinRootPow G P j) (AdjoinRoot.root G))).toRingHom
        (AdjoinRoot.root ((P.map (AdjoinRoot.mk G)) ^ j)) =
      (AdjoinRoot.mk ((P.map (AdjoinRoot.mk G)) ^ j)).comp
        (Polynomial.mapRingHom (AdjoinRoot.mk G)) := by
    refine Polynomial.ringHom_ext (fun p => ?_) ?_
    · simp only [coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, map_C, AdjoinRoot.mk_C]
      rw [aeval_algebraMap_apply, AdjoinRoot.aeval_eq, AdjoinRoot.algebraMap_eq]
    · simp
  exact RingHom.congr_fun h f

section Operators

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem ev2_monic_eq [FiniteDimensional k V] (T U : Module.End k V) (P : k[X][X])
    (hP : P.Monic) :
    ev2 T U P = U ^ P.natDegree +
      ∑ b ∈ Finset.range P.natDegree, aeval T (P.coeff b) * U ^ b := by
  rw [ev2_eq_sum T U (Nat.lt_succ_self P.natDegree), Finset.sum_range_succ, hP.coeff_natDegree,
    map_one, one_mul, add_comm]

theorem pow_natDegree_mul_ev2_pow [FiniteDimensional k V] (T U : Module.End k V) (P : k[X][X])
    (hP : P.Monic) (H : ℕ) (hH : ∀ b, (P.coeff b).natDegree ≤ H) (a c : ℕ) :
    T ^ a * U ^ P.natDegree * ev2 T U P ^ c = T ^ a * ev2 T U P ^ (c + 1) -
      ∑ b ∈ Finset.range P.natDegree, ∑ e ∈ Finset.range (H + 1),
        (P.coeff b).coeff e • (T ^ (a + e) * U ^ b * ev2 T U P ^ c) := by
  have h1 : U ^ P.natDegree =
      ev2 T U P - ∑ b ∈ Finset.range P.natDegree, aeval T (P.coeff b) * U ^ b := by
    rw [ev2_monic_eq T U P hP]; abel
  have h2 : ∀ b, T ^ a * aeval T (P.coeff b) =
      ∑ e ∈ Finset.range (H + 1), (P.coeff b).coeff e • T ^ (a + e) := by
    intro b
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (hH b)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_smul_comm, pow_add]
  rw [h1, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [pow_succ', mul_assoc]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, h2 b, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc]

end Operators

end

end B0038
