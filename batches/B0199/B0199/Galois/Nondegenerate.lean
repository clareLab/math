module

public import B0199.Galois.Frobenius
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Polynomial Matrix

variable (p : ℕ) [Fact p.Prime]

def companionQ : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ :=
  fun k j => (if k.val = j.val + 1 then 1 else 0) - if j.val = p - 2 then 1 else 0

theorem mapMatrix_companionQ : (algebraMap ℚ ℚ_[p]).mapMatrix (companionQ p) = companionP p := by
  ext k j
  simp only [RingHom.mapMatrix_apply, map_apply, companionQ, companionP]
  split_ifs <;> simp

theorem mapMatrix_injective :
    Function.Injective ((algebraMap ℚ ℚ_[p]).mapMatrix (m := Fin (p - 1))) :=
  Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective

theorem aeval_cyclotomic_of_sum {Y : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ}
    (hY : ∑ i ∈ Finset.range p, Y ^ i = 0) : aeval Y (cyclotomic p ℚ) = 0 := by
  rw [cyclotomic_prime, map_sum]
  simpa using hY

theorem companionQ_sum_pow : ∑ i ∈ Finset.range p, companionQ p ^ i = 0 := by
  apply mapMatrix_injective p
  rw [map_sum, map_zero]
  simp only [map_pow, mapMatrix_companionQ]
  exact companionP_sum_pow_eq_zero p

theorem companionQ_inv_sum_pow : ∑ i ∈ Finset.range p, (companionQ p ^ (p - 1)) ^ i = 0 := by
  apply mapMatrix_injective p
  rw [map_sum, map_zero]
  simp only [map_pow, mapMatrix_companionQ]
  exact companionP_inv_sum_pow_eq_zero p

theorem exists_inverse_aeval {Y : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ}
    (hY : aeval Y (cyclotomic p ℚ) = 0) {q : ℚ[X]} (hq : ¬ cyclotomic p ℚ ∣ q) :
    ∃ s : ℚ[X], aeval Y s * aeval Y q = 1 := by
  have hp := (Fact.out : p.Prime)
  have hc : IsCoprime q (cyclotomic p ℚ) :=
    isCoprime_comm.mp ((cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.mpr hq)
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨a, ?_⟩
  have := congrArg (aeval Y) hab
  simpa [map_add, map_mul, hY] using this

theorem not_dvd_of_natDegree_lt {q : ℚ[X]} (hq : q ≠ 0) (hd : q.natDegree < p - 1) :
    ¬ cyclotomic p ℚ ∣ q := by
  intro h
  have := natDegree_le_of_dvd h hq
  rw [natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)] at this
  omega

theorem not_dvd_sub_pow (hp2 : p ≠ 2) : ¬ cyclotomic p ℚ ∣ (X - X ^ (p - 1) : ℚ[X]) := by
  have hp := (Fact.out : p.Prime)
  intro hdvd
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne_zero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hroot : (cyclotomic p ℂ).IsRoot ζ := hζ.isRoot_cyclotomic hp.pos
  have hdvd' := Polynomial.map_dvd (algebraMap ℚ ℂ) hdvd
  rw [map_cyclotomic] at hdvd'
  have h0 := Polynomial.IsRoot.dvd hroot hdvd'
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, IsRoot, eval_sub,
    eval_pow, eval_X] at h0
  have h1 : ζ ^ 1 = ζ ^ (p - 1) := by rw [pow_one]; exact sub_eq_zero.mp h0
  have := hζ.pow_inj (by have := hp.two_le; omega) (by have := hp.two_le; omega) h1
  have := hp.two_le
  omega

theorem isUnit_companionQ_sub : IsUnit ((companionQ p - companionQ p ^ (p - 1)) ^ (p - 2)) := by
  by_cases hp2 : p = 2
  · subst hp2
    simp
  refine IsUnit.pow _ ?_
  have hY := aeval_cyclotomic_of_sum p (companionQ_sum_pow p)
  obtain ⟨s, hs⟩ := exists_inverse_aeval p hY (not_dvd_sub_pow p hp2)
  have he : aeval (companionQ p) (X - X ^ (p - 1) : ℚ[X]) =
      companionQ p - companionQ p ^ (p - 1) := by simp
  rw [he] at hs
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hs)

def deltaQ : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ :=
  ((companionQ p - companionQ p ^ (p - 1)) ^ (p - 2))⁻¹

theorem deltaQ_mul : deltaQ p * (companionQ p - companionQ p ^ (p - 1)) ^ (p - 2) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_companionQ_sub p))

theorem mapMatrix_deltaQ : (algebraMap ℚ ℚ_[p]).mapMatrix (deltaQ p) = deltaP p := by
  rw [deltaP]
  symm
  refine inv_eq_left_inv ?_
  rw [← mapMatrix_companionQ, ← map_pow, ← map_sub, ← map_pow, ← map_mul, deltaQ_mul, map_one]

def traceWeightQ (j k : Fin (p - 1)) : ℚ :=
  Matrix.trace (deltaQ p * companionQ p ^ j.val * companionQ p ^ ((p - 1) * k.val))

theorem traceWeight_eq (j k : Fin (p - 1)) :
    traceWeight p j k = algebraMap ℚ ℚ_[p] (traceWeightQ p j k) := by
  rw [traceWeight, traceWeightQ, AddMonoidHom.map_trace (algebraMap ℚ ℚ_[p]),
    ← RingHom.mapMatrix_apply, map_mul, map_mul, map_pow, map_pow, mapMatrix_companionQ,
    mapMatrix_deltaQ]

theorem trace_delta_pow_eq_zero {B : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ}
    (h : ∀ j : Fin (p - 1), Matrix.trace (deltaQ p * companionQ p ^ j.val * B) = 0) (n : ℕ) :
    Matrix.trace (deltaQ p * companionQ p ^ n * B) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < p - 1
    · exact h ⟨n, hn⟩
    have hsum := companionQ_sum_pow p
    rw [sum_range_eq_add_last p (by omega)] at hsum
    have hlast : companionQ p ^ (p - 1) = -∑ i ∈ Finset.range (p - 1), companionQ p ^ i :=
      eq_neg_of_add_eq_zero_right hsum
    have hpow : companionQ p ^ n = companionQ p ^ (n - (p - 1)) * companionQ p ^ (p - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, hlast, mul_neg, Finset.mul_sum, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
      Matrix.trace_neg, Matrix.trace_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← pow_add]
    exact ih _ (by omega)

theorem trace_delta_aeval_eq_zero {B : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ}
    (h : ∀ j : Fin (p - 1), Matrix.trace (deltaQ p * companionQ p ^ j.val * B) = 0) (a : ℚ[X]) :
    Matrix.trace (deltaQ p * aeval (companionQ p) a * B) = 0 := by
  rw [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, trace_delta_pow_eq_zero p h i,
    smul_zero]

theorem det_traceWeightQ_ne_zero : (Matrix.of (traceWeightQ p)).det ≠ 0 := by
  have hp := (Fact.out : p.Prime).two_le
  intro hdet
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  set q : ℚ[X] := ∑ k : Fin (p - 1), C (v k) * X ^ (k : ℕ) with hq
  have hcoeff : ∀ i : Fin (p - 1), q.coeff i = v i := by
    intro i
    rw [← Polynomial.lcoeff_apply, hq, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h => hk (Fin.ext h).symm
      simp [this]
    · simp
  have hq0 : q ≠ 0 := by
    intro h0
    apply hv0
    funext i
    rw [← hcoeff i, h0, coeff_zero, Pi.zero_apply]
  have hqd : q.natDegree < p - 1 := by
    have : q.natDegree ≤ p - 2 := natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := k.2; omega)
    omega
  have hY' := aeval_cyclotomic_of_sum p (companionQ_inv_sum_pow p)
  have hY := aeval_cyclotomic_of_sum p (companionQ_sum_pow p)
  set B := aeval (companionQ p) (q.comp (X ^ (p - 1))) with hB
  have hBq : B = ∑ k : Fin (p - 1), v k • companionQ p ^ ((p - 1) * (k : ℕ)) := by
    rw [hB, aeval_comp, aeval_X_pow, hq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, aeval_C, aeval_X_pow, ← pow_mul, Algebra.smul_def]
  have hndvd : ¬ cyclotomic p ℚ ∣ q.comp (X ^ (p - 1)) := by
    intro hd
    obtain ⟨s, hs⟩ := exists_inverse_aeval p hY' (not_dvd_of_natDegree_lt p hq0 hqd)
    obtain ⟨t, ht⟩ := hd
    have h0 : aeval (companionQ p ^ (p - 1)) q = 0 := by
      rw [← aeval_X_pow (R := ℚ), ← aeval_comp, ht, map_mul, hY, zero_mul]
    rw [h0, mul_zero] at hs
    have : (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ) ⟨0, by omega⟩ ⟨0, by omega⟩ := by rw [hs]
    simp at this
  obtain ⟨s, hs⟩ := exists_inverse_aeval p hY hndvd
  have htr : ∀ j : Fin (p - 1), Matrix.trace (deltaQ p * companionQ p ^ j.val * B) = 0 := by
    intro j
    have hj := congrFun hv j
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply, traceWeightQ] at hj
    rw [hBq, Finset.mul_sum, Matrix.trace_sum, ← hj]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm]
  have key := trace_delta_aeval_eq_zero p htr ((X - X ^ (p - 1)) ^ (p - 2) * s)
  have he : aeval (companionQ p) ((X - X ^ (p - 1)) ^ (p - 2) * s : ℚ[X]) =
      (companionQ p - companionQ p ^ (p - 1)) ^ (p - 2) * aeval (companionQ p) s := by simp
  rw [← hB] at hs
  rw [he, ← mul_assoc, deltaQ_mul, one_mul, hs, Matrix.trace_one, Fintype.card_fin] at key
  have : ((p - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
  exact this key

theorem det_traceWeight_ne_zero : (Matrix.of (traceWeight p)).det ≠ 0 := by
  have h : Matrix.of (traceWeight p) =
      (algebraMap ℚ ℚ_[p]).mapMatrix (Matrix.of (traceWeightQ p)) := by
    ext j k
    simp [traceWeight_eq]
  rw [h, ← RingHom.map_det]
  exact (_root_.map_ne_zero _).mpr (det_traceWeightQ_ne_zero p)

variable {p} {m : ℕ}

theorem tensorColumns_symm_single (j : Fin (p - 1)) (z : SpaceP p m) (j' : Fin (p - 1)) :
    tensorColumns p m ((tensorColumns p m).symm (Pi.single j z)) j' =
      (Pi.single j z : Fin (p - 1) → SpaceP p m) j' := by
  rw [LinearEquiv.apply_symm_apply]

theorem weilD_single_left (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m)) (j : Fin (p - 1))
    (z : SpaceP p m) (y : SpaceP p (m * (p - 1))) :
    weilD p e ((tensorColumns p m).symm (Pi.single j z)) y =
      e z (∑ k, traceWeight p j k • tensorColumns p m y k) := by
  rw [weilD_apply, Finset.sum_eq_single j]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tensorColumns_symm_single, Pi.single_eq_same, map_smul, smul_eq_mul]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [tensorColumns_symm_single, Pi.single_eq_of_ne hj', map_zero, LinearMap.zero_apply,
      mul_zero]
  · simp

theorem weilD_single_right (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m)) (k : Fin (p - 1))
    (z : SpaceP p m) (x : SpaceP p (m * (p - 1))) :
    weilD p e x ((tensorColumns p m).symm (Pi.single k z)) =
      e (∑ j, traceWeight p j k • tensorColumns p m x j) z := by
  rw [weilD_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [tensorColumns_symm_single, Pi.single_eq_same, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  · intro k' _ hk'
    rw [tensorColumns_symm_single, Pi.single_eq_of_ne hk', map_zero, mul_zero]
  · simp

theorem eq_zero_of_traceWeight_sum (w : Fin (p - 1) → SpaceP p m)
    (h : ∀ j, ∑ k, traceWeight p j k • w k = 0) : w = 0 := by
  funext k
  funext i
  have hv : Matrix.of (traceWeight p) *ᵥ (fun k => w k i) = 0 := by
    funext j
    have := congrFun (h j) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa [mulVec, dotProduct] using this
  have := congrFun (eq_zero_of_mulVec_eq_zero (det_traceWeight_ne_zero p) hv) k
  simpa using this

theorem eq_zero_of_traceWeight_sum' (w : Fin (p - 1) → SpaceP p m)
    (h : ∀ k, ∑ j, traceWeight p j k • w j = 0) : w = 0 := by
  funext j
  funext i
  have hv : (Matrix.of (traceWeight p))ᵀ *ᵥ (fun j => w j i) = 0 := by
    funext k
    have := congrFun (h k) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa [mulVec, dotProduct] using this
  have hd : (Matrix.of (traceWeight p))ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact det_traceWeight_ne_zero p
  have := congrFun (eq_zero_of_mulVec_eq_zero hd hv) j
  simpa using this

theorem weilD_right_nondegenerate (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m))
    (halt : ∀ x, e x x = 0) (hnd : ∀ x, (∀ y, e x y = 0) → x = 0)
    (y : SpaceP p (m * (p - 1))) (h : ∀ x, weilD p e x y = 0) : y = 0 := by
  have hanti : ∀ x z, e x z = -e z x := by
    intro x z
    have := halt (x + z)
    simp only [map_add, LinearMap.add_apply, halt x, halt z, zero_add, add_zero] at this
    linear_combination this
  have hw := eq_zero_of_traceWeight_sum (fun k => tensorColumns p m y k) fun j =>
    hnd _ fun z => by
      rw [hanti, ← weilD_single_left, h, neg_zero]
  apply (tensorColumns p m).injective
  rw [map_zero]
  exact hw

theorem weilD_left_nondegenerate (e : LinearMap.BilinForm ℚ_[p] (SpaceP p m))
    (hnd : ∀ x, (∀ y, e x y = 0) → x = 0)
    (x : SpaceP p (m * (p - 1))) (h : ∀ y, weilD p e x y = 0) : x = 0 := by
  have hw := eq_zero_of_traceWeight_sum' (fun j => tensorColumns p m x j) fun k =>
    hnd _ fun z => by
      rw [← weilD_single_right, h]
  apply (tensorColumns p m).injective
  rw [map_zero]
  exact hw

end B0199.Cyclic
