module

public import B0166.Product.Ring
public import B0166.Rank.Generic
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0166

open Polynomial Finset Module

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] (μ : BilinearProduct F A)
  (hμ : IsCommAssocProduct μ)

local notation "𝓤" => Unitization F (ProductRing μ hμ)

def mulMap : 𝓤 →ₗ[F] A →ₗ[F] A :=
  LinearMap.mk₂ F (fun r a => (r * toUnitization μ hμ a).snd)
    (fun r r' a => by rw [add_mul]; exact Unitization.snd_add _ _)
    (fun c r a => by rw [smul_mul_assoc]; exact Unitization.snd_smul _ _)
    (fun r a a' => by rw [toUnitization_add, mul_add]; exact Unitization.snd_add _ _)
    (fun c r a => by rw [toUnitization_smul, mul_smul_comm]; exact Unitization.snd_smul _ _)

theorem toUnitization_mulMap (r : 𝓤) (a : A) :
    toUnitization μ hμ (mulMap μ hμ r a) = r * toUnitization μ hμ a := by
  ext
  · rw [toUnitization_fst, Unitization.fst_mul, toUnitization_fst, mul_zero]
  · rw [toUnitization_snd]
    rfl

theorem mulMap_mul (r s : 𝓤) (a : A) :
    mulMap μ hμ (r * s) a = mulMap μ hμ r (mulMap μ hμ s a) := by
  apply toUnitization_injective μ hμ
  rw [toUnitization_mulMap, toUnitization_mulMap, toUnitization_mulMap, mul_assoc]

theorem mulMap_one (a : A) : mulMap μ hμ 1 a = a := by
  apply toUnitization_injective μ hμ
  rw [toUnitization_mulMap, one_mul]

theorem mulMap_toUnitization (v a : A) : mulMap μ hμ (toUnitization μ hμ v) a = μ v a := by
  apply toUnitization_injective μ hμ
  rw [toUnitization_mulMap, toUnitization_mul]

theorem mulMap_pow (v a : A) {j : ℕ} (hj : 1 ≤ j) :
    mulMap μ hμ (toUnitization μ hμ v ^ j) a = μ (power μ j v) a := by
  rw [toUnitization_pow μ hμ hj, mulMap_toUnitization]

theorem toUnitization_sum {κ : Type*} (s : Finset κ) (f : κ → A) :
    toUnitization μ hμ (∑ i ∈ s, f i) = ∑ i ∈ s, toUnitization μ hμ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toUnitization_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, toUnitization_add, ih]

def IsSoc (r : 𝓤) : Prop := ∀ b : A, r * toUnitization μ hμ b = 0

variable {μ hμ}

theorem isSoc_toUnitization_iff (a : A) :
    IsSoc μ hμ (toUnitization μ hμ a) ↔ a ∈ LinearMap.ker μ := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    ext b
    apply toUnitization_injective μ hμ
    rw [toUnitization_mul, h b, LinearMap.zero_apply, toUnitization_zero]
  · intro h b
    rw [← toUnitization_mul, h, LinearMap.zero_apply, toUnitization_zero]

theorem isSoc_mul_iff (r : 𝓤) (a : A) :
    IsSoc μ hμ (r * toUnitization μ hμ a) ↔ mulMap μ hμ r a ∈ LinearMap.ker μ := by
  rw [← toUnitization_mulMap, isSoc_toUnitization_iff]

theorem IsSoc.mul_right {r : 𝓤} (h : IsSoc μ hμ r) (s : 𝓤) : IsSoc μ hμ (r * s) := fun b => by
  rw [mul_assoc, ← toUnitization_mulMap, h]

theorem IsSoc.mul_left {r : 𝓤} (h : IsSoc μ hμ r) (s : 𝓤) : IsSoc μ hμ (s * r) := by
  rw [mul_comm]
  exact h.mul_right s

theorem IsSoc.add {r s : 𝓤} (h : IsSoc μ hμ r) (h' : IsSoc μ hμ s) : IsSoc μ hμ (r + s) :=
  fun b => by rw [add_mul, h b, h' b, add_zero]

theorem IsSoc.sub {r s : 𝓤} (h : IsSoc μ hμ r) (h' : IsSoc μ hμ s) : IsSoc μ hμ (r - s) :=
  fun b => by rw [sub_mul, h b, h' b, sub_zero]

theorem IsSoc.smul {r : 𝓤} (h : IsSoc μ hμ r) (c : F) : IsSoc μ hμ (c • r) :=
  fun b => by rw [smul_mul_assoc, h b, smul_zero]

theorem IsSoc.of_smul {r : 𝓤} {c : F} (hc : c ≠ 0) (h : IsSoc μ hμ (c • r)) : IsSoc μ hμ r := by
  have := h.smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem IsSoc.of_natCast_mul {r : 𝓤} {n : ℕ} (hn : (n : F) ≠ 0)
    (h : IsSoc μ hμ ((n : 𝓤) * r)) : IsSoc μ hμ r := by
  refine IsSoc.of_smul hn ?_
  rwa [Algebra.smul_def, map_natCast]

theorem isSoc_zero : IsSoc μ hμ 0 := fun b => by rw [zero_mul]

variable (μ hμ)

theorem isLineFamily_mulMap {E W : Type*} [AddCommGroup E] [Module F E] [AddCommGroup W]
    [Module F W] (π : A →ₗ[F] W) (σ : E →ₗ[F] A) (j : ℕ) :
    IsLineFamily (fun v : A => π ∘ₗ mulMap μ hμ (toUnitization μ hμ v ^ j) ∘ₗ σ) := by
  intro v w
  refine ⟨fun m => π ∘ₗ mulMap μ hμ (toUnitization μ hμ w ^ m * toUnitization μ hμ v ^ (j - m) *
    (j.choose m : 𝓤)) ∘ₗ σ, j + 1, by omega, fun t => ?_⟩
  have e : toUnitization μ hμ (v + t • w) ^ j = ∑ m ∈ range (j + 1),
      t ^ m • (toUnitization μ hμ w ^ m * toUnitization μ hμ v ^ (j - m) * (j.choose m : 𝓤)) := by
    rw [toUnitization_add, toUnitization_smul, add_comm, add_pow]
    refine sum_congr rfl fun m _ => ?_
    rw [smul_pow, smul_mul_assoc, smul_mul_assoc]
  ext x
  simp only [e, map_sum, map_smul, lineFamily, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]

theorem coeff_one_mul {S : Type*} [CommRing S] (P Q : S[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  show (P * Q).coeff (0 + 1) = _
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem coeff_zero_pow' {S : Type*} [CommRing S] (P : S[X]) (p : ℕ) :
    (P ^ p).coeff 0 = P.coeff 0 ^ p := by
  rw [coeff_zero_eq_eval_zero, eval_pow, coeff_zero_eq_eval_zero]

theorem coeff_one_pow {S : Type*} [CommRing S] (P : S[X]) (p : ℕ) :
    (P ^ p).coeff 1 = (p : S) * P.coeff 0 ^ (p - 1) * P.coeff 1 := by
  induction p with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    simp
  | succ p ih =>
    rw [pow_succ, coeff_one_mul, ih, coeff_zero_pow']
    rcases p with _ | p
    · simp
    · simp only [Nat.add_sub_cancel]
      push_cast
      ring

def affineLine (v w : A) : 𝓤[X] := C (toUnitization μ hμ v) + C (toUnitization μ hμ w) * X

def polynomialCurve (c : ℕ → A) (N : ℕ) : 𝓤[X] :=
  ∑ k ∈ range N, C (toUnitization μ hμ (c k)) * X ^ k

theorem eval_affineLine (v w : A) (t : F) :
    (affineLine μ hμ v w).eval (algebraMap F 𝓤 t) = toUnitization μ hμ (v + t • w) := by
  rw [affineLine, eval_add, eval_C, eval_mul, eval_C, eval_X, mul_comm, ← Algebra.smul_def,
    toUnitization_add, toUnitization_smul]

theorem coeff_affineLine_zero (v w : A) : (affineLine μ hμ v w).coeff 0 = toUnitization μ hμ v := by
  simp [affineLine]

theorem coeff_affineLine_one (v w : A) : (affineLine μ hμ v w).coeff 1 = toUnitization μ hμ w := by
  simp [affineLine]

theorem eval_polynomialCurve (c : ℕ → A) (N : ℕ) (t : F) :
    (polynomialCurve μ hμ c N).eval (algebraMap F 𝓤 t) =
      toUnitization μ hμ (∑ k ∈ range N, t ^ k • c k) := by
  rw [polynomialCurve, eval_finsetSum, toUnitization_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, mul_comm, ← Algebra.smul_def,
    toUnitization_smul]

theorem coeff_polynomialCurve (c : ℕ → A) (N k : ℕ) :
    (polynomialCurve μ hμ c N).coeff k = toUnitization μ hμ (if k < N then c k else 0) := by
  rw [polynomialCurve, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (mem_range.mp h1) h2
  · exact absurd (mem_range.mpr h2) h1
  · rw [toUnitization_zero]

theorem eq_zero_of_eval_eq_zero (Q : 𝓤[X]) {T : Set F} (hT : T.Infinite)
    (h : ∀ t ∈ T, Q.eval (algebraMap F 𝓤 t) = 0) : Q = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
  rw [coeff_zero, ← forall_dual_apply_eq_zero_iff F]
  intro ℓ
  let q : F[X] := ∑ i ∈ range (Q.natDegree + 1), C (ℓ (Q.coeff i)) * X ^ i
  have hq : ∀ t, q.eval t = ℓ (Q.eval (algebraMap F 𝓤 t)) := by
    intro t
    rw [eval_eq_sum_range (p := Q), map_sum]
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_pow, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hq0 : q = 0 := eq_zero_of_infinite_isRoot q
    (Set.Infinite.mono (fun t ht => by simp [IsRoot, hq, h t ht]) hT)
  by_cases hk : k < Q.natDegree + 1
  · have := congrArg (fun p => p.coeff k) hq0
    simpa [q, finsetSum_coeff, coeff_C_mul_X_pow, hk] using this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem isSoc_coeff (Q : 𝓤[X]) {T : Set F} (hT : T.Infinite)
    (h : ∀ t ∈ T, IsSoc μ hμ (Q.eval (algebraMap F 𝓤 t))) (k : ℕ) : IsSoc μ hμ (Q.coeff k) := by
  intro b
  have := eq_zero_of_eval_eq_zero μ hμ (Q * C (toUnitization μ hμ b)) hT fun t ht => by
    rw [eval_mul, eval_C]
    exact h t ht b
  rw [← coeff_mul_C, this, coeff_zero]

end B0166
