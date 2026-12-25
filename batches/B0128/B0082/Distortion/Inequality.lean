module

public import B0082.Tensor.Certificate
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

universe u

namespace B0082

open B0073 B0073.Network

namespace Network

variable {N : Network} {P : Type} [Fintype P] [DecidableEq P] {ι : N.V → P}

theorem sum_logb_pairUnit_le {K : Type} [Field K] [Fintype K] {k n : ℕ}
    (C : N.LinearCertificate K k n) (hu : ∀ a, ∃! x, ∀ v, N.view v x a a ∈ C.check v)
    {F : Type*} [Field F] {φ : Tensor F P → ℝ} (hφ : IsSpectralPoint φ) :
    ∑ j : N.S × Fin k,
        Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) (ι (N.src j.1)) (ι (N.snk j.1)))) ≤
      n * ∑ e, (N.cap e : ℝ) *
        Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2))) := by
  classical
  have hres := sessionTensor_isRestriction_slotTensor (ι := ι) C hu F
  have h := hφ.monotone _ _ hres
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have h1 : φ (N.sessionTensor ι F (Fintype.card K) k) =
      ∏ j : N.S × Fin k,
        φ (Tensor.pairUnit F (Fintype.card K) (ι (N.src j.1)) (ι (N.snk j.1))) :=
    hφ.familyProduct _
  have h2 : φ (N.slotTensor ι F (Fintype.card K) n) =
      ∏ e, φ (Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2)) ^
        (N.cap e * n) :=
    hφ.familyProduct_sigma (fun e => N.cap e * n)
      (fun e => Tensor.pairUnit F (Fintype.card K) (ι (N.ends e).1) (ι (N.ends e).2))
  rw [h1, h2] at h
  have hpos : ∀ x y : P, 0 < φ (Tensor.pairUnit F (Fintype.card K) x y) :=
    fun x y => lt_of_lt_of_le one_pos (hφ.one_le_pairUnit hq x y)
  have hlog := Real.logb_le_logb_of_le one_lt_two
    (Finset.prod_pos fun j _ => hpos _ _) h
  rw [Real.logb_prod _ _ fun j _ => (hpos _ _).ne',
    Real.logb_prod _ _ fun e _ => (pow_pos (hpos _ _) _).ne'] at hlog
  refine hlog.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Real.logb_pow]
  push_cast
  ring

theorem sum_strassenDist_le {K : Type} [Field K] [Fintype K] {r : ℕ} (hr : 0 < r)
    (hK : Fintype.card K = 2 ^ r) (hcert : N.CertifiesRate K 1 1) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {F : Type*} [Field F] {φ : Tensor F P → ℝ}
    (hφ : IsSpectralPoint φ) {c : ℝ} (hc : 0 < c) :
    ∑ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) ≤
      ∑ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) := by
  obtain ⟨C⟩ := hcert
  obtain ⟨C', hC'⟩ := C.exists_unique_certificate
  have key := sum_logb_pairUnit_le (ι := ι) C' hC' hφ
  have e1 : ∀ x y : P, Real.logb 2 (φ (Tensor.pairUnit F (2 ^ r) x y)) =
      r * Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) := fun x y => by
    rw [hφ.pairUnit_two_pow, Real.logb_pow]
  rw [hK] at key
  simp only [e1, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, hcap,
    Nat.cast_one, one_mul] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  have h2 := le_of_mul_le_mul_left key (by exact_mod_cast hr : (0 : ℝ) < r)
  have e2 : ∀ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.src i)) (ι (N.snk i)))) := fun i =>
    ite_eq_right (hι.ne (hterm i))
  have e3 : ∀ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.ends e).1) (ι (N.ends e).2))) := fun e =>
    ite_eq_right (hι.ne (hloop e))
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_congr rfl fun e _ => e3 e,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h2 hc.le

theorem sum_le_sum_of_mem_strassenMetricCone {K : Type} [Field K] [Fintype K] {r : ℕ}
    (hr : 0 < r) (hK : Fintype.card K = 2 ^ r) (hcert : N.CertifiesRate K 1 1)
    (hcap : ∀ e, N.cap e = 1) (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2)
    (hterm : ∀ i, N.src i ≠ N.snk i) (hι : Function.Injective ι) {d : P → P → ℝ}
    (hd : d ∈ strassenMetricCone.{u} P) :
    ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) := by
  have hclosed : IsClosed {d : P → P → ℝ |
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2)} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_apply _).comp (continuous_apply _))
      (continuous_finsetSum _ fun e _ => (continuous_apply _).comp (continuous_apply _))
  refine closure_minimal (fun d' hd' => ?_) hclosed hd
  obtain ⟨m, w, μ, hμ, rfl⟩ := hd'
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc _ = ∑ j, w j * ∑ i, μ j (ι (N.src i)) (ι (N.snk i)) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, w j * ∑ e, μ j (ι (N.ends e).1) (ι (N.ends e).2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨hw, F, hF, φ, hφ, c, hc, hμj⟩ := hμ j
        rw [hμj]
        exact mul_le_mul_of_nonneg_left
          (sum_strassenDist_le hr hK hcert hcap hloop hterm hι hφ hc) hw
    _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]

end Network

end B0082
