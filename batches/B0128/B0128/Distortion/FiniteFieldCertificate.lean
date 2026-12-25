module

public import B0128.Statements.Main
public import B0082.Distortion.Inequality
public import B0128.Tensor.PairUnitPower

@[expose] public section

universe u

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

namespace Network

variable {N : Network} {P : Type} [Fintype P] [DecidableEq P] {ι : N.V → P}

theorem sum_strassenDist_le_of_finite {K : Type} [Field K] [Fintype K]
    (hcert : N.CertifiesRate K 1 1) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {F : Type*} [Field F] {φ : Tensor F P → ℝ}
    (hφ : IsSpectralPoint φ) {c : ℝ} (hc : 0 < c) :
    ∑ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) ≤
      ∑ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) := by
  obtain ⟨C⟩ := hcert
  obtain ⟨C', hC'⟩ := C.exists_unique_certificate
  have key := sum_logb_pairUnit_le (ι := ι) C' hC' hφ
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have e1 : ∀ x y : P, Real.logb 2 (φ (Tensor.pairUnit F (Fintype.card K) x y)) =
      Real.logb 2 (Fintype.card K) * Real.logb 2 (φ (Tensor.pairUnit F 2 x y)) := fun x y =>
    IsSpectralPoint.logb_pairUnit hφ hq x y
  simp only [e1, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton, hcap,
    Nat.cast_one, one_mul] at key
  rw [← Finset.mul_sum, ← Finset.mul_sum] at key
  have hpos : (0 : ℝ) < Real.logb 2 (Fintype.card K) := by
    apply Real.logb_pos one_lt_two
    exact_mod_cast Fintype.one_lt_card
  have h2 := le_of_mul_le_mul_left key hpos
  have e2 : ∀ i, strassenDist φ c (ι (N.src i)) (ι (N.snk i)) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.src i)) (ι (N.snk i)))) := fun i =>
    ite_eq_right (hι.ne (hterm i))
  have e3 : ∀ e, strassenDist φ c (ι (N.ends e).1) (ι (N.ends e).2) =
      c * Real.logb 2 (φ (Tensor.pairUnit F 2 (ι (N.ends e).1) (ι (N.ends e).2))) := fun e =>
    ite_eq_right (hι.ne (hloop e))
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_congr rfl fun e _ => e3 e,
    ← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h2 hc.le

theorem sum_le_sum_of_mem_strassenMetricCone_of_finite {K : Type} [Field K] [Fintype K]
    (hcert : N.CertifiesRate K 1 1) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) (hterm : ∀ i, N.src i ≠ N.snk i)
    (hι : Function.Injective ι) {d : P → P → ℝ} (hd : d ∈ strassenMetricCone.{u} P) :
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
          (sum_strassenDist_le_of_finite hcert hcap hloop hterm hι hφ hc) hw
    _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]

end Network

end B0128
