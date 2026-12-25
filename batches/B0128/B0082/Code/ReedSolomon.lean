module

public import B0082.Group.Unipotent

@[expose] public section

namespace B0082

open scoped Polynomial

variable {F : Type*} [Field F]

variable (F) in
def reedSolomonCode (d : ℕ) : Submodule F (F → F) where
  carrier := {f | ∃ P : F[X], P.natDegree ≤ d ∧ ∀ t, f t = P.eval t}
  add_mem' := by
    rintro f g ⟨P, hP, hf⟩ ⟨Q, hQ, hg⟩
    exact ⟨P + Q, (Polynomial.natDegree_add_le _ _).trans (max_le hP hQ),
      fun t => by simp [hf, hg]⟩
  zero_mem' := ⟨0, by simp, fun t => by simp⟩
  smul_mem' := by
    rintro c f ⟨P, hP, hf⟩
    exact ⟨Polynomial.C c * P, (Polynomial.natDegree_C_mul_le _ _).trans hP,
      fun t => by simp [hf]⟩

theorem mem_reedSolomonCode_comp_add {d : ℕ} {f : F → F} (hf : f ∈ reedSolomonCode F d)
    (s : F) : (fun t => f (s + t)) ∈ reedSolomonCode F d := by
  obtain ⟨P, hP, hfP⟩ := hf
  refine ⟨P.comp (Polynomial.C s + Polynomial.X), ?_, fun t => by simp [hfP]⟩
  refine Polynomial.natDegree_comp_le.trans ?_
  have : (Polynomial.C s + Polynomial.X : F[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  calc P.natDegree * (Polynomial.C s + Polynomial.X : F[X]).natDegree ≤ P.natDegree * 1 :=
        Nat.mul_le_mul_left _ this
    _ ≤ d := by rw [mul_one]; exact hP

variable [Fintype F]

theorem sum_eval_eq_zero (P : F[X]) (hP : P.natDegree < Fintype.card F - 1) :
    ∑ t, P.eval t = 0 := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F k
    (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hP), mul_zero]

theorem sum_mul_eq_zero {d : ℕ} (hd : 2 * d < Fintype.card F - 1) {φ ψ : F → F}
    (hφ : φ ∈ reedSolomonCode F d) (hψ : ψ ∈ reedSolomonCode F d) :
    ∑ t, φ t * ψ t = 0 := by
  obtain ⟨P, hP, hφP⟩ := hφ
  obtain ⟨Q, hQ, hψQ⟩ := hψ
  have h := sum_eval_eq_zero (P * Q)
    (lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans (by omega)) hd)
  simpa [hφP, hψQ] using h

theorem sum_mul_eq_zero_of_cosets {G : Type*} [Group G] [Fintype G] {K : Subgroup G}
    [Fintype (G ⧸ K)] (e : F → G) (he : Function.Injective e)
    (hK : ∀ g, g ∈ K ↔ ∃ t, e t = g) {d : ℕ} (hd : 2 * d < Fintype.card F - 1) (φ ψ : G → F)
    (hφ : ∀ g, (fun t => φ (g * e t)) ∈ reedSolomonCode F d)
    (hψ : ∀ g, (fun t => ψ (g * e t)) ∈ reedSolomonCode F d) :
    ∑ g, φ g * ψ g = 0 := by
  rw [sum_eq_sum_quotient e he hK (fun g => φ g * ψ g)]
  exact Finset.sum_eq_zero fun r _ => sum_mul_eq_zero hd (hφ r.out) (hψ r.out)

end B0082
