module

public import B0174.Linear.Subspace

@[expose] public section

namespace B0174

open Module B0038 Polynomial

noncomputable section

variable {k : Type*} [Field k]
variable {U : Type*} [AddCommGroup U] [Module k U]

theorem rk_mul_sub_mul_le [FiniteDimensional k U] (F G F' G' : Module.End k U) :
    rk (F * G - F' * G') ≤ rk (F - F') + rk (G - G') := by
  have e : F * G - F' * G' = (F - F') * G + F' * (G - G') := by noncomm_ring
  rw [e]
  exact (rk_add_le _ _).trans (Nat.add_le_add (rk_mul_le_left _ _) (rk_mul_le_right _ _))

theorem rk_pow_sub_pow_le [FiniteDimensional k U] (F F' : Module.End k U) (n : ℕ) :
    rk (F ^ n - F' ^ n) ≤ n * rk (F - F') := by
  induction n with
  | zero => simp [rk]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (rk_mul_sub_mul_le _ _ _ _).trans ?_
    rw [Nat.succ_mul]
    omega

theorem finrank_add_rk_comp_mkQ_le [FiniteDimensional k U] (f : Module.End k U)
    (K : Submodule k U) :
    finrank k U ≤ finrank k ↥(K.comap f) + (finrank k U - finrank k K) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.mkQ ∘ₗ f)
  have hker : LinearMap.ker (K.mkQ ∘ₗ f) = K.comap f := by
    ext x
    simp
  have h2 : finrank k ↥(LinearMap.range (K.mkQ ∘ₗ f)) ≤ finrank k (U ⧸ K) :=
    Submodule.finrank_le _
  have h3 := Submodule.finrank_quotient_add_finrank K
  rw [hker] at h1
  omega

theorem rk_aeval_sub_aeval_le [FiniteDimensional k U] (P Q : Module.End k U) (q : k[X]) :
    rk (aeval P q - aeval Q q) ≤ q.natDegree * rk (P - Q) := by
  have hrk0 := rk_add_finrank_ker (P - Q)
  set K := LinearMap.ker (P - Q) with hK
  have hrk : finrank k U - finrank k K = rk (P - Q) := by
    omega
  set Z : ℕ → Submodule k U := fun e => (Finset.range e).inf fun j => K.comap (P ^ j) with hZ
  have hcod : ∀ e, finrank k U ≤ finrank k ↥(Z e) + e * rk (P - Q) := by
    intro e
    induction e with
    | zero =>
      have : Z 0 = ⊤ := by simp [hZ]
      rw [this, finrank_top]
      omega
    | succ e ih =>
      have hZs : Z (e + 1) = K.comap (P ^ e) ⊓ Z e := by
        simp only [hZ, Finset.range_add_one, Finset.inf_insert]
      have h1 := finrank_add_rk_comp_mkQ_le (P ^ e) K
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K.comap (P ^ e)) (Z e)
      have h3 := Submodule.finrank_le (K.comap (P ^ e) ⊔ Z e)
      rw [hZs, Nat.succ_mul]
      omega
  have hagree : ∀ v ∈ Z q.natDegree, ∀ j ≤ q.natDegree, (Q ^ j) v = (P ^ j) v := by
    intro v hv j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hvj : v ∈ K.comap (P ^ j) :=
        Submodule.mem_finsetInf.mp hv j (Finset.mem_range.mpr (by omega))
      have hk : (P - Q) ((P ^ j) v) = 0 := hvj
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih (by omega)]
      simp only [LinearMap.sub_apply] at hk
      exact (sub_eq_zero.mp hk).symm
  have hker : Z q.natDegree ≤ LinearMap.ker (aeval P q - aeval Q q) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, aeval_eq_sum_range, aeval_eq_sum_range,
      sub_eq_zero]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hagree v hv j (by simpa [Nat.lt_succ_iff] using hj)]
  have h1 := rk_add_finrank_ker (aeval P q - aeval Q q)
  have h2 := Submodule.finrank_mono hker
  have h3 := hcod q.natDegree
  omega

end

end B0174
