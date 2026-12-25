module

public import B0122.States.Branches
public import B0077.Spectral.Hellinger
public import B0122.Statements.Main

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basisVector (p : ι → Fin 2) : (ι → Fin 2) → ℂ := fun c => if c = p then 1 else 0

theorem operatorExtension_qubitState_basisVector (p : ι → Fin 2) (S : Finset ι) :
    operatorExtension S (qubitState (basisVector p) S) *ᵥ basisVector p = basisVector p := by
  funext c
  rw [operatorExtension_qubitState_apply,
    Finset.sum_eq_single p (fun d _ hd => Finset.sum_eq_zero fun e _ => by simp [basisVector, hd])
      (by simp),
    Finset.sum_eq_single p (fun e _ he => by simp [basisVector, he]) (by simp)]
  by_cases hc : c = p
  · subst hc
    simp [basisVector, Finset.piecewise_same]
  · have h : ¬ ((∀ i, i ∉ S → p i = c i) ∧ (∀ i, i ∈ S → p i = c i)) := fun h =>
      hc (funext fun i => by
        by_cases hi : i ∈ S
        · exact (h.2 i hi).symm
        · exact (h.1 i hi).symm)
    rw [ite_eq_right h]
    simp [basisVector, hc]

theorem star_basisVector_dotProduct (p : ι → Fin 2) :
    star (basisVector p) ⬝ᵥ basisVector p = 1 := by
  simp only [dotProduct, Pi.star_apply, basisVector]
  rw [Finset.sum_eq_single p (fun c _ hc => by simp [hc]) (by simp)]
  simp

theorem replicaOverlap_of_eigen {ψ : (ι → Fin 2) → ℂ} {S T : Finset ι} {μ ν : ℝ}
    (hS : operatorExtension S (qubitState ψ S) *ᵥ ψ = (μ : ℂ) • ψ)
    (hT : operatorExtension T (qubitState ψ T) *ᵥ ψ = (ν : ℂ) • ψ) (a b : ℝ) :
    replicaOverlap ψ S T a b = ((μ ^ a * ν ^ b : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [replicaOverlap_eq_dotProduct,
    operatorExtension_matrixRpow_mulVec S (isHermitian_qubitState _ _) hS,
    operatorExtension_matrixRpow_mulVec T (isHermitian_qubitState _ _) hT,
    star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

theorem replicaOverlap_basisVector (p : ι → Fin 2) (S T : Finset ι) (a b : ℝ) :
    replicaOverlap (basisVector p) S T a b = 1 := by
  have h1 : ∀ R : Finset ι, operatorExtension R (qubitState (basisVector p) R) *ᵥ basisVector p =
      ((1 : ℝ) : ℂ) • basisVector p := fun R => by
    rw [operatorExtension_qubitState_basisVector, Complex.ofReal_one, one_smul]
  rw [replicaOverlap_of_eigen (h1 S) (h1 T), star_basisVector_dotProduct]
  simp

theorem operatorExtension_qubitState_of_forall_notMem (ψ : (ι → Fin 2) → ℂ) {S : Finset ι}
    (hS : ∀ i, i ∉ S) :
    operatorExtension S (qubitState ψ S) *ᵥ ψ = ((∑ c, ‖ψ c‖ ^ 2 : ℝ) : ℂ) • ψ := by
  funext c
  rw [operatorExtension_qubitState_apply,
    Finset.sum_eq_single c (fun d _ hd => Finset.sum_eq_zero fun e _ => by
      rw [ite_eq_right]
      intro h
      exact hd (funext fun i => h.1 i (hS i))) (by simp)]
  have hpw : ∀ e : ι → Fin 2, S.piecewise c e = e := fun e => by
    funext i
    exact Finset.piecewise_eq_of_notMem _ _ _ (hS i)
  have hcond : ∀ e : ι → Fin 2, (∀ i, i ∉ S → c i = c i) ∧ (∀ i, i ∈ S → e i = c i) :=
    fun e => ⟨fun _ _ => rfl, fun i hi => absurd hi (hS i)⟩
  rw [Finset.sum_congr rfl fun e _ => ite_eq_left (hcond e)]
  simp only [hpw, Pi.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← star_mul_self_eq]
  ring

theorem operatorExtension_qubitState_of_forall_mem (ψ : (ι → Fin 2) → ℂ) {S : Finset ι}
    (hS : ∀ i, i ∈ S) :
    operatorExtension S (qubitState ψ S) *ᵥ ψ = ((∑ c, ‖ψ c‖ ^ 2 : ℝ) : ℂ) • ψ := by
  funext c
  rw [operatorExtension_qubitState_apply, Finset.sum_comm,
    Finset.sum_eq_single c (fun e _ he => Finset.sum_eq_zero fun d _ => by
      rw [ite_eq_right]
      intro h
      exact he (funext fun i => h.2 i (hS i))) (by simp)]
  have hpw : ∀ d : ι → Fin 2, S.piecewise d c = d := fun d => by
    funext i
    exact Finset.piecewise_eq_of_mem _ _ _ (hS i)
  have hcond : ∀ d : ι → Fin 2, (∀ i, i ∉ S → d i = c i) ∧ (∀ i, i ∈ S → c i = c i) :=
    fun d => ⟨fun i hi => absurd (hS i) hi, fun _ _ => rfl⟩
  rw [Finset.sum_congr rfl fun e _ => ite_eq_left (hcond e)]
  simp only [hpw, Pi.smul_apply, smul_eq_mul]
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← star_mul_self_eq]
  ring

theorem star_dotProduct_self_eq (ψ : (ι → Fin 2) → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ c, ‖ψ c‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_self_eq, Complex.ofReal_sum]

section Pair

variable {q₁ q₂ : ι}

def pairEquiv (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂) : (ι → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun c := (c q₁, c q₂)
  invFun p i := if i = q₁ then p.1 else p.2
  left_inv c := by
    funext i
    rcases hι i with rfl | rfl
    · simp
    · simp [Ne.symm hq]
  right_inv p := by simp [Ne.symm hq]

noncomputable def bellVector (q₁ q₂ : ι) : (ι → Fin 2) → ℂ :=
  fun c => if c q₁ = c q₂ then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem sqrt_two_inv_mul_self : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sum_norm_sq_bellVector (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂) :
    ∑ c, ‖bellVector q₁ q₂ c‖ ^ 2 = 1 := by
  have hv : ∀ x y : Fin 2, ‖bellVector q₁ q₂ ((pairEquiv hq hι).symm (x, y))‖ ^ 2 =
      if x = y then 1 / 2 else 0 := fun x y => by
    have h1 : ((pairEquiv hq hι).symm (x, y)) q₁ = x := by simp [pairEquiv]
    have h2 : ((pairEquiv hq hι).symm (x, y)) q₂ = y := by simp [pairEquiv, Ne.symm hq]
    simp only [bellVector, h1, h2]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, sq, sqrt_two_inv_mul_self]
    · simp
  rw [← (pairEquiv hq hι).symm.sum_comp, Fintype.sum_prod_type]
  simp only [hv, Fin.sum_univ_two]
  norm_num

theorem operatorExtension_qubitState_bellVector (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂)
    {S : Finset ι} (h₁ : q₁ ∈ S) (h₂ : q₂ ∉ S) :
    operatorExtension S (qubitState (bellVector q₁ q₂) S) *ᵥ bellVector q₁ q₂ =
      ((1 / 2 : ℝ) : ℂ) • bellVector q₁ q₂ := by
  funext c
  have hext : ∀ d : ι → Fin 2, d q₁ = c q₁ → d q₂ = c q₂ → d = c := fun d h1 h2 =>
    funext fun i => by
      rcases hι i with rfl | rfl
      · exact h1
      · exact h2
  have hpw1 : ∀ d e : ι → Fin 2, S.piecewise d e q₁ = d q₁ := fun d e =>
    Finset.piecewise_eq_of_mem _ _ _ h₁
  have hpw2 : ∀ d e : ι → Fin 2, S.piecewise d e q₂ = e q₂ := fun d e =>
    Finset.piecewise_eq_of_notMem _ _ _ h₂
  rw [operatorExtension_qubitState_apply,
    Finset.sum_eq_single c (fun d _ hd => Finset.sum_eq_zero fun e _ => by
      split_ifs with hcond
      · have hd2 : d q₂ = c q₂ := hcond.1 q₂ h₂
        have he1 : e q₁ = c q₁ := hcond.2 q₁ h₁
        have hd1 : d q₁ ≠ c q₁ := fun h => hd (hext d h hd2)
        simp only [bellVector, hpw1, hpw2]
        split_ifs with k1 k2 k3 <;>
          first
          | exact absurd (k2.trans (k1.symm.trans he1)) hd1
          | simp
      · rfl) (by simp),
    Finset.sum_eq_single c (fun e _ he => by
      split_ifs with hcond
      · have he1 : e q₁ = c q₁ := hcond.2 q₁ h₁
        have he2 : e q₂ ≠ c q₂ := fun h => he (hext e he1 h)
        simp only [bellVector, hpw1, hpw2]
        split_ifs with k1 k2 k3 <;>
          first
          | exact absurd (k1.symm.trans (he1.trans k3)) he2
          | simp
      · rfl) (by simp)]
  rw [ite_eq_left ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
  have hcc : S.piecewise c c = c := funext fun i => by
    by_cases hi : i ∈ S
    · exact Finset.piecewise_eq_of_mem _ _ _ hi
    · exact Finset.piecewise_eq_of_notMem _ _ _ hi
  rw [hcc]
  simp only [bellVector, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, sqrt_two_inv_mul_self]
  · simp

theorem replicaOverlap_bellVector (hq : q₁ ≠ q₂) (hι : ∀ i, i = q₁ ∨ i = q₂)
    {S T : Finset ι} (h₂S : q₂ ∉ S) (h₂T : q₂ ∉ T) (a b : ℝ) :
    replicaOverlap (bellVector q₁ q₂) S T a b =
      (((if q₁ ∈ S then (1 / 2 : ℝ) else 1) ^ a * (if q₁ ∈ T then (1 / 2 : ℝ) else 1) ^ b : ℝ) :
        ℂ) := by
  have hn := sum_norm_sq_bellVector hq hι
  have hR : ∀ R : Finset ι, q₂ ∉ R →
      operatorExtension R (qubitState (bellVector q₁ q₂) R) *ᵥ bellVector q₁ q₂ =
        (((if q₁ ∈ R then (1 / 2 : ℝ) else 1) : ℝ) : ℂ) • bellVector q₁ q₂ := by
    intro R h₂
    by_cases h₁ : q₁ ∈ R
    · rw [ite_eq_left h₁]
      exact operatorExtension_qubitState_bellVector hq hι h₁ h₂
    · rw [ite_eq_right h₁, operatorExtension_qubitState_of_forall_notMem, hn]
      intro i
      rcases hι i with rfl | rfl
      · exact h₁
      · exact h₂
  rw [replicaOverlap_of_eigen (hR S h₂S) (hR T h₂T), star_dotProduct_self_eq, hn,
    Complex.ofReal_one, mul_one]

end Pair

end B0122
