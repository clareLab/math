module

public import B0060.Statements.Main
public import B0127.Positivity.State
public import Mathlib.Topology.Algebra.StarSubalgebra

@[expose] public section

namespace B0127

open MonoidAlgebra FreeStarAlgebra Filter Topology B0060.Statements
open scoped ComplexOrder InnerProductSpace

variable {W : Type} {ρs : Set (FreeStarAlgebra W)}

namespace State

variable (φ : FreeStarAlgebra W →ₗ[ℂ] ℂ) (hφ : ∀ c ∈ quadraticModule ⊤ ρs true, 0 ≤ φ c)
  (hstar : ∀ a, φ (star a) = star (φ a))
include hφ hstar

theorem map_word_commutator (s s' : List W) :
    φ (word s * word s' - word s' * word s) = 0 := by
  set w := φ (word s * word s' - word s' * word s)
  have hu : ∀ u : ℕ, 0 ≤ Complex.I ^ u * w + star (Complex.I ^ u * w) := fun u => by
    have h := hφ _ (quadraticModule.generator_mem (Or.inr (Or.inr ⟨rfl, u, s, s', rfl⟩)))
    rwa [map_add, hstar, map_smul, smul_eq_mul] at h
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  rw [pow_zero, one_mul] at h0
  rw [pow_one] at h1
  rw [Complex.I_sq, neg_one_mul, star_neg, ← neg_add, neg_nonneg] at h2
  rw [pow_succ, Complex.I_sq, neg_one_mul, neg_mul, star_neg, ← neg_add, neg_nonneg] at h3
  have e0 := le_antisymm h2 h0
  have e1 := le_antisymm h3 h1
  apply Complex.ext
  · have := congrArg Complex.re e0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
    simp only [Complex.zero_re]
    linarith
  · have := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re, Complex.mul_re,
      Complex.I_re, Complex.I_im] at this
    simp only [Complex.zero_im]
    linarith

theorem map_mul_comm (a b : FreeStarAlgebra W) : φ (a * b) = φ (b * a) := by
  have hw : ∀ (s : List W) (b : FreeStarAlgebra W), φ (word s * b) = φ (b * word s) :=
    fun s b => by
      induction b using induction_word with
      | zero => rw [mul_zero, zero_mul]
      | add x y hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
      | smul_word c s' =>
        have hc := map_word_commutator φ hφ hstar s s'
        rw [map_sub, sub_eq_zero] at hc
        rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hc]
  induction a using induction_word with
  | zero => rw [zero_mul, mul_zero]
  | add x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
  | smul_word c s => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hw]

universe w

variable (hidem : ∀ w, gen w * gen w - gen w ∈ ρs)

noncomputable def traceAlg : StarSubalgebra ℂ ((toBoundedState φ hφ hstar hidem).GNS.{w} →L[ℂ]
    (toBoundedState φ hφ hstar hidem).GNS.{w}) :=
  (toBoundedState φ hφ hstar hidem).rep.{w}.range.topologicalClosure

instance : IsClosed (traceAlg.{w} φ hφ hstar hidem : Set ((toBoundedState φ hφ hstar hidem).GNS.{w}
    →L[ℂ] (toBoundedState φ hφ hstar hidem).GNS.{w})) :=
  StarSubalgebra.isClosed_topologicalClosure _

noncomputable instance : CStarAlgebra (traceAlg.{w} φ hφ hstar hidem) :=
  StarSubalgebra.cstarAlgebra _

theorem rep_mem_traceAlg (a : FreeStarAlgebra W) :
    (toBoundedState φ hφ hstar hidem).rep.{w} a ∈ traceAlg.{w} φ hφ hstar hidem :=
  StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩

noncomputable def traceRep : FreeStarAlgebra W →⋆ₐ[ℂ] traceAlg.{w} φ hφ hstar hidem :=
  (toBoundedState φ hφ hstar hidem).rep.{w}.codRestrict _ (rep_mem_traceAlg φ hφ hstar hidem)

noncomputable def vectorTrace : traceAlg.{w} φ hφ hstar hidem →ₗ[ℂ] ℂ where
  toFun T := ⟪(toBoundedState φ hφ hstar hidem).cyclicVector.{w},
    T.1
      (toBoundedState φ hφ hstar hidem).cyclicVector.{w}⟫_ℂ
  map_add' S T := by simp [inner_add_right]
  map_smul' c T := by simp [inner_smul_right]

theorem vectorTrace_traceRep (a : FreeStarAlgebra W) :
    vectorTrace φ hφ hstar hidem (traceRep.{w} φ hφ hstar hidem a) = φ a :=
  (toBoundedState φ hφ hstar hidem).inner_cyclicVector a

theorem vectorTrace_star_mul_self (T : traceAlg.{w} φ hφ hstar hidem) :
    vectorTrace φ hφ hstar hidem (star T * T) =
      ((‖T.1
        (toBoundedState φ hφ hstar hidem).cyclicVector‖ ^ 2 : ℝ) : ℂ) := by
  show ⟪_, (star T.1) (T.1 _)⟫_ℂ = _
  rw [ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem vectorTrace_mul_comm (S T : traceAlg.{w} φ hφ hstar hidem) :
    vectorTrace φ hφ hstar hidem (S * T) = vectorTrace φ hφ hstar hidem (T * S) := by
  set s := toBoundedState φ hφ hstar hidem
  set ξ := s.cyclicVector.{w}
  have key : ∀ X ∈ closure (s.rep.{w}.range : Set (s.GNS.{w} →L[ℂ] s.GNS.{w})),
      ∀ Y ∈ closure (s.rep.{w}.range : Set (s.GNS.{w} →L[ℂ] s.GNS.{w})),
        ⟪ξ, (X * Y) ξ⟫_ℂ = ⟪ξ, (Y * X) ξ⟫_ℂ := by
    refine eqOn_closure₂' ?_ (fun X => by fun_prop) (fun Y => by fun_prop) (fun X => by fun_prop)
      (fun Y => by fun_prop)
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    show ⟪ξ, (s.rep a * s.rep b) ξ⟫_ℂ = ⟪ξ, (s.rep b * s.rep a) ξ⟫_ℂ
    rw [← map_mul, ← map_mul, s.inner_cyclicVector, s.inner_cyclicVector]
    exact map_mul_comm φ hφ hstar a b
  have hS : S.1 ∈ closure (s.rep.{w}.range : Set (s.GNS.{w} →L[ℂ] s.GNS.{w})) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    exact S.2
  have hT : T.1 ∈ closure (s.rep.{w}.range : Set (s.GNS.{w} →L[ℂ] s.GNS.{w})) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    exact T.2
  exact key _ hS _ hT

theorem eq_zero_of_vectorTrace (T : traceAlg.{w} φ hφ hstar hidem)
    (hT : vectorTrace φ hφ hstar hidem (star T * T) = 0) : T = 0 := by
  set s := toBoundedState φ hφ hstar hidem
  set ξ := s.cyclicVector.{w}
  have hzero : ∀ S : traceAlg.{w} φ hφ hstar hidem,
      vectorTrace φ hφ hstar hidem (star S * S) = 0 →
        S.1 ξ = 0 := fun S hS => by
    rw [vectorTrace_star_mul_self] at hS
    have : ‖S.1 ξ‖ ^ 2 = 0 := by exact_mod_cast hS
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  have hstarT : (star T.1) ξ = 0 := by
    have h := hzero (star T) (by rw [star_star, vectorTrace_mul_comm, hT])
    exact h
  have hb : ∀ b : FreeStarAlgebra W, T.1 (s.rep b ξ) = 0 :=
    fun b => by
      set S := T * traceRep.{w} φ hφ hstar hidem b
      have h1 : vectorTrace φ hφ hstar hidem (star S * S) = 0 := by
        rw [vectorTrace_mul_comm, show S * star S = star (star S) * star S by rw [star_star],
          vectorTrace_star_mul_self]
        have e : (star S).1 ξ =
            star (s.rep b) (star T.1 ξ) := by
          show (star (T.1 * s.rep b)) ξ = _
          rw [star_mul]
          rfl
        rw [e, hstarT, map_zero, norm_zero]
        simp
      have h2 := hzero S h1
      simpa [S, traceRep] using h2
  ext x
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih y =>
    have e : ((y : BoundedState.PreGNS.{w} s) : s.GNS.{w}) = s.rep (s.ofPreGNS y) ξ := by
      show _ = s.rep (s.ofPreGNS y) ((s.toPreGNS.{w} 1 : BoundedState.PreGNS.{w} s) : s.GNS.{w})
      rw [s.rep_apply_coe, BoundedState.leftMul_apply, BoundedState.ofPreGNS_toPreGNS, mul_one,
        BoundedState.toPreGNS_ofPreGNS]
    rw [e, hb]
    rfl

theorem faithfulTraceModel_traceAlg (hφ1 : φ 1 = 1) :
    faithfulTraceModel (traceAlg.{w} φ hφ hstar hidem) := by
  have h1 : vectorTrace φ hφ hstar hidem 1 = 1 := by
    rw [← map_one (traceRep.{w} φ hφ hstar hidem), vectorTrace_traceRep, hφ1]
  refine ⟨⟨⟨1, 0, fun h => ?_⟩⟩, vectorTrace φ hφ hstar hidem, ⟨h1, fun T => ?_,
    vectorTrace_mul_comm φ hφ hstar hidem⟩, eq_zero_of_vectorTrace φ hφ hstar hidem⟩
  · rw [h, map_zero] at h1
    exact zero_ne_one h1
  · rw [vectorTrace_star_mul_self]
    exact Complex.zero_le_real.mpr (sq_nonneg _)

end State

end B0127
