module

public import B0060.Basic.Parity
public import B0060.Statements.Main
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

@[expose] public section

namespace B0060

open Statements Matrix

section Triple

variable {R : Type*} [Ring R]

structure CommutingTriple (a b c ε : R) : Prop where
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  prod : a * b * c = ε

theorem commutingTriple_of {a b c : R} (hab : Commute a b) (ha : a * a = 1) (hb : b * b = 1)
    (h : a * b = c) : CommutingTriple a b c 1 := by
  subst h
  refine ⟨hab, (Commute.refl a).mul_right hab, hab.symm.mul_right (Commute.refl b), ?_⟩
  calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * (a * b) * b := by rw [← hab.eq]
    _ = 1 := by rw [← mul_assoc a a b, ha, one_mul, hb]

theorem commutingTriple_of_neg {a b c : R} (hab : Commute a b) (ha : a * a = 1) (hb : b * b = 1)
    (h : a * b = -c) : CommutingTriple a b c (-1) := by
  have hc : c = -(a * b) := by rw [h, neg_neg]
  have h1 := commutingTriple_of hab ha hb rfl
  subst hc
  exact ⟨hab, h1.ac.neg_right, h1.bc.neg_right, by rw [mul_neg, h1.prod]⟩

end Triple

section TwoByTwo

variable {R : Type*} [Ring R]

theorem star_fin_two [StarRing R] (a b c d : R) :
    star !![a, b; c, d] = !![star a, star c; star b, star d] := by
  ext x y
  fin_cases x <;> fin_cases y <;> rfl

theorem isSelfAdjoint_fin_two [StarRing R] {a b c d : R} (ha : star a = a) (hb : star b = c)
    (hc : star c = b) (hd : star d = d) : IsSelfAdjoint !![a, b; c, d] := by
  show star _ = _
  rw [star_fin_two]
  simp only [ha, hb, hc, hd]

theorem diag_two_mul (a b : R) : !![a, 0; 0, a] * !![b, 0; 0, b] = !![a * b, 0; 0, a * b] := by
  rw [mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add]

theorem diag_two_zero : !![(0 : R), 0; 0, 0] = 0 := by
  ext x y
  fin_cases x <;> fin_cases y <;> rfl

theorem diag_two_neg (a : R) : !![-a, 0; 0, -a] = -!![a, 0; 0, a] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp

theorem halfProj_diag_two [Algebra ℂ R] (a : R) (b : Bool) :
    halfProj !![a, 0; 0, a] b = !![halfProj a b, 0; 0, halfProj a b] := by
  ext x y
  fin_cases x <;> fin_cases y <;> simp [halfProj]

theorem diag_two_sq {a : R} (h : a * a = 1) : !![a, 0; 0, a] * !![a, 0; 0, a] = 1 := by
  rw [diag_two_mul, h, one_fin_two]

theorem diag_two_sa [StarRing R] {a : R} (h : IsSelfAdjoint a) : IsSelfAdjoint !![a, 0; 0, a] :=
  isSelfAdjoint_fin_two h.star_eq (star_zero R) (star_zero R) h.star_eq

theorem diag_two_commute {a b : R} (h : Commute a b) :
    Commute !![a, 0; 0, a] !![b, 0; 0, b] := by
  show _ * _ = _ * _
  rw [diag_two_mul, diag_two_mul, h.eq]

theorem flip_sa [StarRing R] : IsSelfAdjoint !![(0 : R), 1; 1, 0] :=
  isSelfAdjoint_fin_two (star_zero R) (star_one R) (star_one R) (star_zero R)

theorem flip_sq : !![(0 : R), 1; 1, 0] * !![0, 1; 1, 0] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, add_zero, zero_add, mul_one]

structure ConjData [StarRing R] (i j k : R) : Prop where
  hi : IsSelfAdjoint i
  hj : IsSelfAdjoint j
  hk : IsSelfAdjoint k
  ii : i * i = 1
  jj : j * j = 1
  kk : k * k = 1
  ijk : i * j * i = k
  jk : j * k = k * j

namespace ConjData

variable [StarRing R] {i j k : R} (h : ConjData i j k)
include h

theorem ij_eq_ki : i * j = k * i := by
  calc i * j = i * j * (i * i) := by rw [h.ii, mul_one]
    _ = i * j * i * i := by simp only [mul_assoc]
    _ = k * i := by rw [h.ijk]

theorem ji_eq_ik : j * i = i * k := by
  calc j * i = i * i * (j * i) := by rw [h.ii, one_mul]
    _ = i * (i * j * i) := by simp only [mul_assoc]
    _ = i * k := by rw [h.ijk]

theorem i_comm_jk : i * (j * k) = j * k * i := by
  calc i * (j * k) = i * j * k := (mul_assoc _ _ _).symm
    _ = k * i * k := by rw [h.ij_eq_ki]
    _ = k * (i * k) := mul_assoc _ _ _
    _ = k * (j * i) := by rw [h.ji_eq_ik]
    _ = k * j * i := (mul_assoc _ _ _).symm
    _ = j * k * i := by rw [h.jk]

theorem jk_mul_self : j * k * (j * k) = 1 := by
  calc j * k * (j * k) = j * (k * j) * k := by simp only [mul_assoc]
    _ = j * (j * k) * k := by rw [h.jk]
    _ = 1 := by rw [← mul_assoc j j k, h.jj, one_mul, h.kk]

theorem j_mul_i_mul_jk : j * (i * (j * k)) = i * j := by
  calc j * (i * (j * k)) = j * i * (j * k) := (mul_assoc _ _ _).symm
    _ = i * k * (j * k) := by rw [h.ji_eq_ik]
    _ = i * (k * j * k) := by simp only [mul_assoc]
    _ = i * (j * k * k) := by rw [h.jk]
    _ = i * j := by rw [mul_assoc j k k, h.kk, mul_one]

theorem ijk_mul_j : i * (j * k) * j = j * i := by
  calc i * (j * k) * j = j * k * i * j := by rw [h.i_comm_jk]
    _ = j * (k * (i * j)) := by simp only [mul_assoc]
    _ = j * (k * (k * i)) := by rw [h.ij_eq_ki]
    _ = j * i := by rw [← mul_assoc k k i, h.kk, one_mul]

theorem ijk_mul_self : i * (j * k) * (i * (j * k)) = 1 := by
  calc i * (j * k) * (i * (j * k)) = i * (j * k * (i * (j * k))) := mul_assoc _ _ _
    _ = i * (j * k * (j * k * i)) := by rw [h.i_comm_jk]
    _ = i * i := by rw [← mul_assoc (j * k) (j * k) i, h.jk_mul_self, one_mul]
    _ = 1 := h.ii

theorem jk_mul_ijk : j * k * (i * (j * k)) = i := by
  rw [h.i_comm_jk, ← mul_assoc, h.jk_mul_self, one_mul]

theorem star_ji : star (j * i) = i * j := by rw [star_mul, h.hi.star_eq, h.hj.star_eq]

theorem star_ij : star (i * j) = j * i := by rw [star_mul, h.hi.star_eq, h.hj.star_eq]

theorem star_jk : star (j * k) = j * k := by rw [star_mul, h.hj.star_eq, h.hk.star_eq, h.jk]

theorem star_ijk : star (i * (j * k)) = i * (j * k) := by
  rw [star_mul, h.star_jk, h.hi.star_eq, h.i_comm_jk]

theorem sa₁ : IsSelfAdjoint !![0, i; i, 0] :=
  isSelfAdjoint_fin_two (star_zero R) h.hi.star_eq h.hi.star_eq (star_zero R)

theorem sa₃ : IsSelfAdjoint !![0, j; j, 0] :=
  isSelfAdjoint_fin_two (star_zero R) h.hj.star_eq h.hj.star_eq (star_zero R)

theorem sa₄ : IsSelfAdjoint !![0, j * i; i * j, 0] :=
  isSelfAdjoint_fin_two (star_zero R) h.star_ji h.star_ij (star_zero R)

theorem sa₅ : IsSelfAdjoint !![i * (j * k), 0; 0, i] :=
  isSelfAdjoint_fin_two h.star_ijk (star_zero R) (star_zero R) h.hi.star_eq

theorem sa₆ : IsSelfAdjoint !![j * k, 0; 0, (1 : R)] :=
  isSelfAdjoint_fin_two h.star_jk (star_zero R) (star_zero R) (star_one R)

theorem sa₇ : IsSelfAdjoint !![j, 0; 0, k] :=
  isSelfAdjoint_fin_two h.hj.star_eq (star_zero R) (star_zero R) h.hk.star_eq

theorem sq₁ : !![0, i; i, 0] * !![0, i; i, 0] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.ii]

theorem sq₃ : !![0, j; j, 0] * !![0, j; j, 0] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.jj]

theorem sq₄ : !![0, j * i; i * j, 0] * !![0, j * i; i * j, 0] = 1 := by
  have f1 : j * i * (i * j) = 1 := by rw [mul_assoc, ← mul_assoc i i j, h.ii, one_mul, h.jj]
  have f2 : i * j * (j * i) = 1 := by rw [mul_assoc, ← mul_assoc j j i, h.jj, one_mul, h.ii]
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, f1, f2]

theorem sq₅ : !![i * (j * k), 0; 0, i] * !![i * (j * k), 0; 0, i] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.ijk_mul_self, h.ii]

theorem sq₆ : !![j * k, 0; 0, (1 : R)] * !![j * k, 0; 0, 1] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.jk_mul_self, mul_one]

theorem sq₇ : !![j, 0; 0, k] * !![j, 0; 0, k] = 1 := by
  rw [mul_fin_two, one_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h.jj, h.kk]

theorem t₀ : CommutingTriple !![0, i; i, 0] !![(0 : R), 1; 1, 0] !![i, 0; 0, i] 1 := by
  refine commutingTriple_of ?_ h.sq₁ flip_sq ?_
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · rw [mul_fin_two]
    simp only [mul_zero, add_zero, zero_add, mul_one]

theorem t₁ : CommutingTriple !![(0 : R), 1; 1, 0] !![0, j; j, 0] !![j, 0; 0, j] 1 := by
  refine commutingTriple_of ?_ flip_sq h.sq₃ ?_
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · rw [mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]

theorem t₂ : CommutingTriple !![0, j; j, 0] !![i * (j * k), 0; 0, i] !![0, j * i; i * j, 0] 1 := by
  refine commutingTriple_of ?_ h.sq₃ h.sq₅ ?_
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, h.j_mul_i_mul_jk, h.ijk_mul_j]
  · rw [mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, h.j_mul_i_mul_jk]

theorem t₃ :
    CommutingTriple !![i * (j * k), 0; 0, i] !![j * k, 0; 0, (1 : R)] !![i, 0; 0, i] 1 := by
  have f4 : i * (j * k) * (j * k) = i := by rw [mul_assoc, h.jk_mul_self, mul_one]
  refine commutingTriple_of ?_ h.sq₅ h.sq₆ ?_
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, f4, h.jk_mul_ijk]
  · rw [mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, f4]

theorem t₄ : CommutingTriple !![0, i; i, 0] !![0, j * i; i * j, 0] !![j, 0; 0, k] 1 := by
  have f6 : i * (i * j) = j := by rw [← mul_assoc, h.ii, one_mul]
  have f7 : i * (j * i) = k := by rw [← mul_assoc, h.ijk]
  have f8 : j * i * i = j := by rw [mul_assoc, h.ii, mul_one]
  refine commutingTriple_of ?_ h.sq₁ h.sq₄ ?_
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, f6, f7, f8, h.ijk]
  · rw [mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, f6, f7]

theorem t₅ : Commute !![j, 0; 0, k] !![j * k, 0; 0, (1 : R)] ∧
    !![j, 0; 0, k] * !![j * k, 0; 0, (1 : R)] = !![k, 0; 0, k] := by
  have f9 : j * (j * k) = k := by rw [← mul_assoc, h.jj, one_mul]
  have f10 : j * k * j = k := by rw [h.jk, mul_assoc, h.jj, mul_one]
  refine ⟨?_, ?_⟩
  · show _ * _ = _ * _
    rw [mul_fin_two, mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, f9, f10]
  · rw [mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one, f9]

end ConjData

def conjY (i j k : R) : Fin 7 → Matrix (Fin 2) (Fin 2) R :=
  ![!![0, i; i, 0], !![0, 1; 1, 0], !![0, j; j, 0], !![0, j * i; i * j, 0],
    !![i * (j * k), 0; 0, i], !![j * k, 0; 0, 1], !![j, 0; 0, k]]

theorem ConjData.conjY_sa [StarRing R] {i j k : R} (h : ConjData i j k) (l : Fin 7) :
    IsSelfAdjoint (conjY i j k l) := by
  fin_cases l
  exacts [h.sa₁, flip_sa, h.sa₃, h.sa₄, h.sa₅, h.sa₆, h.sa₇]

theorem ConjData.conjY_sq [StarRing R] {i j k : R} (h : ConjData i j k) (l : Fin 7) :
    conjY i j k l * conjY i j k l = 1 := by
  fin_cases l
  exacts [h.sq₁, flip_sq, h.sq₃, h.sq₄, h.sq₅, h.sq₆, h.sq₇]

end TwoByTwo

section Builder

theorem I3_commute_of {S : Type*} [Ring S] (Y : I3Var → S) (hpq : Commute (Y .p) (Y .q))
    (hpr : Commute (Y .p) (Y .r)) (hqr : Commute (Y .q) (Y .r))
    (hpar : ∀ m l, CommutingTriple (Y (I3.scope (.par m l) 0)) (Y (I3.scope (.par m l) 1))
      (Y (I3.scope (.par m l) 2)) (if (decide (m = 2) && decide (l = 5)) then -1 else 1))
    (γ : I3Con) (i j : Fin 3) : Commute (Y (I3.scope γ i)) (Y (I3.scope γ j)) := by
  cases γ with
  | one =>
    fin_cases i <;> fin_cases j
    all_goals try first | exact Commute.refl _ | exact hpq | exact hpr | exact hqr
    all_goals first | exact hpq.symm | exact hpr.symm | exact hqr.symm
  | par m l =>
    have h := hpar m l
    fin_cases i <;> fin_cases j
    all_goals try first | exact Commute.refl _ | exact h.ab | exact h.ac | exact h.bc
    all_goals first | exact h.ab.symm | exact h.ac.symm | exact h.bc.symm

theorem I3_isSolution_of {S : Type*} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (Y : I3Var → S) (hsa : ∀ w, IsSelfAdjoint (Y w))
    (hsq : ∀ w, Y w * Y w = 1)
    (hone : ∀ t : Fin 3 → Bool, t ∉ I3.allowed .one →
      halfProj (Y .p) (t 0) * (halfProj (Y .q) (t 1) * halfProj (Y .r) (t 2)) = 0)
    (hpq : Commute (Y .p) (Y .q)) (hpr : Commute (Y .p) (Y .r)) (hqr : Commute (Y .q) (Y .r))
    (hpar : ∀ m l, CommutingTriple (Y (I3.scope (.par m l) 0)) (Y (I3.scope (.par m l) 1))
      (Y (I3.scope (.par m l) 2)) (if (decide (m = 2) && decide (l = 5)) then -1 else 1)) :
    IsSolution I₃ (fun w b => halfProj (Y w) b) := by
  have hcomm := I3_commute_of Y hpq hpr hqr hpar
  have key : ∀ (γ : I3Con) (t : Fin 3 → Bool), t ∉ I3.allowed γ →
      halfProj (Y (I3.scope γ 0)) (t 0) *
        (halfProj (Y (I3.scope γ 1)) (t 1) * halfProj (Y (I3.scope γ 2)) (t 2)) = 0 := by
    intro γ t hn
    cases γ with
    | one => exact hone t hn
    | par m l =>
      exact halfProj_prod_eq_zero (fun k => Y (I3.scope (.par m l) k)) (hcomm (.par m l))
        (fun _ => hsq _) _ (hpar m l).prod (t 0) (t 1) (t 2)
        fun hx => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨fun w b => halfProj_proj (hsa w) (hsq w) b, fun w => ?_, fun γ i j a b => ?_,
    fun γ t ht => ?_⟩
  · show ∑ b : Bool, halfProj (Y w) b = 1
    rw [Fintype.sum_bool, add_comm, halfProj_add]
  · exact halfProj_commute_halfProj (hcomm γ i j) a b
  · change (List.ofFn (n := 3) fun i => halfProj (Y (I3.scope γ i)) (t i)).prod = 0
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    exact key γ t ht

end Builder

section ThreeByThree

variable {B : Type*} [Ring B]

def projP : Matrix (Fin 3) (Fin 3) B := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

def projQ : Matrix (Fin 3) (Fin 3) B := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

def projR : Matrix (Fin 3) (Fin 3) B := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def swap12 : Matrix (Fin 3) (Fin 3) B := !![0, 1, 0; 1, 0, 0; 0, 0, 1]

def swap13 : Matrix (Fin 3) (Fin 3) B := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

def cuntzSwap [StarRing B] (t₀ t₁ : B) : Matrix (Fin 3) (Fin 3) B :=
  !![0, star t₀, star t₁; t₀, 0, 0; t₁, 0, 0]

theorem projP_sa [StarRing B] : IsSelfAdjoint (projP : Matrix (Fin 3) (Fin 3) B) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, Matrix.star_apply]

theorem projQ_sa [StarRing B] : IsSelfAdjoint (projQ : Matrix (Fin 3) (Fin 3) B) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projQ, Matrix.star_apply]

theorem projR_sa [StarRing B] : IsSelfAdjoint (projR : Matrix (Fin 3) (Fin 3) B) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projR, Matrix.star_apply]

theorem swap12_sa [StarRing B] : IsSelfAdjoint (swap12 : Matrix (Fin 3) (Fin 3) B) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap12, Matrix.star_apply]

theorem swap13_sa [StarRing B] : IsSelfAdjoint (swap13 : Matrix (Fin 3) (Fin 3) B) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap13, Matrix.star_apply]

theorem cuntzSwap_sa [StarRing B] (t₀ t₁ : B) : IsSelfAdjoint (cuntzSwap t₀ t₁) := by
  show star _ = _
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cuntzSwap, Matrix.star_apply]

theorem projP_idem : (projP : Matrix (Fin 3) (Fin 3) B) * projP = projP := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, Matrix.mul_apply, Fin.sum_univ_three]

theorem projQ_idem : (projQ : Matrix (Fin 3) (Fin 3) B) * projQ = projQ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projQ, Matrix.mul_apply, Fin.sum_univ_three]

theorem projR_idem : (projR : Matrix (Fin 3) (Fin 3) B) * projR = projR := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projR, Matrix.mul_apply, Fin.sum_univ_three]

theorem projP_projQ : (projP : Matrix (Fin 3) (Fin 3) B) * projQ = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, projQ, Matrix.mul_apply, Fin.sum_univ_three]

theorem projQ_projP : (projQ : Matrix (Fin 3) (Fin 3) B) * projP = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, projQ, Matrix.mul_apply, Fin.sum_univ_three]

theorem projP_projR : (projP : Matrix (Fin 3) (Fin 3) B) * projR = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, projR, Matrix.mul_apply, Fin.sum_univ_three]

theorem projR_projP : (projR : Matrix (Fin 3) (Fin 3) B) * projP = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, projR, Matrix.mul_apply, Fin.sum_univ_three]

theorem projQ_projR : (projQ : Matrix (Fin 3) (Fin 3) B) * projR = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projQ, projR, Matrix.mul_apply, Fin.sum_univ_three]

theorem projR_projQ : (projR : Matrix (Fin 3) (Fin 3) B) * projQ = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projQ, projR, Matrix.mul_apply, Fin.sum_univ_three]

theorem proj_sum : (projP : Matrix (Fin 3) (Fin 3) B) + projQ + projR = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [projP, projQ, projR]

theorem swap12_sq : (swap12 : Matrix (Fin 3) (Fin 3) B) * swap12 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap12, Matrix.mul_apply, Fin.sum_univ_three]

theorem swap13_sq : (swap13 : Matrix (Fin 3) (Fin 3) B) * swap13 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap13, Matrix.mul_apply, Fin.sum_univ_three]

theorem swap12_conj : (swap12 : Matrix (Fin 3) (Fin 3) B) * projP * swap12 = projQ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap12, projP, projQ, Matrix.mul_apply,
    Fin.sum_univ_three]

theorem swap13_conj : (swap13 : Matrix (Fin 3) (Fin 3) B) * projP * swap13 = projR := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [swap13, projP, projR, Matrix.mul_apply,
    Fin.sum_univ_three]

theorem cuntzSwap_sq [StarRing B] {t₀ t₁ : B} (h₀₀ : t₀ * star t₀ = 1)
    (h₁₁ : t₁ * star t₁ = 1) (h₀₁ : t₀ * star t₁ = 0) (h₁₀ : t₁ * star t₀ = 0)
    (hs : star t₀ * t₀ + star t₁ * t₁ = 1) : cuntzSwap t₀ t₁ * cuntzSwap t₀ t₁ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cuntzSwap, Matrix.mul_apply, Fin.sum_univ_three, h₀₀, h₁₁,
    h₀₁, h₁₀, hs]

theorem cuntzSwap_conj [StarRing B] {t₀ t₁ : B} (h₀₀ : t₀ * star t₀ = 1)
    (h₁₁ : t₁ * star t₁ = 1) (h₀₁ : t₀ * star t₁ = 0) (h₁₀ : t₁ * star t₀ = 0) :
    cuntzSwap t₀ t₁ * projP * cuntzSwap t₀ t₁ = projQ + projR := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cuntzSwap, projP, projQ, projR, Matrix.mul_apply,
    Fin.sum_univ_three, h₀₀, h₁₁, h₀₁, h₁₀]

end ThreeByThree

section Reflections

variable {S : Type*} [Ring S]

theorem refl_sa [StarRing S] {P : S} (hP : IsSelfAdjoint P) : IsSelfAdjoint (1 - (P + P)) := by
  show star _ = _
  rw [star_sub, star_one, star_add, hP.star_eq]

theorem refl_sq {P : S} (hP : P * P = P) : (1 - (P + P)) * (1 - (P + P)) = 1 := by
  have h : (1 - (P + P)) * (1 - (P + P)) = 1 - 4 * P + 4 * (P * P) := by noncomm_ring
  rw [h, hP, sub_add_cancel]

theorem refl_commute {P Q : S} (h : Commute P Q) : Commute (1 - (P + P)) (1 - (Q + Q)) := by
  have hPX : Commute P (1 - (Q + Q)) := (Commute.one_right P).sub_right (h.add_right h)
  exact (Commute.one_left _).sub_left (hPX.add_left hPX)

theorem refl_conj {i P : S} (hi : i * i = 1) :
    i * (1 - (P + P)) * i = 1 - (i * P * i + i * P * i) := by
  have h : i * (1 - (P + P)) * i = i * i - (i * P * i + i * P * i) := by noncomm_ring
  rw [h, hi]

theorem commute_of_mul_eq_zero {P Q : S} (h1 : P * Q = 0) (h2 : Q * P = 0) : Commute P Q := by
  show P * Q = Q * P
  rw [h1, h2]

variable [Algebra ℂ S]

theorem halfProj_refl_true (P : S) : halfProj (1 - (P + P)) true = P := by
  simp only [halfProj, sgn, ↓reduceIte]
  module

theorem halfProj_refl_false (P : S) : halfProj (1 - (P + P)) false = 1 - P := by
  simp only [halfProj, sgn, Bool.false_eq_true, ↓reduceIte]
  module

theorem exactly_one {P Q R : S} (hP : P * P = P) (hPQ : P * Q = 0) (hPR : P * R = 0)
    (hQR : Q * R = 0) (hsum : P + Q + R = 1) (a b d : Bool)
    (hn : ![a, b, d] ∉ I3.allowed .one) :
    halfProj (1 - (P + P)) a * (halfProj (1 - (Q + Q)) b * halfProj (1 - (R + R)) d) = 0 := by
  have hQR' : (1 - Q) * (1 - R) = P := by
    have h : (1 - Q) * (1 - R) = 1 - Q - R + Q * R := by noncomm_ring
    rw [h, hQR, add_zero, ← hsum]
    abel
  cases a <;> cases b <;> cases d <;>
    simp only [halfProj_refl_true, halfProj_refl_false]
  · rw [hQR', sub_mul, one_mul, hP, sub_self]
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · rw [hQR, mul_zero]
  · exact absurd (by decide) hn
  · rw [sub_mul, one_mul, hQR, sub_zero, hPR]
  · rw [mul_sub, mul_one, hQR, sub_zero, hPQ]
  · rw [hQR, mul_zero]

end Reflections

section Solution

variable {B : Type*} [Ring B] [StarRing B]

def I3refl : Matrix (Fin 3) (Fin 3) B := 1 - (projP + projP)

def I3swap (t₀ t₁ : B) : Fin 3 → Matrix (Fin 3) (Fin 3) B := ![swap12, swap13, cuntzSwap t₀ t₁]

def I3target : Fin 3 → Matrix (Fin 3) (Fin 3) B :=
  ![1 - (projQ + projQ), 1 - (projR + projR), -(1 - (projP + projP))]

def I3reflection (t₀ t₁ : B) : I3Var → Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) B)
  | .p => !![I3refl, 0; 0, I3refl]
  | .q => !![I3target 0, 0; 0, I3target 0]
  | .r => !![I3target 1, 0; 0, I3target 1]
  | .i m => !![I3swap t₀ t₁ m, 0; 0, I3swap t₀ t₁ m]
  | .y m l => conjY (I3swap t₀ t₁ m) I3refl (I3target m) l

theorem I3_conjData {t₀ t₁ : B} (h₀₀ : t₀ * star t₀ = 1) (h₁₁ : t₁ * star t₁ = 1)
    (h₀₁ : t₀ * star t₁ = 0) (h₁₀ : t₁ * star t₀ = 0) (hs : star t₀ * t₀ + star t₁ * t₁ = 1)
    (m : Fin 3) :
    ConjData (I3swap t₀ t₁ m) (I3refl : Matrix (Fin 3) (Fin 3) B) (I3target m) := by
  have hJsa : IsSelfAdjoint (I3refl : Matrix (Fin 3) (Fin 3) B) := refl_sa projP_sa
  have hJsq : (I3refl : Matrix (Fin 3) (Fin 3) B) * I3refl = 1 := refl_sq projP_idem
  fin_cases m
  · refine ⟨swap12_sa, hJsa, refl_sa projQ_sa, swap12_sq, hJsq, refl_sq projQ_idem, ?_,
      (refl_commute (commute_of_mul_eq_zero projP_projQ projQ_projP)).eq⟩
    show swap12 * (1 - (projP + projP)) * swap12 = 1 - (projQ + projQ)
    rw [refl_conj swap12_sq, swap12_conj]
  · refine ⟨swap13_sa, hJsa, refl_sa projR_sa, swap13_sq, hJsq, refl_sq projR_idem, ?_,
      (refl_commute (commute_of_mul_eq_zero projP_projR projR_projP)).eq⟩
    show swap13 * (1 - (projP + projP)) * swap13 = 1 - (projR + projR)
    rw [refl_conj swap13_sq, swap13_conj]
  · refine ⟨cuntzSwap_sa t₀ t₁, hJsa, hJsa.neg, cuntzSwap_sq h₀₀ h₁₁ h₀₁ h₁₀ hs, hJsq, ?_, ?_,
      ?_⟩
    · show (-I3refl : Matrix (Fin 3) (Fin 3) B) * -I3refl = 1
      rw [neg_mul_neg, hJsq]
    · show cuntzSwap t₀ t₁ * (1 - (projP + projP)) * cuntzSwap t₀ t₁ = -(1 - (projP + projP))
      rw [refl_conj (cuntzSwap_sq h₀₀ h₁₁ h₀₁ h₁₀ hs), cuntzSwap_conj h₀₀ h₁₁ h₀₁ h₁₀]
      have hQR : (projQ : Matrix (Fin 3) (Fin 3) B) + projR = 1 - projP := by
        rw [← proj_sum]
        abel
      rw [hQR]
      abel
    · show (I3refl : Matrix (Fin 3) (Fin 3) B) * -I3refl = -I3refl * I3refl
      rw [mul_neg, neg_mul]

theorem I3_solution_of_cuntz [Algebra ℂ B] [StarModule ℂ B] {t₀ t₁ : B}
    (h₀₀ : t₀ * star t₀ = 1) (h₁₁ : t₁ * star t₁ = 1) (h₀₁ : t₀ * star t₁ = 0)
    (h₁₀ : t₁ * star t₀ = 0) (hs : star t₀ * t₀ + star t₁ * t₁ = 1) :
    IsSolution I₃ (fun w b => halfProj (I3reflection t₀ t₁ w) b) := by
  have hd := I3_conjData h₀₀ h₁₁ h₀₁ h₁₀ hs
  have hJsa : IsSelfAdjoint (I3refl : Matrix (Fin 3) (Fin 3) B) := refl_sa projP_sa
  have hJsq : (I3refl : Matrix (Fin 3) (Fin 3) B) * I3refl = 1 := refl_sq projP_idem
  refine I3_isSolution_of (I3reflection t₀ t₁) (fun w => ?_) (fun w => ?_) (fun t ht => ?_)
    (diag_two_commute (hd 0).jk) (diag_two_commute (hd 1).jk)
    (diag_two_commute (refl_commute (commute_of_mul_eq_zero projQ_projR projR_projQ)))
    (fun m l => ?_)
  · cases w with
    | p => exact diag_two_sa hJsa
    | q => exact diag_two_sa (hd 0).hk
    | r => exact diag_two_sa (hd 1).hk
    | i m => exact diag_two_sa (hd m).hi
    | y m l => exact (hd m).conjY_sa l
  · cases w with
    | p => exact diag_two_sq hJsq
    | q => exact diag_two_sq (hd 0).kk
    | r => exact diag_two_sq (hd 1).kk
    | i m => exact diag_two_sq (hd m).ii
    | y m l => exact (hd m).conjY_sq l
  · obtain ⟨a, b, d, rfl⟩ : ∃ a b d, t = ![a, b, d] :=
      ⟨t 0, t 1, t 2, by funext x; fin_cases x <;> rfl⟩
    show halfProj !![I3refl, 0; 0, I3refl] a * (halfProj !![I3target 0, 0; 0, I3target 0] b *
      halfProj !![I3target 1, 0; 0, I3target 1] d) = 0
    rw [halfProj_diag_two, halfProj_diag_two, halfProj_diag_two, diag_two_mul, diag_two_mul]
    have h := exactly_one (P := (projP : Matrix (Fin 3) (Fin 3) B)) (Q := projQ) (R := projR)
      projP_idem projP_projQ projP_projR projQ_projR proj_sum a b d ht
    change halfProj I3refl a * (halfProj (I3target 0) b * halfProj (I3target 1) d) = 0 at h
    rw [h, diag_two_zero]
  · fin_cases m <;> fin_cases l
    exacts [(hd 0).t₀, (hd 0).t₁, (hd 0).t₂, (hd 0).t₃, (hd 0).t₄,
      commutingTriple_of (hd 0).t₅.1 (hd 0).sq₇ (hd 0).sq₆ (hd 0).t₅.2,
      (hd 1).t₀, (hd 1).t₁, (hd 1).t₂, (hd 1).t₃, (hd 1).t₄,
      commutingTriple_of (hd 1).t₅.1 (hd 1).sq₇ (hd 1).sq₆ (hd 1).t₅.2,
      (hd 2).t₀, (hd 2).t₁, (hd 2).t₂, (hd 2).t₃, (hd 2).t₄,
      commutingTriple_of_neg (hd 2).t₅.1 (hd 2).sq₇ (hd 2).sq₆ ((hd 2).t₅.2.trans (diag_two_neg _))]

end Solution

end B0060
