module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace B0103

open Finset

abbrev CyclicProduct (p : ℕ) {n : ℕ} (e : Fin n → ℕ) : Type :=
  (i : Fin n) → ZMod (p ^ e i)

def HasDegreeAtMost {A B : Type*} [AddCommGroup A] [AddCommGroup B] (k : ℕ) (P : A → B) :
    Prop :=
  ∀ (h : Fin (k + 1) → A) (x : A), (List.ofFn h).foldr fwdDiff P x = 0

def binomialIndices (p : ℕ) {n : ℕ} (e : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => range (p ^ e i)).erase 0

noncomputable def binomialMap (p : ℕ) {n : ℕ} (e r : Fin n → ℕ) (x : CyclicProduct p e) :
    UnitAddCircle :=
  (((∏ i, (x i).val.choose (r i) : ℕ) : ℝ) / p : ℝ)

def layerWeight (p : ℕ) {n : ℕ} (e r : Fin n → ℕ) (v : ℕ) : ℕ :=
  univ.sup fun i =>
    if 0 < r i ∧ e i - Nat.log p (r i) ≤ v then (p - 1) * p ^ Nat.log p (r i) else 0

def rootDegree (p : ℕ) {n : ℕ} (e r : Fin n → ℕ) (R : ℕ) : ℕ :=
  ∑ i, r i + ∑ v ∈ Ico 1 R, layerWeight p e r v

def orderExponent (p : ℕ) {n : ℕ} (e r : Fin n → ℕ) (k : ℕ) : ℕ :=
  Nat.findGreatest (fun R => rootDegree p e r R ≤ k) (k + univ.sup e)

noncomputable def augmentationIdeal (A : Type*) [AddCommGroup A] :
    Ideal (AddMonoidAlgebra ℤ A) :=
  RingHom.ker (AddMonoidAlgebra.lift ℤ ℤ A 1)

abbrev augmentationQuotient (A : Type*) [AddCommGroup A] (a b : ℕ) : Type _ :=
  ↥(augmentationIdeal A ^ a).toAddSubgroup ⧸
    (augmentationIdeal A ^ b).toAddSubgroup.addSubgroupOf (augmentationIdeal A ^ a).toAddSubgroup

/-- R0240 Least degree of p-power roots of non-classical polynomials on finite abelian groups: let p
  be a prime, 1 ≤ e_1 ≤ … ≤ e_n, G = ℤ/p^{e_1} × ⋯ × ℤ/p^{e_n}, K a finite abelian group, R ≥ 1 and
  λ_r ∈ ℤ/p for the r ∈ ℕ^n \ {0} with r_i < p^{e_i}, not all zero; the least k such that some
  non-classical polynomial Q : G × K → ℝ/ℤ of degree at most k satisfies p^{R-1}Q(x, y) = Σ_r λ_r
  b_r(x), where b_r(x) = p^{-1} ∏_i C(x_i, r_i) for 0 ≤ x_i < p^{e_i}, is the largest D_R(r) = Σ_i
  r_i + Σ_{v=1}^{R-1} w_v(r) over the r with λ_r ≠ 0, where w_v(r) is the largest (p-1)p^{a_i} over
  the i with r_i > 0 and e_i - a_i ≤ v (0 if there is none) and a_i = ⌊log_p r_i⌋ -/
def LeastRootDegreeFiniteAbelian : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, 1 ≤ e i) → Monotone e →
    ∀ (K : Type) [AddCommGroup K] [Finite K] (R : ℕ), 1 ≤ R →
    ∀ lam : (Fin n → ℕ) → ZMod p, (∃ r ∈ binomialIndices p e, lam r ≠ 0) →
      IsLeast {k : ℕ | ∃ Q : CyclicProduct p e × K → UnitAddCircle, HasDegreeAtMost k Q ∧
          p ^ (R - 1) • Q =
            fun z => ∑ r ∈ binomialIndices p e, (lam r).val • binomialMap p e r z.1}
        (((binomialIndices p e).filter fun r => lam r ≠ 0).sup fun r => rootDegree p e r R)

/-- R0241 Structure of non-classical polynomials of bounded degree on finite abelian p-groups and of
  the augmentation quotients I/I^{k+1}: let p be a prime, 1 ≤ e_1 ≤ … ≤ e_n, G = ℤ/p^{e_1} × ⋯ ×
  ℤ/p^{e_n} and k ≥ 0; for the r ∈ ℕ^n \ {0} with r_i < p^{e_i} let b_r(x) = p^{-1} ∏_i C(x_i, r_i)
  for 0 ≤ x_i < p^{e_i}, let D_R(r) = Σ_i r_i + Σ_{v=1}^{R-1} w_v(r), where w_v(r) is the largest
  (p-1)p^{a_i} over the i with r_i > 0 and e_i - a_i ≤ v (0 if there is none) and a_i = ⌊log_p r_i⌋,
  and let l_k(r) be the largest R ≥ 1 with D_R(r) ≤ k (0 if there is none); there are non-classical
  polynomials Q_r : G → ℝ/ℤ of degree at most k with Q_r(0) = 0, of additive order p^{l_k(r)}, with
  p^{l_k(r)-1}Q_r = b_r when l_k(r) ≥ 1, such that every non-classical polynomial P : G → ℝ/ℤ of
  degree at most k with P(0) = 0 is Σ_r A_r Q_r for unique integers 0 ≤ A_r < p^{l_k(r)}, and such
  that for every m ≥ 1, every non-classical polynomial P : G → ℝ/ℤ of degree at most k and all
  integers A_r ≥ 0 with P - P(0) = Σ_r A_r Q_r, P = mS for some non-classical polynomial S : G → ℝ/ℤ
  of degree at most k if and only if p^{min(v_p(m), l_k(r))} divides A_r for every r; and, with I
  the augmentation ideal of ℤ[G], I/I^{k+1} is isomorphic to the product of the ℤ/p^{l_k(r)} over
  these r -/
def StructureOfPolynomialMaps : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (n : ℕ) (e : Fin n → ℕ), (∀ i, 1 ≤ e i) → Monotone e → ∀ k : ℕ,
    (∃ Q : (Fin n → ℕ) → CyclicProduct p e → UnitAddCircle,
      (∀ r ∈ binomialIndices p e, HasDegreeAtMost k (Q r) ∧ Q r 0 = 0 ∧
        addOrderOf (Q r) = p ^ orderExponent p e r k ∧
        (1 ≤ orderExponent p e r k →
          p ^ (orderExponent p e r k - 1) • Q r = binomialMap p e r)) ∧
      (∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P → P 0 = 0 →
        ∃! A : (Fin n → ℕ) → ℕ, (∀ r ∉ binomialIndices p e, A r = 0) ∧
          (∀ r ∈ binomialIndices p e, A r < p ^ orderExponent p e r k) ∧
          P = ∑ r ∈ binomialIndices p e, A r • Q r) ∧
      ∀ m : ℕ, 1 ≤ m → ∀ P : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k P →
        ∀ A : (Fin n → ℕ) → ℕ, (P - fun _ => P 0) = ∑ r ∈ binomialIndices p e, A r • Q r →
          ((∃ S : CyclicProduct p e → UnitAddCircle, HasDegreeAtMost k S ∧ m • S = P) ↔
            ∀ r ∈ binomialIndices p e, p ^ min (padicValNat p m) (orderExponent p e r k) ∣ A r)) ∧
    Nonempty (augmentationQuotient (CyclicProduct p e) 1 (k + 1) ≃+
      ((r : binomialIndices p e) → ZMod (p ^ orderExponent p e r k)))

end B0103
