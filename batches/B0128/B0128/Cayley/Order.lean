module

public import B0128.Statements.Main
public import B0128.Cayley.Level
public import B0082.Network.Counting
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.CharP
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

namespace B0128

open B0082 hiding Network
open B0073 hiding Network
open B0082.Network B0073.Network

open Matrix

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [hm : Fact (1 < m)]

omit [Fintype F] [DecidableEq F] in
theorem elementMatrix_pow (g : CongruenceElement F m) (k : ℕ) :
    elementMatrix (g ^ k) = elementMatrix g ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, elementMatrix_mul, ih, pow_succ]

omit [Fintype F] [DecidableEq F] in
theorem coeff_zero_sub_one (g : CongruenceElement F m) (i j : Fin 2) :
    Truncated.coeff 0 ((elementMatrix g - 1) i j) = 0 := by
  have h1 := congrFun (congrFun (coeffMatrix_zero_element g) i) j
  have h2 := congrFun (congrFun (coeffMatrix_zero_one (F := F) (m := m)
    (by have := hm.out; omega)) i) j
  simp only [coeffMatrix, Matrix.map_apply] at h1 h2
  rw [Matrix.sub_apply, Truncated.coeff_sub, elementMatrix, h1, h2, sub_self]

omit [Fintype F] in
theorem coeff_pow_sub_one (g : CongruenceElement F m) :
    ∀ k (i j : Fin 2), ∀ t < k, Truncated.coeff t (((elementMatrix g - 1) ^ k) i j) = 0 := by
  intro k
  induction k with
  | zero => intro i j t ht; omega
  | succ k ih =>
    intro i j t ht
    rcases Nat.lt_or_ge t m with htm | htm
    · rw [pow_succ, Matrix.mul_apply, Truncated.coeff_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Truncated.coeff_mul htm]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' := Finset.mem_antidiagonal.1 hx
      rcases Nat.lt_or_ge x.1 k with h1 | h1
      · rw [ih i l x.1 h1, zero_mul]
      · have h2 : x.2 = 0 := by omega
        rw [h2, coeff_zero_sub_one, mul_zero]
    · exact Truncated.coeff_of_le htm _

omit [Fintype F] in
theorem pow_sub_one_eq_zero (g : CongruenceElement F m) : (elementMatrix g - 1) ^ m = 0 := by
  ext i j
  refine Truncated.ext fun t ht => ?_
  rw [coeff_pow_sub_one g m i j t ht, Matrix.zero_apply, Truncated.coeff_zero]

omit [Fintype F] [DecidableEq F] in
theorem algebraMap_truncated_injective :
    Function.Injective (algebraMap F (Truncated F m)) := by
  intro a b hab
  have h := congrArg (Truncated.coeff 0) hab
  have e : ∀ c : F, algebraMap F (Truncated F m) c = Truncated.const c := fun _ => rfl
  rw [e, e, Truncated.coeff_const, Truncated.coeff_const,
    ite_eq_left ⟨by have := hm.out; omega, rfl⟩, ite_eq_left ⟨by have := hm.out; omega, rfl⟩] at h
  exact h

omit [Fintype F] in
theorem isPGroup_congruenceElement (p : ℕ) [Fact p.Prime] [CharP F p] :
    IsPGroup p (CongruenceElement F m) := by
  have : CharP (Truncated F m) p := charP_of_injective_algebraMap algebraMap_truncated_injective p
  intro g
  have hpow : ∀ e, e ≤ p ^ e := fun e => by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      have := (Fact.out : p.Prime).two_le
      have h1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by omega)
      nlinarith
  obtain ⟨e, he⟩ : ∃ e, m ≤ p ^ e := ⟨m, hpow m⟩
  refine ⟨e, elementMatrix_injective ?_⟩
  rw [elementMatrix_pow, elementMatrix_one]
  have hcomm : Commute (1 : Matrix (Fin 2) (Fin 2) (Truncated F m)) (elementMatrix g - 1) :=
    Commute.one_left _
  have := add_pow_char_pow_of_commute (p := p) (n := e) hcomm
  rw [add_sub_cancel, one_pow] at this
  rw [this, show p ^ e = m + (p ^ e - m) by omega, pow_add, pow_sub_one_eq_zero, zero_mul,
    add_zero]

omit [DecidableEq F] in
theorem card_congruenceElement_le_pow [Fintype (CongruenceElement F m)] :
    Fintype.card (CongruenceElement F m) ≤ Fintype.card F ^ (4 * m) := by
  classical
  have := Fintype.ofFinite (GL (Fin 2) (Truncated F m))
  have : Fintype (Truncated F m) := Fintype.ofFinite _
  have a1 : Fintype.card (CongruenceElement F m) ≤ Fintype.card (GL (Fin 2) (Truncated F m)) :=
    Fintype.card_subtype_le _
  have a2 : Fintype.card (GL (Fin 2) (Truncated F m)) ≤
      Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) :=
    Fintype.card_le_of_injective _ Units.val_injective
  have a3 : Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) =
      Fintype.card (Truncated F m) ^ 4 := by
    rw [show Fintype.card (Matrix (Fin 2) (Fin 2) (Truncated F m)) =
      Fintype.card (Fin 2 → Fin 2 → Truncated F m) from rfl]
    simp
    ring
  have a4 : Fintype.card (Truncated F m) ^ 4 ≤ (Fintype.card F ^ m) ^ 4 :=
    Nat.pow_le_pow_left card_truncated_le 4
  calc Fintype.card (CongruenceElement F m) ≤ (Fintype.card F ^ m) ^ 4 := by omega
    _ = Fintype.card F ^ (4 * m) := by ring

end B0128
