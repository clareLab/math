module

public import B0182.Range.ClassicalPhase
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

theorem IsOrbitPolynomial.two_pow (ht : ∀ v : V, 2 • v = 0)
    (hP : IsOrbitPolynomial V k P) :
    IsOrbitPolynomial V 0 (fun x => (2 : ℕ) ^ k • P x) := by
  induction k generalizing P with
  | zero => simpa
  | succ k ih =>
    have h := hP.prime_smul Nat.prime_two ht
    rw [show k + 1 + 1 - 2 = k by omega] at h
    simpa [pow_succ, mul_smul] using ih h

theorem isOrbitPolynomial_binary_product (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
    (ht : ∀ v : V, 2 • v = 0) {z : X} (hd : DenseRange (fun v : V => v +ᵥ z))
    {L : X → ZMod 2} (hl : IsLocallyConstant L)
    (ha : ∀ x, IsNonclassicalPoly 1 fun v : V => L (v +ᵥ x))
    (hP : IsOrbitPolynomial V k P) (h0 : ∀ x, (2 : ℕ) ^ (k + 1) • P x = 0) :
    IsOrbitPolynomial V (k + 1) (fun x => (L x).val • P x) := by
  have hlc (R : X → UnitAddCircle) (hr : IsLocallyConstant R) :
      IsLocallyConstant (fun x => (L x).val • R x) :=
    hl.comp₂ hr (fun a b => a.val • b)
  induction k generalizing P with
  | zero =>
    have he (x) : P x = P z := hP.eq_of_zero hd x
    have hz : (2 : ℕ) • P z = 0 := by simpa using h0 z
    refine ⟨hlc _ hP.1, fun x => ?_⟩
    obtain ⟨a, ha'⟩ := exists_toCircle (p := 2) hz
    convert (ha x).comp_hom ((toCircleHom 2).comp (AddMonoidHom.mulRight a)) using 1
    funext y
    dsimp only
    rw [he, ← ha']
    exact (toCircle_mul _ _).symm
  | succ k ih =>
    refine isOrbitPolynomial_succ (hlc _ hP.1) fun v => ?_
    have hD := IsOrbitPolynomial.difference hc hP v
    have h2 := hP.prime_smul Nat.prime_two ht
    rw [show k + 1 + 1 - 2 = k by omega] at h2
    have hS : IsOrbitPolynomial V k (fun x => P (v +ᵥ x) + P x) := by
      convert hD.add h2 using 1
      funext x
      rw [two_smul]
      abel
    have he (x) : (2 : ℕ) ^ (k + 1) • P (v +ᵥ x) = (2 : ℕ) ^ (k + 1) • P x :=
      ((IsOrbitPolynomial.two_pow ht hP).eq_of_zero hd _).trans
        ((IsOrbitPolynomial.two_pow ht hP).eq_of_zero hd _).symm
    have hL : ∀ x, L (v +ᵥ x) - L x = L (v +ᵥ z) - L z := by
      suffices ∀ x, (toCircle 2 (L (v +ᵥ x) - L x)) = toCircle 2 (L (v +ᵥ z) - L z) from
        fun x => toCircle_injective (this x)
      have hQ : IsOrbitPolynomial V 1 (fun x => toCircle 2 (L x)) :=
        ⟨hl.comp (toCircle 2), fun x => (ha x).comp_hom (toCircleHom 2)⟩
      intro x
      rw [toCircle_sub, toCircle_sub]
      exact (IsOrbitPolynomial.difference hc hQ v).eq_of_zero hd x
    by_cases h : L (v +ᵥ z) = L z
    · have hL' (x) : L (v +ᵥ x) = L x := sub_eq_zero.1 (by rw [hL, h, sub_self])
      simp_rw [hL', ← smul_sub]
      exact ih hD fun x => by rw [smul_sub, he, sub_self]
    · have hg := ih hS (fun x => by
        rw [smul_add, he, ← add_smul, ← two_mul, ← pow_succ', h0])
      have hu : IsOrbitPolynomial V (k + 1) (fun x => P (v +ᵥ x)) :=
        IsOrbitPolynomial.comp (hc v) (fun a x => vadd_comm v a x) hP
      convert hu.sub hg using 1
      funext x
      have hne : L (v +ᵥ x) ≠ L x := fun e => h (sub_eq_zero.1
        ((hL x).symm.trans (sub_eq_zero.2 e)))
      have hc' : ∀ a b : ZMod 2, a ≠ b → (a.val = 0 ∧ b.val = 1) ∨
          (a.val = 1 ∧ b.val = 0) := by decide
      rcases hc' _ _ hne with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]

end B0182
