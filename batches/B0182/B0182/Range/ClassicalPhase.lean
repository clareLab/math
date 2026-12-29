module

public import B0182.Range.Circle
public import B0182.Range.OrbitPolynomial

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

theorem exists_phase_root (hp : 0 < p) (a : UnitAddCircle) :
    ∃ b : UnitAddCircle, p • b = a := by
  induction a using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨((x / p : ℝ) : UnitAddCircle), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

theorem affine_of_isNonclassicalPoly_one {A : Type} [AddCommGroup A] {f : V → A}
    (h : IsNonclassicalPoly 1 f) : ∃ L : V →+ A, ∀ x, f x = L x + f 0 := by
  have he (v x : V) : f (x + v) - f x = f v - f 0 := by
    have e := eq_of_isNonclassicalPoly_zero ((isNonclassicalPoly_succ_iff _).1 h v) x 0
    simpa [fwdDiff] using e
  refine ⟨⟨⟨fun x => f x - f 0, sub_self _⟩, ?_⟩, fun x => (sub_add_cancel _ _).symm⟩
  intro x y
  change f (x + y) - f 0 = f x - f 0 + (f y - f 0)
  rw [← he y x]
  abel

variable [hp : Fact p.Prime]

theorem exists_classicalPhase (hP : IsOrbitPolynomial V k P) (h0 : ∀ x, p • P x = 0) :
    ∃ q : X → ZMod p, IsLocallyConstant q ∧ (∀ x, toCircle p (q x) = P x) ∧
      ∀ x, IsNonclassicalPoly k fun v : V => q (v +ᵥ x) := by
  let q := invFun (toCircle p) ∘ P
  have e (x) : toCircle p (q x) = P x := invFun_eq (exists_toCircle (h0 x))
  refine ⟨q, hP.1.comp _, e, fun x a y => (toCircle_eq_zero_iff _).1 ?_⟩
  rw [← toCircleHom_apply, cubeDiff_eq_mixedDiff, ← mixedDiff_comp_hom]
  simp only [toCircleHom_apply, e, ← cubeDiff_eq_mixedDiff]
  exact hP.2 x a y

theorem exists_invariant_root {T : X → X} (hP : IsOrbitPolynomial V 1 P)
    (h0 : ∀ x, p • P x = 0) (ht : ∀ x, P (T x) = P x) :
    ∃ R, IsOrbitPolynomial V p R ∧ (∀ x, p • R x = P x) ∧ ∀ x, R (T x) = R x := by
  obtain ⟨q, hl, he, hq⟩ := exists_classicalPhase hP h0
  let R := fun x => circleDiv p 2 (q x).val
  refine ⟨R, ⟨hl.comp (fun a => circleDiv p 2 a.val), fun x => ?_⟩, fun x => ?_, fun x => ?_⟩
  · obtain ⟨L, hL⟩ := affine_of_isNonclassicalPoly_one (hq x)
    have h := (hasPadicDegree_val (p := p)).isNonclassicalPoly hp.out.pos 1
    have h1 := hp.out.pos
    rw [show 1 + 1 * (p - 1) = p by omega] at h
    convert h.comp_add L (q ((0 : V) +ᵥ x)) using 1
    funext y
    unfold R
    rw [hL y]
  · exact (nsmul_circleDiv hp.out.pos 1 _).trans ((toCircle_eq_circleDiv p (q x)).symm.trans
      (he x))
  · have e := toCircle_injective (p := p) ((he (T x)).trans ((ht x).trans (he x).symm))
    simp [R, e]

theorem exists_classical_correction (ht : ∀ v : V, p • v = 0) {z : X}
    (hd : DenseRange (fun v : V => v +ᵥ z)) {T : X → X} (hP : IsOrbitPolynomial V j P)
    (hj : j ≤ p) {c : UnitAddCircle} (hc : p • c = 0) (he : ∀ x, P (T x) - P x = c) :
    ∃ Q, IsOrbitPolynomial V j Q ∧ (∀ x, p • Q x = 0) ∧ ∀ x, Q (T x) - Q x = c := by
  let A := fun x => P x - P z
  have hA : IsOrbitPolynomial V j A := hP.sub (IsOrbitPolynomial.const _ _ _)
  have heA (x) : A (T x) - A x = c := by simp [A, he]
  have h := hA.prime_smul hp.out ht
  rcases hj.eq_or_lt with hj' | hlt
  · subst j
    have ht' (x) : p • A (T x) = p • A x := by
      rw [← sub_eq_zero, ← smul_sub, heA, hc]
    have h1 := h.mono (by omega : p + 1 - p ≤ 1)
    have h2 := h1.prime_smul hp.out ht
    have hp2 := hp.out.two_le
    rw [show 1 + 1 - p = 0 by omega] at h2
    have h0 (x) : p • p • A x = 0 := by simpa [A] using h2.eq_of_zero hd x
    obtain ⟨R, hR, hR0, hRT⟩ := exists_invariant_root h1 h0 ht'
    refine ⟨_, hA.sub hR, fun x => ?_, fun x => ?_⟩
    · rw [smul_sub, hR0, sub_self]
    · rw [hRT, sub_sub_sub_cancel_right, heA]
  · rw [Nat.sub_eq_zero_of_le hlt] at h
    exact ⟨A, hA, fun x => by simpa [A] using h.eq_of_zero hd x, heA⟩

end B0182
