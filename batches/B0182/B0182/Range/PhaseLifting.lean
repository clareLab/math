module

public import B0182.Range.PolynomialCorrection
public import B0182.Range.BinaryProduct

@[expose] public section

namespace B0182

open Finset Function B0057 B0057.Statements B0058

variable {V X : Type} [AddCommGroup V] [TopologicalSpace X] [AddAction V X]
  {P Q : X → UnitAddCircle} {d j k p : ℕ}

variable {T : X → X} {z : X} (hc : ∀ v : V, Continuous fun x : X => v +ᵥ x)
  (hd : DenseRange (fun v : V => v +ᵥ z)) (ht : ∀ v : V, p • v = 0)
  (hT : Continuous T) (hv : ∀ (v : V) x, T (v +ᵥ x) = v +ᵥ T x)
  (hfix : ∀ e < j, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)

theorem exists_classical_coordinate [hp : Fact p.Prime] (hQ : IsOrbitPolynomial V j Q)
    (ht : ∀ v : V, p • v = 0) (hd : DenseRange (fun v : V => v +ᵥ z))
    (hj : j ≤ p) {c : UnitAddCircle} (hne : c ≠ 0) (h0 : p • c = 0)
    (h : ∀ x, Q (T x) - Q x = c) :
    ∃ q : X → ZMod p, IsLocallyConstant q ∧ (∀ x, q (T x) + 1 = q x) ∧
      ∀ x, IsNonclassicalPoly j fun v : V => q (v +ᵥ x) := by
  obtain ⟨R, hR, hR0, hRT⟩ := exists_classical_correction ht hd hQ hj h0 h
  obtain ⟨q, hl, he, hq⟩ := exists_classicalPhase hR hR0
  obtain ⟨b, hb⟩ := exists_toCircle h0
  have hb0 : b ≠ 0 := fun h => hne (by rw [← hb, h, toCircle_zero])
  refine ⟨fun x => q x * -b⁻¹, hl.comp (· * -b⁻¹), fun x => ?_,
    fun x => (hq x).comp_hom (AddMonoidHom.mulRight _)⟩
  have hq' : q (T x) - q x = b := by
    apply toCircle_injective
    rw [toCircle_sub, he, he, hb, hRT]
  dsimp only
  rw [sub_eq_iff_eq_add.1 hq', add_mul, mul_neg b, mul_inv_cancel₀ hb0]
  ring

include hc hd hT hv in
theorem exists_binary_eigenphase (ht : ∀ v : V, (2 : ℕ) • v = 0)
    (hQ : IsOrbitPolynomial V 3 Q) {c : UnitAddCircle} (hne : c ≠ 0)
    (h0 : (2 : ℕ) • c = 0) (h : ∀ x, Q (T x) - Q x = c)
    (hP : IsOrbitPolynomial V 4 P)
    (hfix : ∀ e < 3, ∀ R, IsOrbitPolynomial V e R → ∀ x, R (T x) = R x)
    {t : UnitAddCircle} (hP' : ∀ x, P (T^[2] x) = P x + t) :
    ∃ b R, (2 : ℕ) • b = t ∧ IsOrbitPolynomial V 4 R ∧ ∀ x, R (T x) = R x + b := by
  let g := fun x => P (T x) - P x
  have hg : IsOrbitPolynomial V 1 g := isOrbitPolynomial_sub_of_fixed hc hT hv hfix hP
  have hgt := hfix 1 (by decide) g hg
  have hg2 (x) : (2 : ℕ) • g x = t := by
    have e : P (T (T x)) = P x + t := hP' x
    rw [two_smul]
    nth_rw 1 [← hgt x]
    unfold g
    rw [e]
    abel
  have hD := hg.sub (IsOrbitPolynomial.const V 1 (g z))
  have hz (x) : (2 : ℕ) • (g x - g z) = 0 := by rw [smul_sub, hg2, hg2, sub_self]
  obtain ⟨L, hl, he, hL⟩ := exists_classicalPhase hD hz
  have hlt (x) : L (T x) = L x := by
    apply toCircle_injective
    rw [he, he, hgt]
  have hLc (x) : (L x).val • c = g x - g z := by
    obtain ⟨a, ha⟩ := exists_toCircle h0
    have ha0 : a ≠ 0 := fun h => hne (by rw [← ha, h, toCircle_zero])
    have ha1 : a = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) a ha0
    rw [← ha, ← toCircle_mul, ha1, mul_one, he]
  let R := fun x => Q x - Q z
  have hr : IsOrbitPolynomial V 3 R := hQ.sub (IsOrbitPolynomial.const V _ _)
  have hr0 (x) : (2 : ℕ) ^ (3 + 1) • R x = 0 := by
    have h3 := (IsOrbitPolynomial.two_pow ht hr).eq_of_zero hd x
    have h3' : (2 : ℕ) ^ 3 • R x = 0 := by simpa [R] using h3
    rw [pow_succ', mul_smul, h3', smul_zero]
  have hu := isOrbitPolynomial_binary_product hc ht hd hl hL hr hr0
  refine ⟨g z, _, hg2 z, hP.sub hu, fun x => ?_⟩
  have hR (x) : R (T x) = R x + c := by
    unfold R
    rw [← h x]
    abel
  have hpx : P (T x) = P x + g x := by unfold g; abel
  rw [hlt, hR, smul_add, hLc, hpx]
  abel

end B0182
