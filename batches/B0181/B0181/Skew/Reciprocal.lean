module

public import B0181.Configuration.Reciprocal
public import B0181.Skew.GateCharacteristicSets
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Polynomial

section Monomials

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {Ω : Type} [Field Ω]
  [Algebra k Ω] [CharP Ω p] [Infinite Ω]

variable (k p Ω) in
def monomialElement (m : ℕ) (c : k) : additivePolynomialFractionRing k p Ω :=
  additivePolynomialFractionMap k p Ω (additivePolynomialHom k p Ω (monomial m c))

theorem monomialElement_mul (j m : ℕ) (c e : k) :
    monomialElement k p Ω j c * monomialElement k p Ω m e =
      monomialElement k p Ω (j + m) (c * e ^ p ^ j) := by
  rw [monomialElement, monomialElement, ← map_mul, ← additivePolynomialHom_twistedProduct,
    twistedProduct_monomial_monomial, monomialElement]

theorem monomialElement_add (m : ℕ) (c e : k) :
    monomialElement k p Ω m (c + e) = monomialElement k p Ω m c + monomialElement k p Ω m e := by
  simp only [monomialElement, map_add]

theorem monomialElement_zero_one : monomialElement k p Ω 0 1 = 1 := by
  rw [monomialElement, monomial_zero_left, additivePolynomialHom_C_one, map_one]

theorem eq_of_monomialElement_eq {m m' : ℕ} {c c' : k} (hc : c ≠ 0)
    (h : monomialElement k p Ω m c = monomialElement k p Ω m' c') : m = m' ∧ c = c' := by
  have h1 := additivePolynomialHom_injective (additivePolynomialFractionMap_injective h)
  rcases Polynomial.monomial_eq_monomial_iff.1 h1 with h2 | h2
  · exact h2
  · exact (hc h2.1).elim

theorem monomialElement_ne_zero {m : ℕ} {c : k} (hc : c ≠ 0) :
    monomialElement k p Ω m c ≠ 0 := by
  intro h
  have h1 : additivePolynomialHom k p Ω (monomial m c) = 0 :=
    additivePolynomialFractionMap_injective
      (h.trans (map_zero (additivePolynomialFractionMap k p Ω)).symm)
  rw [← map_zero (additivePolynomialHom k p Ω)] at h1
  exact hc ((monomial_eq_zero_iff c m).1 (additivePolynomialHom_injective h1))

end Monomials

section Forms

variable {n p : ℕ} [Fact p.Prime]

variable (n p) in
def formPolynomial (f : Finset (Fin (n + 1)) × ℕ) : MvPolynomial ℕ (ZMod p) :=
  ∑ i ∈ f.1, MvPolynomial.X (i : ℕ) +
    MvPolynomial.C ((f.2 : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹)

theorem formPolynomial_union {S S' : Finset (Fin (n + 1))} (h : Disjoint S S') (j j' : ℕ) :
    formPolynomial n p (S ∪ S', j + j') =
      formPolynomial n p (S, j) + formPolynomial n p (S', j') := by
  simp only [formPolynomial, Finset.sum_union h, Nat.cast_add, add_mul, map_add]
  ring

theorem formPolynomial_one (hp : ¬ p ∣ n + 1) : formPolynomial n p (∅, n + 1) = 1 := by
  have hN : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hp
  simp only [formPolynomial, Finset.sum_empty, zero_add]
  rw [mul_inv_cancel₀ hN, map_one]

theorem coeff_single_formPolynomial (f : Finset (Fin (n + 1)) × ℕ) (i : Fin (n + 1)) :
    (formPolynomial n p f).coeff (Finsupp.single (i : ℕ) 1) =
      if i ∈ f.1 then 1 else 0 := by
  have hC : (MvPolynomial.C (σ := ℕ) ((f.2 : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹)).coeff
      (Finsupp.single (i : ℕ) 1) = 0 := by
    rw [MvPolynomial.coeff_C, ite_eq_right]
    intro h
    have := congrArg (fun d : ℕ →₀ ℕ => d (i : ℕ)) h
    simp at this
  rw [formPolynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hC, add_zero,
    MvPolynomial.coeff_sum]
  have hX : ∀ j : Fin (n + 1), (MvPolynomial.X (R := ZMod p) (j : ℕ)).coeff
      (Finsupp.single (i : ℕ) 1) = if j = i then 1 else 0 := by
    intro j
    rw [MvPolynomial.coeff_X]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left (by rw [hji])]
    · rw [ite_eq_right hji, ite_eq_right]
      intro h
      have := congrArg (fun d : ℕ →₀ ℕ => d (j : ℕ)) h
      simp only [Finsupp.single_eq_same] at this
      rw [Finsupp.single_eq_of_ne (fun h' => hji (Fin.ext h'))] at this
      exact one_ne_zero this
  simp only [hX, Finset.sum_ite_eq']

theorem constantCoeff_formPolynomial (f : Finset (Fin (n + 1)) × ℕ) :
    (formPolynomial n p f).coeff 0 = (f.2 : ZMod p) * ((n + 1 : ℕ) : ZMod p)⁻¹ := by
  rw [formPolynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C, ite_eq_left rfl]
  simp

theorem eq_of_formPolynomial_eq (hp : ¬ p ∣ n + 1) {f f' : Finset (Fin (n + 1)) × ℕ}
    (h : formPolynomial n p f = formPolynomial n p f') :
    f.1 = f'.1 ∧ (f.2 : ZMod p) = f'.2 := by
  have hN : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hp
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrArg (fun Q : MvPolynomial ℕ (ZMod p) =>
      Q.coeff (Finsupp.single (i : ℕ) 1)) h
    rw [coeff_single_formPolynomial, coeff_single_formPolynomial] at hi
    by_cases h1 : i ∈ f.1 <;> by_cases h2 : i ∈ f'.1 <;> simp_all
  · have h0 := congrArg (fun Q : MvPolynomial ℕ (ZMod p) => Q.coeff 0) h
    rw [constantCoeff_formPolynomial, constantCoeff_formPolynomial] at h0
    exact mul_right_cancel₀ (inv_ne_zero hN) h0

end Forms

section Reciprocal

variable {n p : ℕ} [Fact p.Prime]

local notation "𝔽" => FractionRing (MvPolynomial ℕ (ZMod p))
local notation "𝕜" => AlgebraicClosure (FractionRing (MvPolynomial ℕ (ZMod p)))
local notation "𝕆" => FractionRing (MvPolynomial ℕ 𝕜)
local notation "𝔻" => additivePolynomialFractionRing 𝕜 p 𝕆

variable (p) in
def polynomialEmbedding : MvPolynomial ℕ (ZMod p) →+* 𝕜 :=
  (algebraMap 𝔽 𝕜).comp (algebraMap (MvPolynomial ℕ (ZMod p)) 𝔽)

theorem polynomialEmbedding_injective : Function.Injective (polynomialEmbedding p) :=
  (algebraMap 𝔽 𝕜).injective.comp (IsFractionRing.injective _ _)

variable (n p) in
def nameValue (r : ReciprocalName n) : 𝕜 := polynomialEmbedding p (formPolynomial n p r.form)

theorem nameValue_injective (hp : ¬ p ∣ n + 1) : Function.Injective (nameValue n p) := by
  intro r s h
  obtain ⟨h1, h2⟩ := eq_of_formPolynomial_eq hp (polynomialEmbedding_injective h)
  exact ReciprocalName.eq_of_form p hp h1 h2

theorem nameValue_one (hp : ¬ p ∣ n + 1) : nameValue n p .one = 1 := by
  rw [nameValue, ReciprocalName.form, formPolynomial_one hp, map_one]

theorem nameValue_ne_zero (hp : ¬ p ∣ n + 1) (r : ReciprocalName n) : nameValue n p r ≠ 0 := by
  intro h
  have h0 : formPolynomial n p r.form = formPolynomial n p (∅, 0) := by
    apply polynomialEmbedding_injective
    rw [← nameValue, h]
    simp [formPolynomial]
  obtain ⟨h1, h2⟩ := eq_of_formPolynomial_eq hp h0
  have hr : r = .one := by
    cases r with
    | one => rfl
    | parameter i => simp [ReciprocalName.form] at h1
    | shifted i => simp [ReciprocalName.form] at h1
    | star j => simp [ReciprocalName.form] at h1
    | initial j =>
      have := (Finset.mem_Iic (a := j.succ)).2 le_rfl
      simp only [ReciprocalName.form] at h1
      rw [h1] at this
      simp at this
    | terminal j =>
      have := (Finset.mem_Ici (a := j.castSucc)).2 le_rfl
      simp only [ReciprocalName.form] at h1
      rw [h1] at this
      simp at this
  subst hr
  simp only [ReciprocalName.form, Nat.cast_zero] at h2
  exact (show ((n + 1 : ℕ) : ZMod p) ≠ 0 by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hp) h2

theorem nameValue_sum (g : ReciprocalGate n) :
    nameValue n p (ReciprocalGate.sum g) =
      nameValue n p (ReciprocalGate.summand₁ g) + nameValue n p (ReciprocalGate.summand₂ g) := by
  rw [nameValue, ReciprocalGate.form_sum, formPolynomial_union (ReciprocalGate.disjoint_form g),
    map_add]
  rfl

variable (n) in
def ordinaryIndex (r : ReciprocalOrdinary n) : ℕ := (Fintype.equivFin (ReciprocalOrdinary n) r : ℕ)

theorem ordinaryIndex_injective : Function.Injective (ordinaryIndex n) := fun _ _ h =>
  (Fintype.equivFin (ReciprocalOrdinary n)).injective (Fin.ext h)

theorem one_lt_pow_ordinaryIndex (r : ReciprocalOrdinary n) :
    1 < p ^ (3 * ordinaryIndex n r + 1) :=
  Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt

variable (n p) in
def scalarRoot (r : ReciprocalOrdinary n) : 𝕜 :=
  (IsAlgClosed.exists_pow_nat_eq (nameValue n p r.1)
    (Nat.sub_pos_of_lt (one_lt_pow_ordinaryIndex (p := p) r))).choose

theorem scalarRoot_pow (r : ReciprocalOrdinary n) :
    scalarRoot n p r ^ (p ^ (3 * ordinaryIndex n r + 1) - 1) = nameValue n p r.1 :=
  (IsAlgClosed.exists_pow_nat_eq (nameValue n p r.1)
    (Nat.sub_pos_of_lt (one_lt_pow_ordinaryIndex (p := p) r))).choose_spec

theorem scalarRoot_pow_eq (r : ReciprocalOrdinary n) :
    scalarRoot n p r ^ p ^ (3 * ordinaryIndex n r + 1) = nameValue n p r.1 * scalarRoot n p r := by
  have h := one_lt_pow_ordinaryIndex (p := p) r
  conv_lhs => rw [← Nat.sub_add_cancel h.le, pow_succ]
  rw [scalarRoot_pow]

theorem scalarRoot_ne_zero (hp : ¬ p ∣ n + 1) (r : ReciprocalOrdinary n) :
    scalarRoot n p r ≠ 0 := by
  intro h
  have h1 := scalarRoot_pow (p := p) r
  rw [h, zero_pow (Nat.sub_pos_of_lt (one_lt_pow_ordinaryIndex (p := p) r)).ne'] at h1
  exact nameValue_ne_zero hp r.1 h1.symm

variable (n) in
def reciprocalExponent : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4) → ℕ
  | .inl _ => 0
  | .inr (r, i) =>
    ![3 * ordinaryIndex n r + 1, 3 * ordinaryIndex n r + 2, 6 * ordinaryIndex n r + 3,
      6 * ordinaryIndex n r + 3] i

variable (n p) in
def reciprocalCoefficient : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4) → 𝕜
  | .inl r => nameValue n p r
  | .inr (r, i) =>
    ![1, scalarRoot n p r, scalarRoot n p r ^ p ^ (3 * ordinaryIndex n r + 1),
      scalarRoot n p r] i

variable (n p) in
def reciprocalValue (x : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4)) : 𝔻 :=
  monomialElement 𝕜 p 𝕆 (reciprocalExponent n x) (reciprocalCoefficient n p x)

theorem reciprocalCoefficient_ne_zero (hp : ¬ p ∣ n + 1)
    (x : ReciprocalName n ⊕ (ReciprocalOrdinary n × Fin 4)) : reciprocalCoefficient n p x ≠ 0 := by
  rcases x with r | ⟨r, i⟩
  · exact nameValue_ne_zero hp r
  · have h := scalarRoot_ne_zero hp r
    fin_cases i <;> simp [reciprocalCoefficient, h]

theorem nameValue_ne_one (hp : ¬ p ∣ n + 1) (r : ReciprocalOrdinary n) :
    nameValue n p r.1 ≠ 1 := by
  rw [← nameValue_one hp]
  exact fun h => r.2 (nameValue_injective hp h)

theorem reciprocalValue_injective (hp : ¬ p ∣ n + 1) :
    Function.Injective (reciprocalValue n p) := by
  intro x y h
  obtain ⟨he, hc⟩ := eq_of_monomialElement_eq (reciprocalCoefficient_ne_zero hp x) h
  rcases x with r | ⟨r, i⟩ <;> rcases y with r' | ⟨r', i'⟩
  · exact congrArg Sum.inl (nameValue_injective hp hc)
  · fin_cases i' <;> simp [reciprocalExponent] at he
  · fin_cases i <;> simp [reciprocalExponent] at he
  · have hb := scalarRoot_ne_zero hp r
    have key : ordinaryIndex n r = ordinaryIndex n r' → r = r' := fun h' =>
      ordinaryIndex_injective h'
    have hr : r = r' := by
      apply key
      fin_cases i <;> fin_cases i' <;> simp [reciprocalExponent] at he <;> omega
    subst r'
    have hne : scalarRoot n p r ^ p ^ (3 * ordinaryIndex n r + 1) ≠ scalarRoot n p r := by
      rw [scalarRoot_pow_eq]
      exact fun heq => nameValue_ne_one hp r (mul_right_cancel₀ hb (heq.trans (one_mul _).symm))
    fin_cases i <;> fin_cases i' <;> first
      | rfl
      | (solve | simp [reciprocalExponent] at he)
      | (simp [reciprocalExponent] at he; omega)
      | exact (hne hc).elim
      | exact (hne hc.symm).elim

theorem isGateValuation_reciprocalValue (hp : ¬ p ∣ n + 1) :
    IsGateValuation (reciprocalSystem n) (reciprocalValue n p) := by
  refine ⟨reciprocalValue_injective hp, fun x =>
    monomialElement_ne_zero (reciprocalCoefficient_ne_zero hp x), ?_, ?_, ?_⟩
  · simp only [reciprocalSystem, reciprocalValue, reciprocalExponent, reciprocalCoefficient,
      nameValue_one hp, monomialElement_zero_one]
  · intro g
    simp only [reciprocalSystem, reciprocalValue, reciprocalExponent, reciprocalCoefficient,
      nameValue_sum, monomialElement_add]
  · rintro ⟨r, i⟩
    fin_cases i <;>
      simp [reciprocalSystem, reciprocalValue, reciprocalExponent, reciprocalCoefficient,
        monomialElement_mul, scalarRoot_pow_eq] <;> congr 1 <;> omega

theorem mem_characteristicSets_reciprocal (hp : ¬ p ∣ n + 1) {m : ℕ}
    (e : ReciprocalPoint n ≃ Fin m) {N : Matroid (Fin m)}
    (hN : N = (matroidOfLines (reciprocalSystem n).lines
      (GateSystem.isPartialLinearSpace_lines (reciprocalSystem_isAdmissible n))).mapEquiv e) :
    p ∈ algebraicCharacteristicSet N ∧ p ∈ algebraicCharacteristicSet N✶ ∧
      p ∈ flockCharacteristicSet N :=
  mem_characteristicSets_of_isGateValuation (reciprocalSystem_isAdmissible n)
    (isGateValuation_reciprocalValue hp) e hN

end Reciprocal

end B0181
