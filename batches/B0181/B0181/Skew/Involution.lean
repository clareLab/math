module

public import B0181.Skew.Rows
public import B0181.Representation.OppositeDual

@[expose] public section

noncomputable section

open B0178

namespace B0181

open Polynomial OreLocalization MulOpposite

theorem linearIndependent_map_ringEquiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B)
    {ι : Type} [Finite ι] {m : ℕ} {w : ι → Fin m → A} (h : LinearIndependent A w) :
    LinearIndependent B (fun i j => e (w i j)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have h' := h (fun i => e.symm (g i)) (by
    funext j
    apply e.injective
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [map_sum, map_zero]
    simpa only [map_mul, RingEquiv.apply_symm_apply] using this) i
  simpa using congrArg e h'

theorem linearIndependent_map_ringEquiv_iff {A B : Type} [Ring A] [Ring B] (e : A ≃+* B)
    {ι : Type} [Finite ι] {m : ℕ} (w : ι → Fin m → A) :
    LinearIndependent B (fun i j => e (w i j)) ↔ LinearIndependent A w :=
  ⟨fun h => by simpa using linearIndependent_map_ringEquiv e.symm h,
    linearIndependent_map_ringEquiv e⟩

theorem mul_inv_eq_inv_mul_of_mul_eq {D : Type} [DivisionRing D] {a b c : D} (ha : a ≠ 0)
    (h : a * b = c * a) : b * a⁻¹ = a⁻¹ * c := by
  calc b * a⁻¹ = a⁻¹ * (a * b) * a⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
    _ = a⁻¹ * c := by rw [h, mul_assoc, mul_assoc, mul_inv_cancel₀ ha, mul_one]

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Ω : Type} [Field Ω] [Algebra k Ω] [CharP Ω p]

local notation "𝓡" => additivePolynomialRing k p Ω

variable (k p Ω) in
def additivePolynomialHom : k[X] →+ 𝓡 where
  toFun Q := ⟨additivePolynomialMap k p Ω Q, additivePolynomialMap_mem Q⟩
  map_zero' := Subtype.ext additivePolynomialMap_zero
  map_add' F U := Subtype.ext (additivePolynomialMap_add F U)

theorem additivePolynomialHom_twistedProduct (F U : k[X]) :
    additivePolynomialHom k p Ω (twistedProduct p F U) =
      additivePolynomialHom k p Ω U * additivePolynomialHom k p Ω F :=
  Subtype.ext (additivePolynomialMap_twistedProduct F U)

theorem additivePolynomialHom_surjective :
    Function.Surjective (additivePolynomialHom k p Ω) := fun r => by
  obtain ⟨Q, hQ⟩ := exists_additivePolynomial r
  exact ⟨Q, Subtype.ext hQ⟩

theorem additivePolynomialHom_C_one : additivePolynomialHom k p Ω (C 1) = 1 :=
  Subtype.ext additivePolynomialMap_one

theorem twistedProduct_monomial_monomial (n j : ℕ) (e c : k) :
    twistedProduct p (monomial n e) (monomial j c) = monomial (j + n) (c * e ^ p ^ j) := by
  rw [twistedProduct_monomial, Polynomial.map_monomial, iterateFrobenius_def, X_pow_mul_monomial,
    smul_monomial, smul_eq_mul, Nat.add_comm]

variable (k p Ω) in
def scalarElement (c : k) : 𝓡 := additivePolynomialHom k p Ω (monomial 0 c)

variable (k p Ω) in
def frobeniusElement : 𝓡 := additivePolynomialHom k p Ω (monomial 1 1)

theorem scalarElement_zero : scalarElement k p Ω 0 = 0 := by
  simp only [scalarElement, map_zero]

theorem scalarElement_add (a b : k) :
    scalarElement k p Ω (a + b) = scalarElement k p Ω a + scalarElement k p Ω b := by
  simp only [scalarElement, map_add]

theorem scalarElement_one : scalarElement k p Ω 1 = 1 := by
  rw [scalarElement, monomial_zero_left, additivePolynomialHom_C_one]

theorem scalarElement_mul (a b : k) :
    scalarElement k p Ω a * scalarElement k p Ω b = scalarElement k p Ω (a * b) := by
  simp only [scalarElement]
  rw [← additivePolynomialHom_twistedProduct, twistedProduct_monomial_monomial, pow_zero,
    pow_one, Nat.add_zero]

theorem additivePolynomialHom_monomial (n : ℕ) (c : k) :
    additivePolynomialHom k p Ω (monomial n c) =
      scalarElement k p Ω c * frobeniusElement k p Ω ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    rfl
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ← ih, frobeniusElement, ← additivePolynomialHom_twistedProduct,
      twistedProduct_monomial_monomial, one_pow, mul_one]

theorem frobeniusElement_pow_mul (j : ℕ) (c : k) :
    frobeniusElement k p Ω ^ j * scalarElement k p Ω c =
      scalarElement k p Ω (c ^ p ^ j) * frobeniusElement k p Ω ^ j := by
  have h1 := additivePolynomialHom_monomial (p := p) (Ω := Ω) j (1 : k)
  rw [scalarElement_one, one_mul] at h1
  rw [← additivePolynomialHom_monomial, ← h1, scalarElement,
    ← additivePolynomialHom_twistedProduct, twistedProduct_monomial_monomial, one_mul,
    Nat.add_zero]

variable [Infinite Ω]

local notation "𝓓" => additivePolynomialFractionRing k p Ω
local notation "φ" => additivePolynomialFractionMap k p Ω

theorem additivePolynomialHom_injective : Function.Injective (additivePolynomialHom k p Ω) := by
  rw [injective_iff_map_eq_zero]
  intro Q h
  exact additivePolynomialMap_eq_zero_iff.1 (congrArg Subtype.val h)

theorem frobeniusElement_ne_zero : φ (frobeniusElement k p Ω) ≠ 0 := by
  intro h
  have h1 : frobeniusElement k p Ω = 0 :=
    additivePolynomialFractionMap_injective (h.trans (map_zero φ).symm)
  rw [frobeniusElement, ← map_zero (additivePolynomialHom k p Ω)] at h1
  exact one_ne_zero ((monomial_eq_zero_iff 1 1).1 (additivePolynomialHom_injective h1))

variable (k p Ω) in
def involutionValue (Q : k[X]) : 𝓓 :=
  Q.sum fun n a => (φ (frobeniusElement k p Ω) ^ n)⁻¹ * φ (scalarElement k p Ω a)

theorem involutionValue_add (F U : k[X]) :
    involutionValue k p Ω (F + U) = involutionValue k p Ω F + involutionValue k p Ω U := by
  rw [involutionValue, sum_add_index]
  · rfl
  · intro n
    simp only [scalarElement_zero, map_zero, mul_zero]
  · intro n a b
    simp only [scalarElement_add, map_add, mul_add]

theorem involutionValue_monomial (n : ℕ) (a : k) :
    involutionValue k p Ω (monomial n a) =
      (φ (frobeniusElement k p Ω) ^ n)⁻¹ * φ (scalarElement k p Ω a) := by
  rw [involutionValue, sum_monomial_index]
  simp only [scalarElement_zero, map_zero, mul_zero]

theorem involutionValue_twistedProduct (F U : k[X]) :
    involutionValue k p Ω (twistedProduct p F U) =
      involutionValue k p Ω F * involutionValue k p Ω U := by
  induction U using Polynomial.induction_on' with
  | add U U' hU hU' => rw [map_add, involutionValue_add, involutionValue_add, hU, hU', mul_add]
  | monomial j c =>
    induction F using Polynomial.induction_on' with
    | add F F' hF hF' =>
      rw [twistedProduct_monomial] at hF hF' ⊢
      rw [Polynomial.map_add, mul_add, smul_add, involutionValue_add, involutionValue_add, hF,
        hF', add_mul]
    | monomial n e =>
      have hΦ := frobeniusElement_ne_zero (k := k) (p := p) (Ω := Ω)
      have hc : φ (frobeniusElement k p Ω) ^ j * φ (scalarElement k p Ω e) =
          φ (scalarElement k p Ω (e ^ p ^ j)) * φ (frobeniusElement k p Ω) ^ j := by
        rw [← map_pow, ← map_mul, ← map_mul, frobeniusElement_pow_mul]
      have hs := mul_inv_eq_inv_mul_of_mul_eq (pow_ne_zero j hΦ) hc
      have e1 : (φ (frobeniusElement k p Ω) ^ (j + n))⁻¹ =
          (φ (frobeniusElement k p Ω) ^ n)⁻¹ * (φ (frobeniusElement k p Ω) ^ j)⁻¹ := by
        rw [pow_add, mul_inv_rev]
      have e2 : φ (scalarElement k p Ω (c * e ^ p ^ j)) =
          φ (scalarElement k p Ω (e ^ p ^ j)) * φ (scalarElement k p Ω c) := by
        rw [← map_mul, scalarElement_mul, mul_comm c]
      rw [twistedProduct_monomial_monomial, involutionValue_monomial, involutionValue_monomial,
        involutionValue_monomial, e1, e2]
      calc _ = (φ (frobeniusElement k p Ω) ^ n)⁻¹ * ((φ (frobeniusElement k p Ω) ^ j)⁻¹ *
              φ (scalarElement k p Ω (e ^ p ^ j))) * φ (scalarElement k p Ω c) := by
            simp only [mul_assoc]
        _ = _ := by
            rw [← hs]
            simp only [mul_assoc]

theorem involutionValue_ne_zero {Q : k[X]} (hQ : Q ≠ 0) : involutionValue k p Ω Q ≠ 0 := by
  have hΦ := frobeniusElement_ne_zero (k := k) (p := p) (Ω := Ω)
  obtain ⟨N, hN⟩ : ∃ N, Q.natDegree = N := ⟨_, rfl⟩
  have hlead : Q.coeff N ≠ 0 := by
    rw [← hN]
    exact leadingCoeff_ne_zero.2 hQ
  have memN : N ∈ Q.support := by
    rw [← hN]
    exact natDegree_mem_support_of_ne_zero hQ
  obtain ⟨R, hRdef⟩ : ∃ R : k[X], R = Q.sum fun n a => monomial (N - n) (a ^ p ^ (N - n)) :=
    ⟨_, rfl⟩
  have key : φ (frobeniusElement k p Ω) ^ N * involutionValue k p Ω Q =
      φ (additivePolynomialHom k p Ω R) := by
    rw [hRdef]
    simp only [involutionValue, Polynomial.sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : n ≤ N := hN ▸ le_natDegree_of_mem_supp n hn
    have hc : φ (frobeniusElement k p Ω) ^ (N - n) * φ (scalarElement k p Ω (Q.coeff n)) =
        φ (scalarElement k p Ω (Q.coeff n ^ p ^ (N - n))) *
          φ (frobeniusElement k p Ω) ^ (N - n) := by
      rw [← map_pow, ← map_mul, ← map_mul, frobeniusElement_pow_mul]
    rw [additivePolynomialHom_monomial, map_mul, map_pow, ← hc]
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    rw [mul_assoc, ← mul_assoc (φ (frobeniusElement k p Ω) ^ n),
      mul_inv_cancel₀ (pow_ne_zero _ hΦ), one_mul]
  have hR : R ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : k[X] => P.coeff 0) h0
    simp only [hRdef, Polynomial.sum, finsetSum_coeff, coeff_zero] at hcoeff
    rw [Finset.sum_eq_single N] at hcoeff
    · rw [Nat.sub_self, pow_zero, pow_one, coeff_monomial_same] at hcoeff
      exact hlead hcoeff
    · intro n hn hnN
      have hle : n ≤ N := hN ▸ le_natDegree_of_mem_supp n hn
      exact coeff_monomial_of_ne _ (by omega)
    · intro hN'
      exact absurd memN hN'
  have hne : φ (additivePolynomialHom k p Ω R) ≠ 0 := by
    intro h
    apply hR
    apply additivePolynomialHom_injective (k := k) (p := p) (Ω := Ω)
    rw [map_zero]
    exact additivePolynomialFractionMap_injective (h.trans (map_zero φ).symm)
  intro h
  rw [h, mul_zero] at key
  exact hne key.symm

variable (k p Ω) in
def additivePolynomialEquiv : k[X] ≃+ 𝓡 :=
  AddEquiv.ofBijective (additivePolynomialHom k p Ω)
    ⟨additivePolynomialHom_injective, additivePolynomialHom_surjective⟩

variable (k p Ω) in
def involutionHom : 𝓡 →+* (𝓓)ᵐᵒᵖ where
  toFun r := op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm r))
  map_one' := by
    have h : (additivePolynomialEquiv k p Ω).symm 1 = monomial 0 1 := by
      rw [AddEquiv.symm_apply_eq]
      have h0 : monomial 0 (1 : k) = C 1 := monomial_zero_left (a := 1)
      exact ((congrArg (additivePolynomialHom k p Ω) h0).trans additivePolynomialHom_C_one).symm
    show op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm 1)) = 1
    rw [h, involutionValue_monomial, pow_zero, inv_one, one_mul, scalarElement_one, map_one,
      op_one]
  map_mul' r s := by
    obtain ⟨U, rfl⟩ := (additivePolynomialEquiv k p Ω).surjective r
    obtain ⟨F, rfl⟩ := (additivePolynomialEquiv k p Ω).surjective s
    have h : (additivePolynomialEquiv k p Ω U) * (additivePolynomialEquiv k p Ω F) =
        additivePolynomialEquiv k p Ω (twistedProduct p F U) :=
      (additivePolynomialHom_twistedProduct F U).symm
    show op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm
        (additivePolynomialEquiv k p Ω U * additivePolynomialEquiv k p Ω F))) =
      op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm
        (additivePolynomialEquiv k p Ω U))) *
      op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm
        (additivePolynomialEquiv k p Ω F)))
    rw [h, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply,
      involutionValue_twistedProduct, op_mul]
  map_zero' := by
    show op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm 0)) = 0
    rw [map_zero, involutionValue, sum_zero_index, op_zero]
  map_add' r s := by
    show op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm (r + s))) =
      op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm r)) +
        op (involutionValue k p Ω ((additivePolynomialEquiv k p Ω).symm s))
    rw [map_add, involutionValue_add, op_add]

theorem involutionHom_apply (Q : k[X]) :
    involutionHom k p Ω (additivePolynomialHom k p Ω Q) = op (involutionValue k p Ω Q) :=
  congrArg (fun F => op (involutionValue k p Ω F))
    ((additivePolynomialEquiv k p Ω).symm_apply_apply Q)

theorem involutionHom_ne_zero {s : 𝓡} (hs : s ≠ 0) : involutionHom k p Ω s ≠ 0 := by
  obtain ⟨Q, rfl⟩ := additivePolynomialHom_surjective (k := k) (p := p) (Ω := Ω) s
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  rw [involutionHom_apply, Ne, op_eq_zero_iff]
  exact involutionValue_ne_zero hQ

variable (k p Ω) in
def involutionUnits : nonZeroDivisors 𝓡 →* ((𝓓)ᵐᵒᵖ)ˣ where
  toFun s := Units.mk0 (involutionHom k p Ω s) (involutionHom_ne_zero
    (nonZeroDivisors.coe_ne_zero s))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp)

variable (k p Ω) in
def involution : 𝓓 →+* (𝓓)ᵐᵒᵖ :=
  universalHom (involutionHom k p Ω) (involutionUnits k p Ω) fun _ => rfl

theorem involution_apply (r : 𝓡) : involution k p Ω (φ r) = involutionHom k p Ω r :=
  universalHom_commutes _ _ _

theorem oreDiv_eq_inv_mul (r : 𝓡) (s : nonZeroDivisors 𝓡) :
    (r /ₒ s : 𝓓) = (φ s)⁻¹ * φ r := by
  have h1 : ((1 : 𝓡) /ₒ s : 𝓓) * φ s = 1 := by
    change ((1 : 𝓡) /ₒ s : 𝓓) * ((s : 𝓡) /ₒ (1 : nonZeroDivisors 𝓡)) = 1
    rw [OreLocalization.mul_div_one, one_mul, OreLocalization.div_eq_one]
  have h2 : ((1 : 𝓡) /ₒ s : 𝓓) = (φ s)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [← h2]
  change (r /ₒ s : 𝓓) = ((1 : 𝓡) /ₒ s) * (r /ₒ (1 : nonZeroDivisors 𝓡))
  rw [OreLocalization.mul_div_one, one_mul]

theorem op_mem_range_involution (r : 𝓡) : op (φ r) ∈ (involution k p Ω).range := by
  have hF0 : involutionHom k p Ω (frobeniusElement k p Ω) =
      op ((φ (frobeniusElement k p Ω))⁻¹) := by
    show involutionHom k p Ω (additivePolynomialHom k p Ω (monomial 1 1)) = _
    rw [involutionHom_apply, involutionValue_monomial, pow_one, scalarElement_one, map_one,
      mul_one]
  have hF : involution k p Ω ((φ (frobeniusElement k p Ω))⁻¹) =
      op (φ (frobeniusElement k p Ω)) := by
    rw [map_inv₀, involution_apply, hF0, op_inv, inv_inv]
  have hS (a : k) : involution k p Ω (φ (scalarElement k p Ω a)) =
      op (φ (scalarElement k p Ω a)) := by
    rw [involution_apply]
    show involutionHom k p Ω (additivePolynomialHom k p Ω (monomial 0 a)) = _
    rw [involutionHom_apply, involutionValue_monomial, pow_zero, inv_one, one_mul]
  obtain ⟨Q, rfl⟩ := additivePolynomialHom_surjective (k := k) (p := p) (Ω := Ω) r
  induction Q using Polynomial.induction_on' with
  | add F U ihF ihU =>
    rw [map_add, map_add, op_add]
    exact add_mem ihF ihU
  | monomial n a =>
    refine ⟨(φ (frobeniusElement k p Ω))⁻¹ ^ n * φ (scalarElement k p Ω a), ?_⟩
    rw [map_mul, map_pow, hF, hS, additivePolynomialHom_monomial, map_mul, map_pow, op_mul,
      op_pow]

theorem involution_surjective : Function.Surjective (involution k p Ω) := by
  intro y
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective y
  induction x using OreLocalization.ind with
  | _ r s =>
    obtain ⟨y, hy⟩ := op_mem_range_involution (k := k) (p := p) (Ω := Ω) (s : 𝓡)
    obtain ⟨z, hz⟩ := op_mem_range_involution (k := k) (p := p) (Ω := Ω) r
    refine ⟨z * y⁻¹, ?_⟩
    rw [map_mul, map_inv₀, hy, hz, oreDiv_eq_inv_mul, op_mul, op_inv]

variable (k p Ω) in
def involutionEquiv : 𝓓 ≃+* (𝓓)ᵐᵒᵖ :=
  RingEquiv.ofBijective (involution k p Ω)
    ⟨(involution k p Ω).injective, involution_surjective⟩

theorem isAlgebraicOver_dual_of_linearIndependent {α : Type} [Fintype α] (M : Matroid α)
    (hE : M.E = Set.univ) {d : ℕ} (v : α → Fin d → 𝓓)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent 𝓓 (fun i : I => v i))
    (ht : ∀ m : ℕ, ∃ t : Fin m → Ω, AlgebraicIndependent k t) :
    IsAlgebraicOver M✶ k := by
  obtain ⟨m, w, hw⟩ := exists_oppositeRows M hE v hv
  obtain ⟨t, ht⟩ := ht m
  refine isAlgebraicOver_of_linearIndependent M✶ ht
    (fun i j => (involutionEquiv k p Ω).symm (w i j)) fun I => ?_
  rw [hw I]
  exact (linearIndependent_map_ringEquiv_iff (involutionEquiv k p Ω).symm
    (fun i : I => w i)).symm

theorem isAlgebraicOver_and_dual_of_linearIndependent {α : Type} [Fintype α] (M : Matroid α)
    (hE : M.E = Set.univ) {d : ℕ} (v : α → Fin d → 𝓓)
    (hv : ∀ I : Set α, M.Indep I ↔ LinearIndependent 𝓓 (fun i : I => v i))
    (ht : ∀ m : ℕ, ∃ t : Fin m → Ω, AlgebraicIndependent k t) :
    IsAlgebraicOver M k ∧ IsAlgebraicOver M✶ k := by
  obtain ⟨t, ht'⟩ := ht d
  exact ⟨isAlgebraicOver_of_linearIndependent M ht' v hv,
    isAlgebraicOver_dual_of_linearIndependent M hE v hv ht⟩

end B0181
