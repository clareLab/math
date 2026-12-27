module

public import B0155.Representation.JucysMurphy
public import B0155.Tableau.PairBound
public import B0155.Labelled.LabelSide
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0155

open Matrix Finset Equiv

open Classical

noncomputable section

variable {n : ℕ}

def matrixCoefficient (U V : StandardTableau (n + 1)) (σ : Perm (Fin (n + 1))) : ℝ :=
  representationMatrix σ U V

theorem generator_mulVec_matrixCoefficient (U V : StandardTableau (n + 1)) :
    generator (transpositionRates (n + 1)) *ᵥ matrixCoefficient U V =
      transpositionEigenvalue V.1 • matrixCoefficient U V := by
  funext σ
  rw [generator_transpositionRates_mulVec]
  have e : ∀ a b : Fin (n + 1), (if a < b then matrixCoefficient U V σ -
      matrixCoefficient U V (σ * swap a b) else 0) =
      (if a < b then (1 : ℝ) else 0) * matrixCoefficient U V σ -
        (representationMatrix σ * (if a < b then representationMatrix (swap a b) else 0)) U V := by
    intro a b
    unfold matrixCoefficient
    split_ifs
    · rw [representationMatrix_mul, one_mul]
    · simp
  simp only [e, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h2 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (representationMatrix σ * (if a < b then representationMatrix (swap a b) else 0)) U V) =
      (representationMatrix σ * ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        (if a < b then representationMatrix (swap a b) else 0)) U V := by
    simp only [Finset.mul_sum, Matrix.sum_apply]
  rw [h2, sum_transpositions_eq, mul_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, transpositionEigenvalue, matrixCoefficient]
  ring

theorem sum_right_matrixCoefficient (U V : StandardTableau (n + 1)) (p : Fin (n + 1))
    (σ : Perm (Fin (n + 1))) :
    (∑ l : Fin (n + 1), if l.val < p.val then matrixCoefficient U V (σ * swap l p) else 0) =
      matrixCoefficient U V σ * (content V.1 p : ℝ) := by
  have h : ∀ l : Fin (n + 1), (if l.val < p.val then matrixCoefficient U V (σ * swap l p)
      else 0) = (representationMatrix σ *
        (if l.val < p.val then representationMatrix (swap l p) else 0)) U V := by
    intro l
    unfold matrixCoefficient
    split_ifs <;> simp [representationMatrix_mul]
  rw [Finset.sum_congr rfl fun l _ => h l]
  have h2 : (∑ l : Fin (n + 1), (representationMatrix σ *
      (if l.val < p.val then representationMatrix (swap l p) else 0)) U V) =
      (representationMatrix σ * jucysMurphy p) U V := by
    unfold jucysMurphy
    simp only [Finset.mul_sum, Matrix.sum_apply]
  rw [h2, jucysMurphy_eq, mul_diagonal]
  rfl

theorem sum_left_matrixCoefficient (U V : StandardTableau (n + 1)) (p : Fin (n + 1))
    (σ : Perm (Fin (n + 1))) :
    (∑ l : Fin (n + 1), if l.val < p.val then matrixCoefficient U V (swap l p * σ) else 0) =
      (content U.1 p : ℝ) * matrixCoefficient U V σ := by
  have h : ∀ l : Fin (n + 1), (if l.val < p.val then matrixCoefficient U V (swap l p * σ)
      else 0) = ((if l.val < p.val then representationMatrix (swap l p) else 0) *
        representationMatrix σ) U V := by
    intro l
    unfold matrixCoefficient
    split_ifs <;> simp [representationMatrix_mul]
  rw [Finset.sum_congr rfl fun l _ => h l]
  have h2 : (∑ l : Fin (n + 1), ((if l.val < p.val then representationMatrix (swap l p) else 0) *
      representationMatrix σ) U V) = (jucysMurphy p * representationMatrix σ) U V := by
    unfold jucysMurphy
    simp only [Finset.sum_mul, Matrix.sum_apply]
  rw [h2, jucysMurphy_eq, diagonal_mul]
  rfl

theorem sum_mul_right_eq (f g : Perm (Fin (n + 1)) → ℝ) (p : Fin (n + 1)) :
    ∑ σ, (∑ l : Fin (n + 1), if l.val < p.val then f (σ * swap l p) else 0) * g σ =
      ∑ σ, f σ * ∑ l : Fin (n + 1), if l.val < p.val then g (σ * swap l p) else 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.val < p.val
  · simp only [hl, ↓reduceIte]
    exact Fintype.sum_equiv (Equiv.mulRight (swap l p)) _ _ fun σ => by simp [mul_assoc]
  · simp [hl]

theorem sum_mul_left_eq (f g : Perm (Fin (n + 1)) → ℝ) (p : Fin (n + 1)) :
    ∑ σ, (∑ l : Fin (n + 1), if l.val < p.val then f (swap l p * σ) else 0) * g σ =
      ∑ σ, f σ * ∑ l : Fin (n + 1), if l.val < p.val then g (swap l p * σ) else 0 := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l.val < p.val
  · simp only [hl, ↓reduceIte]
    exact Fintype.sum_equiv (Equiv.mulLeft (swap l p)) _ _ fun σ => by simp [← mul_assoc]
  · simp [hl]

theorem eq_zero_of_mul_eq_mul {c d S : ℝ} (hcd : c ≠ d) (h : c * S = d * S) : S = 0 := by
  have : (c - d) * S = 0 := by rw [sub_mul, h, sub_self]
  rcases mul_eq_zero.1 this with h0 | h0
  · exact absurd (sub_eq_zero.1 h0) hcd
  · exact h0

theorem sum_matrixCoefficient_mul_eq_zero {U V U' V' : StandardTableau (n + 1)}
    (h : (U, V) ≠ (U', V')) :
    ∑ σ, matrixCoefficient U V σ * matrixCoefficient U' V' σ = 0 := by
  by_cases hU : U = U'
  · have hV : V ≠ V' := fun hV => h (by rw [hU, hV])
    obtain ⟨p, hp⟩ : ∃ p, content V.1 p ≠ content V'.1 p := by
      by_contra hc
      push Not at hc
      exact hV (tableau_ext_of_content hc)
    have e := sum_mul_right_eq (matrixCoefficient U V) (matrixCoefficient U' V') p
    simp only [sum_right_matrixCoefficient] at e
    have e1 : (∑ σ, matrixCoefficient U V σ * (content V.1 p : ℝ) * matrixCoefficient U' V' σ) =
        (content V.1 p : ℝ) * ∑ σ, matrixCoefficient U V σ * matrixCoefficient U' V' σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have e2 : (∑ σ, matrixCoefficient U V σ * (matrixCoefficient U' V' σ * (content V'.1 p : ℝ))) =
        (content V'.1 p : ℝ) * ∑ σ, matrixCoefficient U V σ * matrixCoefficient U' V' σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1, e2] at e
    exact eq_zero_of_mul_eq_mul (by exact_mod_cast hp) e
  · obtain ⟨p, hp⟩ : ∃ p, content U.1 p ≠ content U'.1 p := by
      by_contra hc
      push Not at hc
      exact hU (tableau_ext_of_content hc)
    have e := sum_mul_left_eq (matrixCoefficient U V) (matrixCoefficient U' V') p
    simp only [sum_left_matrixCoefficient] at e
    have e1 : (∑ σ, (content U.1 p : ℝ) * matrixCoefficient U V σ * matrixCoefficient U' V' σ) =
        (content U.1 p : ℝ) * ∑ σ, matrixCoefficient U V σ * matrixCoefficient U' V' σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have e2 : (∑ σ, matrixCoefficient U V σ * ((content U'.1 p : ℝ) * matrixCoefficient U' V' σ)) =
        (content U'.1 p : ℝ) * ∑ σ, matrixCoefficient U V σ * matrixCoefficient U' V' σ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1, e2] at e
    exact eq_zero_of_mul_eq_mul (by exact_mod_cast hp) e

theorem swapTableau_ne {i : Fin n} {W : StandardTableau (n + 1)} (h : IsAdmissible i W) :
    swapTableau i W ≠ W := by
  intro he
  have h1 := gapAt_swapTableau h
  rw [he] at h1
  have := gapAt_ne_zero i W
  omega

theorem seminormalMatrix_mul_apply_swapTableau {i : Fin n} {W : StandardTableau (n + 1)}
    (h : IsAdmissible i W) (M : TableauMatrix n) (Z : StandardTableau (n + 1))
    (hM : M (swapTableau i W) Z = 0) :
    (seminormalMatrix i * M) (swapTableau i W) Z =
      seminormalFactor (gapAt i.castSucc i.succ W) * M W Z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single W]
  · rw [seminormalMatrix, Matrix.add_apply, inverseGap, diagonal_apply_ne _ (swapTableau_ne h),
      add_zero, offDiagonalPart, partialPerm]
    simp [h]
  · intro X _ hX
    rw [seminormalMatrix, Matrix.add_apply]
    by_cases hXW : swapTableau i W = X
    · rw [← hXW, hM, mul_zero]
    · rw [inverseGap, diagonal_apply_ne _ hXW, add_zero, offDiagonalPart, partialPerm]
      split_ifs with hc
      · exfalso
        apply hX
        have := congrArg (swapTableau i) hc.2
        rwa [swapTableau_swapTableau h, swapTableau_swapTableau hc.1, eq_comm] at this
      · simp
  · intro hW
    exact absurd (Finset.mem_univ W) hW

theorem exists_matrixCoefficient_ne_zero_swap {i : Fin n} {W V : StandardTableau (n + 1)}
    (h : IsAdmissible i W) (hW : ∃ σ, matrixCoefficient W V σ ≠ 0) :
    ∃ σ, matrixCoefficient (swapTableau i W) V σ ≠ 0 := by
  obtain ⟨σ, hσ⟩ := hW
  by_contra hc
  push Not at hc
  have key := hc (swap i.castSucc i.succ * σ)
  unfold matrixCoefficient at key hc hσ
  rw [representationMatrix_mul, representationMatrix_swap,
    seminormalMatrix_mul_apply_swapTableau h _ _ (hc σ)] at key
  have hβ := seminormalFactor_ne_zero ((isAdmissible_iff i W).1 h)
  exact hσ ((mul_eq_zero.1 key).resolve_left hβ)

theorem matrixCoefficient_iff_of_eqvGen (V : StandardTableau (n + 1)) {x y : Fin (n + 1) → ℕ}
    (h : Relation.EqvGen AdjacentSwapStep x y) :
    ∀ (hx : x ∈ latticeWords (n + 1)) (hy : y ∈ latticeWords (n + 1)),
      (∃ σ, matrixCoefficient ⟨x, hx⟩ V σ ≠ 0) ↔ (∃ σ, matrixCoefficient ⟨y, hy⟩ V σ ≠ 0) := by
  induction h with
  | rel x y hs =>
    intro hx hy
    obtain ⟨_, a, b, hab, hadm, rfl⟩ := hs
    have ha : a.val < n := by have := b.isLt; omega
    set i : Fin n := ⟨a.val, ha⟩
    have hai : i.castSucc = a := Fin.ext rfl
    have hbi : i.succ = b := Fin.ext (by simp [i, hab])
    have hadm' : IsAdmissible i ⟨x, hx⟩ := by
      unfold IsAdmissible
      rw [hai, hbi]
      exact hadm
    have hsw : swapTableau i ⟨x, hx⟩ = ⟨x ∘ Equiv.swap a b, hy⟩ := by
      rw [swapTableau, dite_eq_left hadm']
      apply Subtype.ext
      simp only
      rw [hai, hbi]
    constructor
    · intro hW
      rw [← hsw]
      exact exists_matrixCoefficient_ne_zero_swap hadm' hW
    · intro hW
      rw [← hsw] at hW
      have := exists_matrixCoefficient_ne_zero_swap (isAdmissible_swapTableau hadm') hW
      rwa [swapTableau_swapTableau hadm'] at this
  | refl => intro _ _; exact Iff.rfl
  | symm x y _ ih => intro hx hy; exact (ih hy hx).symm
  | trans x y z hxy _ ih1 ih2 =>
    intro hx hz
    have hy := mem_latticeWords.2 ((isYamanouchi_iff_of_eqvGen hxy).1 (mem_latticeWords.1 hx))
    exact (ih1 hx hy).trans (ih2 hy hz)

theorem exists_matrixCoefficient_ne_zero {U V : StandardTableau (n + 1)}
    (h : shape U.1 = shape V.1) : ∃ σ, matrixCoefficient U V σ ≠ 0 := by
  have hV : ∃ σ, matrixCoefficient V V σ ≠ 0 :=
    ⟨1, by simp [matrixCoefficient, representationMatrix_one]⟩
  have hE := eqvGen_of_shape_eq (n + 1) V.1 U.1 (isYamanouchi_tableau V)
    (isYamanouchi_tableau U) h.symm
  exact (matrixCoefficient_iff_of_eqvGen V hE V.2 U.2).1 hV

abbrev SameShape (n : ℕ) :=
  {p : StandardTableau (n + 1) × StandardTableau (n + 1) // shape p.1.1 = shape p.2.1}

def coefficientFamily (n : ℕ) (p : SameShape n) : Perm (Fin (n + 1)) → ℝ :=
  matrixCoefficient p.1.1 p.1.2

theorem linearIndependent_coefficientFamily : LinearIndependent ℝ (coefficientFamily n) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hdot := congrArg (fun f => ∑ σ, f σ * coefficientFamily n i σ) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero] at hdot
  have key : (∑ σ, (∑ j ∈ s, g j * coefficientFamily n j σ) * coefficientFamily n i σ) =
      g i * ∑ σ, coefficientFamily n i σ * coefficientFamily n i σ := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    · intro j _ hj
      have hne : (j.1.1, j.1.2) ≠ (i.1.1, i.1.2) := fun he => hj (Subtype.ext (by
        simpa using he))
      have := sum_matrixCoefficient_mul_eq_zero hne
      calc ∑ σ, g j * coefficientFamily n j σ * coefficientFamily n i σ =
          g j * ∑ σ, matrixCoefficient j.1.1 j.1.2 σ * matrixCoefficient i.1.1 i.1.2 σ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun σ _ => by unfold coefficientFamily; ring
        _ = 0 := by rw [this, mul_zero]
    · intro hi'
      exact absurd hi hi'
  rw [key] at hdot
  have hpos : 0 < ∑ σ, coefficientFamily n i σ * coefficientFamily n i σ := by
    obtain ⟨σ0, hσ0⟩ := exists_matrixCoefficient_ne_zero i.2
    exact lt_of_lt_of_le (mul_self_pos.2 hσ0)
      (Finset.single_le_sum (fun σ _ => mul_self_nonneg _) (Finset.mem_univ σ0))
  exact (mul_eq_zero.1 hdot).resolve_right hpos.ne'

theorem card_sameShape_eq_finrank :
    Fintype.card (SameShape n) = Module.finrank ℝ (Perm (Fin (n + 1)) → ℝ) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_perm, Fintype.card_fin]
  exact card_sameShape (n + 1)

instance : Nonempty (SameShape n) := by
  apply Fintype.card_pos_iff.1
  rw [card_sameShape]
  exact Nat.factorial_pos _

def coefficientBasis (n : ℕ) : Module.Basis (SameShape n) ℝ (Perm (Fin (n + 1)) → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank linearIndependent_coefficientFamily
    card_sameShape_eq_finrank

theorem trace_transitionMatrix_eq_sum (u : ℝ) :
    Matrix.trace (transitionMatrix (generator (transpositionRates (n + 1))) u) =
      ∑ p : SameShape n, Real.exp (-transpositionEigenvalue p.1.2.1 * u) := by
  set A := transitionMatrix (generator (transpositionRates (n + 1))) u
  have hAb : ∀ p, A *ᵥ coefficientBasis n p =
      Real.exp (-transpositionEigenvalue p.1.2.1 * u) • coefficientBasis n p := by
    intro p
    rw [coefficientBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    exact transitionMatrix_mulVec (generator_mulVec_matrixCoefficient _ _) u
  have e1 : Matrix.trace A = LinearMap.trace ℝ _ (Matrix.toLin' A) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Perm (Fin (n + 1)))),
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [e1, LinearMap.trace_eq_matrix_trace ℝ (coefficientBasis n)]
  have e2 : LinearMap.toMatrix (coefficientBasis n) (coefficientBasis n) (Matrix.toLin' A) =
      diagonal fun p => Real.exp (-transpositionEigenvalue p.1.2.1 * u) := by
    ext p q
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hAb, map_smul, Module.Basis.repr_self,
      diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp
    · simp [hpq]
  rw [e2, Matrix.trace_diagonal]

theorem sum_sameShape_eq (F : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ p : SameShape n, F p.1.2.1 = ∑ q ∈ sameShapePairs (n + 1), F q.2 := by
  refine Finset.sum_bij (fun p _ => (p.1.1.1, p.1.2.1)) (fun p _ => ?_) (fun p _ q _ h => ?_)
    (fun q hq => ?_) (fun p _ => rfl)
  · simp only [sameShapePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨p.1.1.2, p.1.2.2⟩, p.2⟩
  · simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2))
  · simp only [sameShapePairs, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), hq.2⟩, Finset.mem_univ _, rfl⟩

end

end B0155
