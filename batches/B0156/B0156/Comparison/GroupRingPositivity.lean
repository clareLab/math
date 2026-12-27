module

public import B0156.Comparison.GroupRingElements
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0156

open Matrix Equiv
open scoped ComplexOrder

variable {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma fourSetList_map (f : Fin m ↪ V) (a b c d : Fin m) :
    fourSetList (f a) (f b) (f c) (f d) =
      (fourSetList a b c d).map fun p => (p.1, embeddingHom f p.2) := by
  simp [fourSetList, embeddingHom_swap]

lemma fiveSetList_map (f : Fin m ↪ V) (x p q r t : Fin m) :
    fiveSetList (f x) (f p) (f q) (f r) (f t) =
      (fiveSetList x p q r t).map fun p => (p.1, embeddingHom f p.2) := by
  simp [fiveSetList, fourSetList, listScale, embeddingHom_swap]

lemma fourSetList_factor_coefficients :
    SameCoefficients (codeList (listScale 4 (fourSetList (0 : Fin 4) 1 2 3)))
      (codeList (listProduct (kleinFourList (0 : Fin 4) 1 2 3)
        ((12, 1) :: listScale (-1) (alternatingFourList (0 : Fin 4) 1 2 3)))) = true := by
  decide +kernel

omit [DecidableEq V] in
lemma injective_of_nodup_four {a b c d : V} (h : [a, b, c, d].Nodup) :
    Function.Injective ![a, b, c, d] := by
  simp at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

omit [DecidableEq V] in
lemma injective_of_nodup_five {x p q r t : V} (h : [x, p, q, r, t].Nodup) :
    Function.Injective ![x, p, q, r, t] := by
  simp at h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

def fourPointEmbedding {a b c d : V} (h : [a, b, c, d].Nodup) : Fin 4 ↪ V :=
  ⟨![a, b, c, d], injective_of_nodup_four h⟩

def fivePointEmbedding {x p q r t : V} (h : [x, p, q, r, t].Nodup) : Fin 5 ↪ V :=
  ⟨![x, p, q, r, t], injective_of_nodup_five h⟩

lemma kleinFourList_map (f : Fin m ↪ V) (a b c d : Fin m) :
    kleinFourList (f a) (f b) (f c) (f d) =
      (kleinFourList a b c d).map fun p => (p.1, embeddingHom f p.2) := by
  simp [kleinFourList, embeddingHom_swap]

lemma alternatingFourList_map (f : Fin m ↪ V) (a b c d : Fin m) :
    alternatingFourList (f a) (f b) (f c) (f d) =
      (alternatingFourList a b c d).map fun p => (p.1, embeddingHom f p.2) := by
  simp [alternatingFourList, embeddingHom_swap]

section FourPoints

variable (ρ : Perm V →* Matrix ι ι ℂ) {a b c d : V} (h : [a, b, c, d].Nodup)

include h in
lemma representationSum_fourSetList_eq (a' b' c' d' : Fin 4) :
    representationSum ρ (fourSetList (![a, b, c, d] a') (![a, b, c, d] b') (![a, b, c, d] c')
        (![a, b, c, d] d')) =
      representationSum (ρ.comp (embeddingHom (fourPointEmbedding h)))
        (fourSetList a' b' c' d') := by
  rw [← representationSum_map_embeddingHom, ← fourSetList_map]
  rfl

include h in
lemma representationSum_fourSetList_swap :
    representationSum ρ (fourSetList b a c d) = representationSum ρ (fourSetList a b c d) ∧
      representationSum ρ (fourSetList a c b d) = representationSum ρ (fourSetList a b c d) ∧
      representationSum ρ (fourSetList a b d c) = representationSum ρ (fourSetList a b c d) := by
  have e := representationSum_fourSetList_eq ρ h
  obtain ⟨h1, h2, h3⟩ := fourSetList_swap_coefficients
  have e0 : representationSum ρ (fourSetList a b c d) = _ := e 0 1 2 3
  refine ⟨?_, ?_, ?_⟩
  · have e1 : representationSum ρ (fourSetList b a c d) = _ := e 1 0 2 3
    rw [e1, e0]
    exact representationSum_eq_of_sameCoefficients _ h1
  · have e1 : representationSum ρ (fourSetList a c b d) = _ := e 0 2 1 3
    rw [e1, e0]
    exact representationSum_eq_of_sameCoefficients _ h2
  · have e1 : representationSum ρ (fourSetList a b d c) = _ := e 0 1 3 2
    rw [e1, e0]
    exact representationSum_eq_of_sameCoefficients _ h3

include h in
lemma representationSum_fourSetList_mul_self :
    representationSum ρ (fourSetList a b c d) * representationSum ρ (fourSetList a b c d) =
      (12 : ℂ) • representationSum ρ (fourSetList a b c d) := by
  have e : fourSetList a b c d = (fourSetList (0 : Fin 4) 1 2 3).map
      fun p => (p.1, embeddingHom (fourPointEmbedding h) p.2) :=
    fourSetList_map (fourPointEmbedding h) 0 1 2 3
  rw [e, representationSum_map_embeddingHom, ← representationSum_listProduct,
    representationSum_eq_of_sameCoefficients _ fourSetList_sq_coefficients,
    representationSum_listScale]
  norm_num

include h in
lemma conjTranspose_representationSum_fourSetList (hρ : IsUnitaryRepresentation ρ) :
    (representationSum ρ (fourSetList a b c d))ᴴ = representationSum ρ (fourSetList a b c d) := by
  have e : fourSetList a b c d = (fourSetList (0 : Fin 4) 1 2 3).map
      fun p => (p.1, embeddingHom (fourPointEmbedding h) p.2) :=
    fourSetList_map (fourPointEmbedding h) 0 1 2 3
  rw [e, representationSum_map_embeddingHom,
    ← representationSum_listInverse _ (hρ.comp (fourPointEmbedding h))]
  exact representationSum_eq_of_sameCoefficients _ fourSetList_inverse_coefficients

include h in
lemma representationSum_fourSetList_factor :
    (4 : ℂ) • representationSum ρ (fourSetList a b c d) =
      representationSum ρ (kleinFourList a b c d) *
        ((12 : ℂ) • 1 - representationSum ρ (alternatingFourList a b c d)) := by
  have e : fourSetList a b c d = (fourSetList (0 : Fin 4) 1 2 3).map
      fun p => (p.1, embeddingHom (fourPointEmbedding h) p.2) :=
    fourSetList_map (fourPointEmbedding h) 0 1 2 3
  have ek : kleinFourList a b c d = (kleinFourList (0 : Fin 4) 1 2 3).map
      fun p => (p.1, embeddingHom (fourPointEmbedding h) p.2) :=
    kleinFourList_map (fourPointEmbedding h) 0 1 2 3
  have ea : alternatingFourList a b c d = (alternatingFourList (0 : Fin 4) 1 2 3).map
      fun p => (p.1, embeddingHom (fourPointEmbedding h) p.2) :=
    alternatingFourList_map (fourPointEmbedding h) 0 1 2 3
  have := representationSum_eq_of_sameCoefficients
    (ρ.comp (embeddingHom (fourPointEmbedding h))) fourSetList_factor_coefficients
  rw [representationSum_listScale, representationSum_listProduct, representationSum_cons,
    representationSum_listScale, map_one] at this
  push_cast at this
  rw [e, ek, ea, representationSum_map_embeddingHom, representationSum_map_embeddingHom,
    representationSum_map_embeddingHom, this]
  congr 1
  module

include h in
lemma posSemidef_fourSetList (hρ : IsUnitaryRepresentation ρ) :
    (representationSum ρ (fourSetList a b c d)).PosSemidef :=
  posSemidef_of_mul_self_eq_smul (conjTranspose_representationSum_fourSetList ρ h hρ)
    (k := 12) (by norm_num) (by rw [representationSum_fourSetList_mul_self ρ h]; norm_num)

end FourPoints

section FivePoints

variable (ρ : Perm (Fin 5) →* Matrix ι ι ℂ)

lemma omitted_nodup (j : Fin 5) :
    [j.succAbove 0, j.succAbove 1, j.succAbove 2, j.succAbove 3].Nodup := by
  revert j
  decide

lemma representationSum_signedFiveSetList (j : Fin 5) :
    representationSum ρ (signedFiveSetList j) =
      (∑ i, representationSum ρ (omittedFourSetList i)) - representationSum ρ (omittedFourSetList j)
        - representationSum ρ (omittedFourSetList j) := by
  fin_cases j <;>
    simp [signedFiveSetList, representationSum_listScale, Fin.sum_univ_five] <;> abel

lemma posSemidef_signedFiveSetList (hρ : IsUnitaryRepresentation ρ) :
    (representationSum ρ (signedFiveSetList 0)).PosSemidef := by
  set A : Fin 5 → Matrix ι ι ℂ := fun i => representationSum ρ (omittedFourSetList i) with hA
  set Bp := ∑ i, A i with hBp
  have hA2 (j : Fin 5) : A j * A j = (12 : ℂ) • A j :=
    representationSum_fourSetList_mul_self ρ (omitted_nodup j)
  have hAH (j : Fin 5) : (A j)ᴴ = A j :=
    conjTranspose_representationSum_fourSetList ρ (omitted_nodup j) hρ
  have hfac (j : Fin 5) : (4 : ℂ) • A j = representationSum ρ (omittedKleinFourList j) *
      ((12 : ℂ) • 1 - representationSum ρ (omittedAlternatingFourList j)) :=
    representationSum_fourSetList_factor ρ (omitted_nodup j)
  have hBK (j : Fin 5) :
      representationSum ρ (signedFiveSetList j) *
        representationSum ρ (omittedKleinFourList j) = 0 := by
    rw [← representationSum_listProduct]
    exact representationSum_eq_of_sameCoefficients (K := []) ρ
      (signedFiveSetList_klein_coefficients j)
  have hB (j : Fin 5) : representationSum ρ (signedFiveSetList j) = Bp - A j - A j :=
    representationSum_signedFiveSetList ρ j
  have hBA (j : Fin 5) : (Bp - A j - A j) * A j = 0 := by
    have h4 : (4 : ℂ) • ((Bp - A j - A j) * A j) = 0 := by
      rw [← mul_smul_comm, hfac j, ← mul_assoc, ← hB j, hBK j, zero_mul]
    exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  have hBpA (j : Fin 5) : Bp * A j = (24 : ℂ) • A j := by
    have e : Bp * A j = (Bp - A j - A j) * A j + A j * A j + A j * A j := by noncomm_ring
    rw [e, hBA j, hA2 j, zero_add, ← add_smul]
    norm_num
  have hBpH : Bpᴴ = Bp := by
    simp only [hBp, conjTranspose_sum, hAH]
  have hABp (j : Fin 5) : A j * Bp = (24 : ℂ) • A j := by
    have := congrArg conjTranspose (hBpA j)
    rwa [conjTranspose_mul, hBpH, hAH, conjTranspose_smul, hAH, star_ofNat] at this
  have hBp2 : Bp * Bp = (24 : ℂ) • Bp := by
    have e : Bp * ∑ i, A i = ∑ i, (24 : ℂ) • A i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hBpA j
    rw [← Finset.smul_sum, ← hBp] at e
    exact e
  rw [hB 0]
  refine posSemidef_of_mul_self_eq_smul ?_ (k := 24) (by norm_num) ?_
  · rw [conjTranspose_sub, conjTranspose_sub, hBpH, hAH]
  · have e : (Bp - A 0 - A 0) * (Bp - A 0 - A 0) =
        Bp * Bp - Bp * A 0 - Bp * A 0 - A 0 * Bp + A 0 * A 0 + A 0 * A 0 - A 0 * Bp +
          A 0 * A 0 + A 0 * A 0 := by noncomm_ring
    rw [e, hBp2, hBpA, hABp, hA2]
    push_cast
    module

end FivePoints

lemma posSemidef_fiveSetList (ρ : Perm V →* Matrix ι ι ℂ) (hρ : IsUnitaryRepresentation ρ)
    {x p q r t : V} (h : [x, p, q, r, t].Nodup) :
    (representationSum ρ (fiveSetList x p q r t)).PosSemidef := by
  have e := fiveSetList_map (fivePointEmbedding h) 0 1 2 3 4
  have e' : fiveSetList x p q r t = (fiveSetList (0 : Fin 5) 1 2 3 4).map
      fun p => (p.1, embeddingHom (fivePointEmbedding h) p.2) := e
  rw [e', representationSum_map_embeddingHom,
    representationSum_eq_of_sameCoefficients _ fiveSetList_coefficients]
  exact posSemidef_signedFiveSetList _ (hρ.comp _)

end B0156
