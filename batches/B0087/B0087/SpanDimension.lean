module

public import B0087.Permutations
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace B0087

open Finset Equiv Submodule Module

variable {I : Type} [Fintype I] [DecidableEq I]

theorem card_minorCells (b : I) :
    Fintype.card {c : I × I // c.1 ≠ b ∧ c.2 ≠ b} = (Fintype.card I - 1) ^ 2 := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun c : I × I => c.1 ≠ b ∧ c.2 ≠ b) = (univ.erase b) ×ˢ (univ.erase b) := by
    ext c
    simp
  rw [h, card_product, card_erase_of_mem (mem_univ b), card_univ, sq]

noncomputable def minorCoordinates (b : I) :
    (I × I → ℝ) →ₗ[ℝ] (Option {c : I × I // c.1 ≠ b ∧ c.2 ≠ b} → ℝ) where
  toFun x o := Option.elim o (∑ j, x (b, j))
    fun d => x d.1 - if d.1.1 = d.1.2 then ∑ j, x (b, j) else 0
  map_add' x y := by
    funext o
    rcases o with _ | d
    · simp [Finset.sum_add_distrib]
    · by_cases h : d.1.1 = d.1.2 <;> simp [h, Finset.sum_add_distrib]
      ring
  map_smul' a x := by
    funext o
    rcases o with _ | d
    · simp [Finset.mul_sum]
    · show (a • x) d.1 - (if d.1.1 = d.1.2 then ∑ j, (a • x) (b, j) else 0) =
          a * (x d.1 - if d.1.1 = d.1.2 then ∑ j, x (b, j) else 0)
      simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs
      · rw [mul_sub, Finset.mul_sum]
      · ring

theorem minorCoordinates_none (b : I) (x : I × I → ℝ) :
    minorCoordinates b x none = ∑ j, x (b, j) := rfl

theorem minorCoordinates_some (b : I) (x : I × I → ℝ) (d : {c : I × I // c.1 ≠ b ∧ c.2 ≠ b}) :
    minorCoordinates b x (some d) = x d.1 - if d.1.1 = d.1.2 then ∑ j, x (b, j) else 0 := rfl

theorem eq_zero_of_minor_eq_zero (b : I) {x : I × I → ℝ} (hrow : ∀ i, ∑ j, x (i, j) = 0)
    (hcol : ∀ j, ∑ i, x (i, j) = 0) (hint : ∀ i j, i ≠ b → j ≠ b → x (i, j) = 0) : x = 0 := by
  have h1 : ∀ i, i ≠ b → x (i, b) = 0 := fun i hi => by
    have h := hrow i
    rwa [Finset.sum_eq_single b (fun j _ hj => hint i j hi hj)
      (fun h' => absurd (mem_univ b) h')] at h
  have h2 : ∀ j, j ≠ b → x (b, j) = 0 := fun j hj => by
    have h := hcol j
    rwa [Finset.sum_eq_single b (fun i _ hi => hint i j hi hj)
      (fun h' => absurd (mem_univ b) h')] at h
  have h3 : x (b, b) = 0 := by
    have h := hrow b
    rwa [Finset.sum_eq_single b (fun j _ hj => h2 j hj) (fun h' => absurd (mem_univ b) h')] at h
  ext ⟨i, j⟩
  show x (i, j) = 0
  by_cases hi : i = b <;> by_cases hj : j = b
  · rw [hi, hj]
    exact h3
  · rw [hi]
    exact h2 j hj
  · rw [hj]
    exact h1 i hi
  · exact hint i j hi hj

theorem minorCoordinates_injective (b : I) :
    Function.Injective ((minorCoordinates b).domRestrict
      (span ℝ (Set.range (permVector (I := I))))) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h
  have hθ : minorCoordinates b x = 0 := by simpa using h
  obtain ⟨s, hs⟩ := exists_lineSums hx
  have hs0 : s = 0 := by
    have := congr_fun hθ none
    rw [minorCoordinates_none, hs.1 b] at this
    exact this
  have hint : ∀ i j, i ≠ b → j ≠ b → x (i, j) = 0 := by
    intro i j hi hj
    have := congr_fun hθ (some ⟨(i, j), hi, hj⟩)
    rw [minorCoordinates_some, hs.1 b, hs0] at this
    simpa using this
  exact Subtype.ext (eq_zero_of_minor_eq_zero b (fun i => (hs.1 i).trans hs0)
    (fun j => (hs.2 j).trans hs0) hint)

theorem exists_preimage_single (b : I) (o : Option {c : I × I // c.1 ≠ b ∧ c.2 ≠ b}) :
    ∃ x ∈ span ℝ (Set.range (permVector (I := I))),
      minorCoordinates b x = Pi.single o 1 := by
  rcases o with _ | ⟨⟨i, j⟩, hi, hj⟩
  · refine ⟨permVector 1, subset_span ⟨1, rfl⟩, ?_⟩
    funext o
    rcases o with _ | ⟨⟨u, w⟩, hd⟩
    · rw [minorCoordinates_none, permVector_row_sum]
      simp
    · rw [minorCoordinates_some, permVector_row_sum]
      simp only [permVector_apply, Perm.one_apply]
      by_cases h : u = w <;> simp [h]
  · have hbi : b ≠ i := Ne.symm hi
    have hbj : b ≠ j := Ne.symm hj
    set p : Perm I := swap i j with hp
    set q : Perm I := swap i j * swap b i with hq
    refine ⟨permVector p - permVector q,
      sub_mem (subset_span ⟨p, rfl⟩) (subset_span ⟨q, rfl⟩), ?_⟩
    funext o
    rcases o with _ | ⟨⟨u, w⟩, hu, hw⟩
    · rw [minorCoordinates_none]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, permVector_row_sum, sub_self]
      simp
    · have hub : u ≠ b := hu
      have hwb : w ≠ b := hw
      have hrow : ∑ k, (permVector p - permVector q) (b, k) = 0 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, permVector_row_sum, sub_self]
      rw [minorCoordinates_some, hrow]
      simp only [ite_self, sub_zero, Pi.sub_apply, permVector_apply]
      rw [Pi.single_apply]
      by_cases hui : u = i
      · have hpu : p u = j := by rw [hui, hp, swap_apply_left]
        have hqu : q u = b := by
          rw [hui, hq, Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hbi hbj]
        rw [hpu, hqu, ite_eq_right (Ne.symm hwb)]
        by_cases hwj : j = w
        · rw [ite_eq_left hwj, ite_eq_left (congrArg some (Subtype.ext (Prod.ext hui hwj.symm)))]
          simp
        · rw [ite_eq_right hwj, ite_eq_right fun h => hwj (congrArg
            (fun d : {c : I × I // c.1 ≠ b ∧ c.2 ≠ b} => d.1.2) (Option.some_inj.mp h)).symm]
          simp
      · have hqp : q u = p u := by
          rw [hq, Perm.mul_apply, swap_apply_of_ne_of_ne hub hui, hp]
        rw [hqp, sub_self, ite_eq_right fun h => hui (congrArg
          (fun d : {c : I × I // c.1 ≠ b ∧ c.2 ≠ b} => d.1.1) (Option.some_inj.mp h))]

theorem finrank_span_permVector [Nonempty I] :
    finrank ℝ (span ℝ (Set.range (permVector (I := I)))) = 1 + (Fintype.card I - 1) ^ 2 := by
  obtain ⟨b⟩ := ‹Nonempty I›
  have hsurj : Function.Surjective ((minorCoordinates b).domRestrict
      (span ℝ (Set.range (permVector (I := I))))) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ _).span_eq, span_le]
    rintro _ ⟨o, rfl⟩
    rw [Pi.basisFun_apply]
    obtain ⟨x, hx, hθ⟩ := exists_preimage_single b o
    exact ⟨⟨x, hx⟩, hθ⟩
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ ⟨minorCoordinates_injective b,
    hsurj⟩), Module.finrank_fintype_fun_eq_card, Fintype.card_option, card_minorCells, add_comm]

theorem subsetQueriesWithForbiddenPositions :
    Statements.SubsetQueriesWithForbiddenPositions := by
  intro I _ _ _
  refine ⟨fun H ⟨p, hp⟩ => isLeast_of_supportClosed ⟨p, mem_avoiding.mpr hp⟩
    (supportClosed_avoiding H), ?_⟩
  have h := isLeast_of_supportClosed (I := I) ⟨1, mem_univ 1⟩ fun a _ => mem_univ a
  have hr : spanFinrank permVector (univ : Finset (Perm I)) = 1 + (Fintype.card I - 1) ^ 2 := by
    unfold spanFinrank
    rw [coe_univ, Set.image_univ]
    exact finrank_span_permVector
  rwa [hr, Nat.add_sub_cancel_left] at h

end B0087
