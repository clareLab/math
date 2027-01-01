module

public import B0199.Moment.Algebra.Conditions
public import B0199.Moment.Algebra.Subsets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace B0199.Moment.Algebra

open Finset

variable {R V S : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype S] [DecidableEq S]

theorem sqPair_add_left (b : V →ₗ[R] V →ₗ[R] R) (X X' Y : Finset S → V) :
    sqPair (fun x y => b x y) (X + X') Y =
      sqPair (fun x y => b x y) X Y + sqPair (fun x y => b x y) X' Y := by
  simp only [sqPair, Pi.add_apply, map_add, LinearMap.add_apply, smul_add, sum_add_distrib]

theorem sqPair_single (b : V →ₗ[R] V →ₗ[R] R) (U : Finset S) (y : V) (Y : Finset S → V) :
    sqPair (fun x y => b x y) (Pi.single U y) Y = ((-1 : ℤ) ^ (univ \ U).card) •
      b y (Y (univ \ U)) := by
  rw [sqPair, sum_eq_single U]
  · rw [Pi.single_eq_same]
  · intro K _ hK
    rw [Pi.single_eq_of_ne hK, map_zero, LinearMap.zero_apply, smul_zero]
  · intro h
    exact absurd (mem_univ U) h

theorem compl_compl_singleton (B : S) : univ \ (univ \ {B}) = ({B} : Finset S) :=
  Finset.sdiff_sdiff_eq_self (subset_univ _)

theorem card_compl_singleton' (B : S) : (univ \ (univ \ ({B} : Finset S))).card = 1 := by
  rw [compl_compl_singleton, card_singleton]

theorem sqAct_singleton (η : S → R) (X : Finset S → V) (s : S) :
    sqAct id η X {s} = X {s} + η s • X ∅ := by
  rw [sqAct, show ({s} : Finset S).powerset = {∅, {s}} by ext K; simp [subset_singleton_iff],
    sum_pair (by simp)]
  simp [add_comm]

set_option linter.unusedSectionVars false in
theorem sqAct_eq_self {η : S → R} (h : ∀ s, η s = 0) (X : Finset S → V) :
    sqAct id η X = X := by
  funext T
  rw [sqAct, sum_eq_single ∅]
  · simp
  · intro K _ hK
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hK
    rw [prod_eq_zero hs (h s), zero_smul]
  · intro h'
    exact absurd (empty_mem_powerset T) h'

set_option linter.unusedSectionVars false in
theorem sqAct_vanish (η : S → R) {P : Finset S} {X : Finset S → V} (hX : ∀ K ⊆ P, X K = 0)
    {K : Finset S} (hK : K ⊆ P) : sqAct id η X K = 0 := by
  rw [sqAct]
  refine sum_eq_zero fun L _ => ?_
  rw [id, hX _ (sdiff_subset.trans hK), smul_zero]

set_option linter.unusedSectionVars false in
theorem restrictedPair_apply (b : V →ₗ[R] V →ₗ[R] R) (P : Finset S) (W W' : Finset S → V) :
    restrictedPair b P W W' = ∑ K ∈ P.powerset, (-1 : R) ^ (P \ K).card * b (W K) (W' (P \ K)) :=
  rfl

theorem restrictedPair_vanish_right (b : V →ₗ[R] V →ₗ[R] R) {P : Finset S} (W : Finset S → V)
    {W' : Finset S → V} (h : ∀ K ⊆ P, W' K = 0) : restrictedPair b P W W' = 0 := by
  rw [restrictedPair_apply]
  refine sum_eq_zero fun K _ => ?_
  rw [h _ sdiff_subset, map_zero, mul_zero]

theorem restrictedPair_vanish_left (b : V →ₗ[R] V →ₗ[R] R) {P : Finset S} {W : Finset S → V}
    (W' : Finset S → V) (h : ∀ K ⊆ P, W K = 0) : restrictedPair b P W W' = 0 := by
  rw [restrictedPair_apply]
  refine sum_eq_zero fun K hK => ?_
  rw [h _ (mem_powerset.mp hK), map_zero, LinearMap.zero_apply, mul_zero]

theorem restrictedPair_congr (b : V →ₗ[R] V →ₗ[R] R) {P : Finset S} {W W₂ W' W'₂ : Finset S → V}
    (h : ∀ K ⊆ P, W K = W₂ K) (h' : ∀ K ⊆ P, W' K = W'₂ K) :
    restrictedPair b P W W' = restrictedPair b P W₂ W'₂ := by
  rw [restrictedPair_apply, restrictedPair_apply]
  refine sum_congr rfl fun K hK => ?_
  rw [h _ (mem_powerset.mp hK), h' _ sdiff_subset]

theorem restrictedPair_single_right (b : V →ₗ[R] V →ₗ[R] R) (P : Finset S) (W : Finset S → V)
    (v : V) : restrictedPair b P W (Pi.single ∅ v) = b (W P) v := by
  rw [restrictedPair_apply, sum_eq_single P]
  · rw [Finset.sdiff_self, Pi.single_eq_same, card_empty, pow_zero, one_mul]
  · intro K hK hne
    have : P \ K ≠ ∅ := by
      intro h0
      exact hne (le_antisymm (mem_powerset.mp hK) (sdiff_eq_empty_iff_subset.mp h0))
    rw [Pi.single_eq_of_ne this, map_zero, mul_zero]
  · intro h
    exact absurd (mem_powerset_self P) h

set_option linter.deprecated false in
theorem restrictedPair_delta_left (b : V →ₗ[R] V →ₗ[R] R) (P : Finset S) {W : Finset S → V}
    (v : V) (hW : ∀ K ⊆ P, W K = if K = ∅ then v else 0) (W' : Finset S → V) :
    restrictedPair b P W W' = (-1 : R) ^ P.card * b v (W' P) := by
  rw [restrictedPair_apply, sum_eq_single ∅]
  · rw [hW ∅ (empty_subset P), if_pos rfl, sdiff_empty]
  · intro K hK hne
    rw [hW K (mem_powerset.mp hK), if_neg hne, map_zero, LinearMap.zero_apply, mul_zero]
  · intro h
    exact absurd (empty_mem_powerset P) h

set_option linter.unusedSectionVars false in
theorem union_singleton_eq (K : Finset S) (a : S) : K ∪ {a} = insert a K := by
  ext x
  simp

theorem insert_compl_pair {A B : S} (hAB : A ≠ B) :
    insert A (univ \ {A, B}) = univ \ ({B} : Finset S) := by
  ext x
  simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
  constructor
  · rintro (rfl | hx)
    · exact hAB
    · exact fun h => hx (by simp [h])
  · intro hx
    by_cases h : x = A
    · exact Or.inl h
    · right
      simp [h, hx]

theorem insert_compl_pair' {A B : S} (hAB : A ≠ B) :
    insert B (univ \ {A, B}) = univ \ ({A} : Finset S) := by
  rw [pair_comm]
  exact insert_compl_pair hAB.symm

theorem card_compl_pair {A B : S} (hAB : A ≠ B) :
    (univ \ ({A, B} : Finset S)).card = Fintype.card S - 2 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hAB]

theorem localTerm_eq (b : V →ₗ[R] V →ₗ[R] R) {A B : S} (hAB : A ≠ B) (c₁ : R) {G : Type} [Mul G]
    (C : G → Finset S → V) (yl zl : G → V) (η : G → S → R) (α : G → R) (g h : G) :
    localTerm b A B c₁ C yl zl η α g h =
      c₁ * (-b (C g (univ \ {B}) - yl g) (C h {B} + η g B • C h ∅) -
        b (C g (univ \ {A}) - zl g) (C h {A} + η g A • C h ∅)) -
      c₁ * (H₀ (restrictedPair b (univ \ {A, B}))
        ⟨C g, faceComponent (C g) {A}, faceComponent (C g) {B}, α g, η g A, η g B⟩
        ⟨sqAct id (fun s => if s ∈ univ \ {A, B} then η g s else 0) (C h),
          sqAct id (fun s => if s ∈ univ \ {A, B} then η g s else 0) (faceComponent (C h) {A}),
          sqAct id (fun s => if s ∈ univ \ {A, B} then η g s else 0) (faceComponent (C h) {B}),
          α h, η h A, η h B⟩ +
        restrictedPair b (univ \ {A, B}) (faceComponent (C g) {A, B})
          (sqAct id (fun s => if s ∈ univ \ {A, B} then η g s else 0) (C h))) := by
  have hne : univ \ ({B} : Finset S) ≠ univ \ {A} := by
    intro h
    have : A ∈ univ \ ({B} : Finset S) := by simp [hAB]
    rw [h] at this
    simp at this
  rw [localTerm]
  rw [sqPair_add_left, sqPair_single, sqPair_single, compl_compl_singleton,
    compl_compl_singleton, card_singleton, sqAct_singleton, sqAct_singleton]
  simp only [card_singleton, pow_one, neg_smul, one_smul]
  ring

theorem relationError_of_zero {G A' : Type} [Group G] [AddCommGroup A'] (φ τ : G) (q : ℕ)
    (ω : G → G → A') (h : ∀ i : ℕ, ω (τ ^ i) τ = 0) :
    B0198.Cohomology.relationError φ τ q ω = ω φ τ - ω (τ ^ q) φ := by
  rw [B0198.Cohomology.relationError, sum_eq_zero fun i _ => h i,
    show ω 1 τ = 0 by simpa using h 0, sub_zero, add_zero]

set_option linter.unusedSectionVars false in
theorem union_pair_eq (K : Finset S) (A B : S) : K ∪ {A, B} = insert A (insert B K) := by
  ext x
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

theorem localTerm_gamma (b : V →ₗ[R] V →ₗ[R] R) {A B : S} (hAB : A ≠ B) (c₁ : R) {G : Type}
    [Mul G] (C : G → Finset S → V) (yl zl : G → V) (η : G → S → R) (α : G → R)
    (hη : ∀ g, η g A = 0 ∧ η g B = 0 ∧ α g = 0)
    (hYZ : ∀ g J, J ⊆ univ \ {A, B} → C g (insert A J) = 0 ∧ C g (insert B J) = 0) (g h : G) :
    localTerm b A B c₁ C yl zl η α g h =
      -(c₁ * restrictedPair b (univ \ {A, B}) (faceComponent (C g) {A, B})
        (sqAct id (fun s => if s ∈ univ \ {A, B} then η g s else 0) (C h))) := by
  have hA0 : C h {A} = 0 := by simpa using (hYZ h ∅ (empty_subset _)).1
  have hB0 : C h {B} = 0 := by simpa using (hYZ h ∅ (empty_subset _)).2
  have hYg : ∀ K ⊆ univ \ {A, B}, faceComponent (C g) {A} K = 0 := fun K hK => by
    rw [faceComponent, union_singleton_eq]
    exact (hYZ g K hK).1
  have hZg : ∀ K ⊆ univ \ {A, B}, faceComponent (C g) {B} K = 0 := fun K hK => by
    rw [faceComponent, union_singleton_eq]
    exact (hYZ g K hK).2
  have hYh : ∀ K ⊆ univ \ {A, B}, faceComponent (C h) {A} K = 0 := fun K hK => by
    rw [faceComponent, union_singleton_eq]
    exact (hYZ h K hK).1
  rw [localTerm_eq b hAB, hA0, hB0, (hη g).1, (hη g).2.1, H₀]
  simp only [(hη g).2.2, (hη h).2.1, zero_smul, add_zero,
    map_zero, sub_zero, neg_zero, mul_zero,
    restrictedPair_vanish_left b _ hZg, restrictedPair_vanish_left b _ hYg]
  ring

theorem localTerm_endpoint (b : V →ₗ[R] V →ₗ[R] R) {A B : S} (hAB : A ≠ B) (c₁ : R) {G : Type}
    [Mul G] (C : G → Finset S → V) (yl zl : G → V) (η : G → S → R) (α : G → R)
    (hP0 : ∀ g, ∀ x ∈ univ \ {A, B}, η g x = 0) (hF : ∀ g J, J ⊆ univ \ {A, B} → C g J = 0)
    (g h : G) :
    localTerm b A B c₁ C yl zl η α g h =
      c₁ * (-b (C g (univ \ {B}) - yl g) (C h {B}) - b (C g (univ \ {A}) - zl g) (C h {A})) -
      c₁ * (-restrictedPair b (univ \ {A, B}) (faceComponent (C g) {B})
        (faceComponent (C h) {A}) - 2 * α g * η h B) := by
  have hη0 : ∀ x, (fun s => if s ∈ univ \ {A, B} then η g s else 0) x = 0 := by
    intro x
    show (if x ∈ univ \ {A, B} then η g x else 0) = 0
    split_ifs with hx
    · exact hP0 g x hx
    · rfl
  have h0 : C h ∅ = 0 := hF h ∅ (empty_subset _)
  have hFg : ∀ K ⊆ univ \ {A, B}, C g K = 0 := fun K hK => hF g K hK
  have hFh : ∀ K ⊆ univ \ {A, B}, C h K = 0 := fun K hK => hF h K hK
  rw [localTerm_eq b hAB, sqAct_eq_self hη0, sqAct_eq_self hη0, sqAct_eq_self hη0, h0, H₀]
  simp only [smul_zero, add_zero, restrictedPair_vanish_right b _ hFg,
    restrictedPair_vanish_right b _ hFh,
    zero_mul, sub_zero]

set_option linter.deprecated false in
theorem endpointLocalValues : EndpointLocalValues := by
  intro G _ R _ _ V _ _ S _ _ b A B c₁ τ φ q hAB hq C yl zl η α
  dsimp only
  have hSB : insert A (univ \ {A, B}) = univ \ ({B} : Finset S) := insert_compl_pair hAB
  have hSA : insert B (univ \ {A, B}) = univ \ ({A} : Finset S) := insert_compl_pair' hAB
  refine ⟨fun hη hYZ hF hD => ?_, fun e γ s hP0 hB0 hF hYτ hZ htop hzl => ?_,
    fun σ e γ s hσ hsign hP0 hA0 hBτ hF hZτ hZq hY hα htop hyl => ?_⟩
  · have hω := localTerm_gamma b hAB c₁ C yl zl η α hη hYZ
    have hDv : ∀ i (K : Finset S), K ⊆ univ \ {A, B} →
        faceComponent (C (τ ^ i)) {A, B} K = 0 := by
      intro i K hK
      rw [faceComponent, union_pair_eq]
      exact hD i K hK
    rw [relationError_of_zero]
    · rw [hω, hω, restrictedPair_vanish_right b _ (fun K hK => sqAct_vanish _ hF hK),
        restrictedPair_vanish_left b _ (hDv q)]
      simp
    · intro i
      rw [hω, restrictedPair_vanish_left b _ (hDv i)]
      simp
  · have hω := localTerm_endpoint b hAB c₁ C yl zl η α hP0 hF
    have hZv : ∀ i (K : Finset S), K ⊆ univ \ {A, B} →
        faceComponent (C (τ ^ i)) {B} K = 0 := by
      intro i K hK
      rw [faceComponent, union_singleton_eq]
      exact hZ i K hK
    have hzero : ∀ i (h' : G), localTerm b A B c₁ C yl zl η α (τ ^ i) h' = 0 := by
      intro i h'
      have hS : C (τ ^ i) (univ \ {A}) = 0 := by
        rw [← hSA]
        exact hZ i _ le_rfl
      rw [hω, (htop i).1, (htop i).2.1, (htop i).2.2, hS, restrictedPair_vanish_left b _ (hZv i)]
      simp [hB0 h']
    rw [relationError_of_zero _ _ _ _ (fun i => hzero i τ), hzero q φ, hω]
    have hτB : C τ {B} = 0 := by
      have := hZ 1 ∅ (empty_subset _)
      simpa using this
    have hτA : C τ {A} = (e * γ) • s := by
      have := hYτ ∅ (empty_subset _)
      simpa using this
    have hYτ' : restrictedPair b (univ \ {A, B}) (faceComponent (C φ) {B})
        (faceComponent (C τ) {A}) = b (C φ (univ \ {A})) ((e * γ) • s) := by
      rw [restrictedPair_congr b (W₂ := faceComponent (C φ) {B}) (W'₂ := Pi.single ∅ ((e * γ) • s))
        (fun K _ => rfl) (fun K hK => ?_), restrictedPair_single_right, faceComponent,
        union_singleton_eq, hSA]
      rw [faceComponent, union_singleton_eq, hYτ K hK]
      by_cases hK0 : K = ∅
      · rw [if_pos hK0, hK0, Pi.single_eq_same]
      · rw [if_neg hK0, Pi.single_eq_of_ne hK0]
    rw [hτB, hτA, hzl, hYτ', hB0 τ]
    simp only [map_zero, sub_zero]
    ring
  · have hω := localTerm_endpoint b hAB c₁ C yl zl η α hP0 hF
    have hYv : ∀ i (K : Finset S), K ⊆ univ \ {A, B} →
        faceComponent (C (τ ^ i)) {A} K = 0 := by
      intro i K hK
      rw [faceComponent, union_singleton_eq]
      exact hY i K hK
    have hSi : ∀ i, C (τ ^ i) (univ \ {B}) = 0 := by
      intro i
      rw [← hSB]
      exact hY i _ le_rfl
    have hYv1 : ∀ K ⊆ univ \ {A, B}, faceComponent (C τ) {A} K = 0 := by
      simpa using hYv 1
    have hzero : ∀ i, localTerm b A B c₁ C yl zl η α (τ ^ i) τ = 0 := by
      intro i
      rw [hω, hSi i, (htop i).1, (htop i).2.1, (htop i).2.2,
        restrictedPair_vanish_right b _ hYv1, hα i]
      simp
    rw [relationError_of_zero _ _ _ _ hzero, hω, hω, hSi q, (htop q).1, (htop q).2.1,
      (htop q).2.2, hα q]
    have hτB : C τ {B} = (e * γ) • s := by
      have := hZτ ∅ (empty_subset _)
      simpa using this
    have hτA : C τ {A} = 0 := by
      have := hY 1 ∅ (empty_subset _)
      simpa using this
    have h1 : restrictedPair b (univ \ {A, B}) (faceComponent (C φ) {B})
        (faceComponent (C τ) {A}) = 0 := by
      exact restrictedPair_vanish_right b _ hYv1
    have h2 : restrictedPair b (univ \ {A, B}) (faceComponent (C (τ ^ q)) {B})
        (faceComponent (C φ) {A}) =
        (-1 : R) ^ (Fintype.card S - 2) * σ * b (C φ (univ \ {B})) ((e * γ) • s) := by
      rw [restrictedPair_delta_left b _ ((e * γ) • s), card_compl_pair hAB, faceComponent,
        union_singleton_eq, hSB, hσ]
      · ring
      · intro K hK
        simp only [faceComponent, union_singleton_eq]
        rw [hZq K hK, hZτ K hK]
    have h3 : xiForm (restrictedPair b (univ \ {A, B}))
        (α φ, faceComponent (C φ) {A} - η φ A • C φ, -η φ A) (0, Pi.single ∅ (γ • s), -γ) =
        -γ * α φ + γ * b (C φ (univ \ {B})) s := by
      simp only [xiForm, hA0 φ, zero_smul, sub_zero, neg_zero, restrictedPair_single_right,
        faceComponent, union_singleton_eq, hSB, map_smul, smul_eq_mul, mul_zero,
        mul_neg]
      ring
    rw [hτB, hτA, hyl, h1, h2, h3, hBτ]
    simp only [map_zero, LinearMap.zero_apply, sub_zero, zero_sub, map_smul, smul_eq_mul,
      mul_zero, neg_zero]
    linear_combination (-(c₁ * (e * γ) * b (C φ (univ \ {B})) s)) * hsign

end B0199.Moment.Algebra
