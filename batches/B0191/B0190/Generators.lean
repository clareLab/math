module

public import B0190.Statements.Main
public import B0187.Groups.Projective
public import B0187.Statements.Ranks
public import B0062.Elementary.FG
public import GroupApproximation.Leavitt.ElementaryRoots
public import Mathlib.Tactic.FinCases
public import Mathlib.GroupTheory.Commutator.Basic

public section

namespace B0190

open B0187 B0187.Statements GroupApproximation
open scoped commutatorElement

variable {R : Type*} [Ring R]

private theorem commutator_mem {G : Type*} [Group G] {K : Subgroup G} {x y : G}
    (hx : x ∈ K) (hy : y ∈ K) : ⁅x, y⁆ ∈ K := by
  rw [commutatorElement_def]
  exact K.mul_mem (K.mul_mem (K.mul_mem hx hy) (K.inv_mem hx)) (K.inv_mem hy)

private theorem commutator_right {G : Type*} [Group G] (x y z : G) (h : Commute x z) :
    ⁅x, y * z⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_mul_comm.mpr h.eq,
    mul_one, mul_inv_cancel_right]

private theorem commutator_left {G : Type*} [Group G] (x y z : G) (h : Commute y z) :
    ⁅x * y, z⁆ = ⁅x, z⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.mpr h.eq,
    mul_one, mul_inv_cancel, one_mul]

private theorem disjoint (i j k l : Fin 5) (h : j ≠ k) (h' : l ≠ i)
    (a b : R) (hij : i ≠ j := by decide) (hkl : k ≠ l := by decide) :
    Commute (elementaryUnit i j hij a) (elementaryUnit k l hkl b) :=
  elementaryUnit_commute_of_ne i j k l hij hkl h h' a b

private theorem coefficient {K : Subgroup (Matrix (Fin 5) (Fin 5) R)ˣ}
    (hu : ∀ i j h, elementaryUnit i j h (1 : R) ∈ K)
    {a : R} (ha : elementaryUnit (1 : Fin 5) 2 (by decide) a ∈ K) :
    a ∈ B0062.elementaryCoefficients 5 (by decide) K hu := by
  have row (j : Fin 5) (hj : 1 ≠ j) : elementaryUnit 1 j hj a ∈ K := by
    by_cases h : 2 = j
    · subst j
      exact ha
    exact elementaryUnit_mem_of_two_step K 1 2 j (by decide) h hj a ha (hu 2 j h)
  have col (i j : Fin 5) (h : i ≠ j) (hj : 1 ≠ j) : elementaryUnit i j h a ∈ K := by
    by_cases hi : i = 1
    · subst i
      exact row j h
    have hc := commutator_mem (hu i 1 hi) (row j hj)
    rwa [elementaryUnit_commutator i 1 j hi hj h, one_mul] at hc
  intro i j h
  by_cases hj : 1 = j
  · subst j
    obtain ⟨k, hk, hk'⟩ := Fin.exists_ne_and_ne_of_two_lt i 1 (by decide)
    exact elementaryUnit_mem_of_two_step K i k 1 hk.symm hk' h a
      (col i k hk.symm hk'.symm) (hu k 1 hk')
  exact col i j h hj

set_option maxHeartbeats 800000 in
private theorem generates (g : Fin 2 → R) (hg : Subring.closure (Set.range g) = ⊤)
    (K : Subgroup (Matrix (Fin 5) (Fin 5) R)ˣ)
    (ha : elementaryUnit 0 1 (by decide) 1 *
      (elementaryUnit 3 2 (by decide) (g 0) * elementaryUnit 4 2 (by decide) (g 1)) ∈ K)
    (h12 : elementaryUnit 1 2 (by decide) 1 ∈ K)
    (h23 : elementaryUnit 2 3 (by decide) 1 ∈ K)
    (h34 : elementaryUnit 3 4 (by decide) 1 ∈ K)
    (h40 : elementaryUnit 4 0 (by decide) 1 ∈ K) : elementaryGroup (Fin 5) R ≤ K := by
  have h02 := commutator_mem ha h12
  rw [commutator_left _ _ _ (Commute.mul_left
    (disjoint 3 2 1 2 (by decide) (by decide) _ _)
    (disjoint 4 2 1 2 (by decide) (by decide) _ _)),
    elementaryUnit_commutator (0 : Fin 5) 1 2 (by decide) (by decide) (by decide),
    one_mul] at h02
  have h41 := commutator_mem h40 ha
  rw [commutator_right _ _ _ (Commute.mul_right
    (disjoint 4 0 3 2 (by decide) (by decide) _ _)
    (disjoint 4 0 4 2 (by decide) (by decide) _ _)),
    elementaryUnit_commutator (4 : Fin 5) 0 1 (by decide) (by decide) (by decide),
    one_mul] at h41
  have step (i j k : Fin 5) (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) :=
    elementaryUnit_mem_of_two_step K i j k h h' h'' (1 : R)
  have h31 := step 3 4 1 (by decide) (by decide) (by decide) h34 h41
  have h21 := step 2 3 1 (by decide) (by decide) (by decide) h23 h31
  have h01 := step 0 2 1 (by decide) (by decide) (by decide) h02 h21
  have h03 := step 0 2 3 (by decide) (by decide) (by decide) h02 h23
  have h04 := step 0 3 4 (by decide) (by decide) (by decide) h03 h34
  have h30 := step 3 4 0 (by decide) (by decide) (by decide) h34 h40
  have h20 := step 2 3 0 (by decide) (by decide) (by decide) h23 h30
  have h10 := step 1 2 0 (by decide) (by decide) (by decide) h12 h20
  have out (j : Fin 5) (h : 0 ≠ j) : elementaryUnit 0 j h (1 : R) ∈ K := by
    fin_cases j
    · exact (h rfl).elim
    · exact h01
    · exact h02
    · exact h03
    · exact h04
  have back (i : Fin 5) (h : i ≠ 0) : elementaryUnit i 0 h (1 : R) ∈ K := by
    fin_cases i
    · exact (h rfl).elim
    · exact h10
    · exact h20
    · exact h30
    · exact h40
  have hu (i j : Fin 5) (h : i ≠ j) : elementaryUnit i j h (1 : R) ∈ K := by
    by_cases hi : i = 0
    · subst i
      exact out j h
    by_cases hj : 0 = j
    · subst j
      exact back i h
    exact elementaryUnit_mem_of_two_step K i 0 j hi hj h 1 (back i hi) (out j hj)
  have hd := K.mul_mem (K.inv_mem h01) ha
  rw [inv_mul_cancel_left] at hd
  have ht : (⊤ : Subring R) ≤ B0062.elementaryCoefficients 5 (by decide) K hu := by
    rw [← hg, Subring.closure_le]
    rintro _ ⟨i, rfl⟩
    apply coefficient hu
    fin_cases i
    · have h := commutator_mem (hu 1 3 (by decide)) hd
      rw [commutator_right _ _ _ (disjoint 1 3 4 2
        (by decide) (by decide) _ _),
        elementaryUnit_commutator (1 : Fin 5) 3 2 (by decide) (by decide) (by decide),
        one_mul] at h
      exact h
    · rw [(elementaryUnit_commute_of_ne (3 : Fin 5) 2 4 2 (by decide) (by decide)
        (by decide) (by decide) (g 0) (g 1)).eq] at hd
      have h := commutator_mem (hu 1 4 (by decide)) hd
      rw [commutator_right _ _ _ (disjoint 1 4 3 2
        (by decide) (by decide) _ _),
        elementaryUnit_commutator (1 : Fin 5) 4 2 (by decide) (by decide) (by decide),
        one_mul] at h
      exact h
  rw [elementaryGroup, Subgroup.closure_le]
  rintro _ ⟨i, j, h, a, rfl⟩
  exact ht (Subring.mem_top a) i j h

theorem five_generators_explicit {S : Type*} [Group S] (g : Fin 2 → R)
    (hg : Subring.closure (Set.range g) = ⊤)
    (π : ElementaryGroup 5 R →* S) (hπ : Function.Surjective π) :
    Subgroup.closure (Set.range (π ∘ Statements.elementaryGenerators g)) = ⊤ := by
  let t : Fin 5 → ElementaryGroup 5 R :=
    ![elementaryRoot 0 1 (by decide) 1 *
        (elementaryRoot 3 2 (by decide) (g 0) * elementaryRoot 4 2 (by decide) (g 1)),
      elementaryRoot 1 2 (by decide) 1, elementaryRoot 2 3 (by decide) 1,
      elementaryRoot 3 4 (by decide) 1, elementaryRoot 4 0 (by decide) 1]
  let H := Subgroup.closure (Set.range (π ∘ t))
  let K := (H.comap π).map (ElementaryGroup 5 R).subtype
  have ht (i : Fin 5) : (t i).val ∈ K :=
    ⟨t i, Subgroup.subset_closure (show π (t i) ∈ Set.range (π ∘ t) from ⟨i, rfl⟩), rfl⟩
  have he : ElementaryGroup 5 R ≤ K := generates g hg K (ht 0) (ht 1) (ht 2) (ht 3) (ht 4)
  change H = ⊤
  refine top_unique ?_
  intro x _
  obtain ⟨y, rfl⟩ := hπ x
  obtain ⟨z, hz, heq⟩ := he y.property
  have h : z = y := Subtype.ext heq
  subst z
  exact hz

theorem five_generators {S : Type*} [Group S] (hg : IsGeneratedAsRing 2 R)
    (π : ElementaryGroup 5 R →* S) (hπ : Function.Surjective π) :
    ∃ t : Fin 5 → S, Subgroup.closure (Set.range t) = ⊤ := by
  obtain ⟨g, hg⟩ := hg
  exact ⟨π ∘ Statements.elementaryGenerators g, five_generators_explicit g hg π hπ⟩

end B0190
