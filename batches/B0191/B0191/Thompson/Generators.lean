module

public import B0191.Thompson.Codes
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Commutator.Basic

@[expose] public section

namespace B0191

open Statements

open scoped commutatorElement

noncomputable section

instance (a b : List Bool) : Decidable (Incomparable a b) :=
  inferInstanceAs (Decidable (¬ a <+: b ∧ ¬ b <+: a))

theorem incomparable_false_true (a b : List Bool) : Incomparable (false :: a) (true :: b) := by
  simp [Incomparable]

theorem incomparable_cons_cons {c : Bool} {a b : List Bool} :
    Incomparable (c :: a) (c :: b) ↔ Incomparable a b := by
  simp [Incomparable]

def baseSwapPairs : List (List Bool × List Bool) :=
  [([false], [true]), ([false, false], [true]), ([true, false], [true, true]),
    ([false], [true, false]), ([false, false], [true, false])]

def generatorSet : Finset (Equiv.Perm (ℕ → Bool)) := by
  classical
  exact ((([[], [false], [true]] : List (List Bool)).flatMap fun p =>
    baseSwapPairs.map fun t => prefixEmbedding p (cylinderSwap t.1 t.2))).toFinset

abbrev generatedSubgroup : Subgroup (Equiv.Perm (ℕ → Bool)) :=
  Subgroup.closure (generatorSet : Set (Equiv.Perm (ℕ → Bool)))

theorem mem_generatorSet {p : List Bool} {t : List Bool × List Bool}
    (hp : p ∈ ([[], [false], [true]] : List (List Bool))) (ht : t ∈ baseSwapPairs) :
    prefixEmbedding p (cylinderSwap t.1 t.2) ∈ generatorSet := by
  classical
  simp only [generatorSet, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨p, hp, t, ht, rfl⟩

theorem generator_mem {p : List Bool} {t : List Bool × List Bool}
    (hp : p ∈ ([[], [false], [true]] : List (List Bool))) (ht : t ∈ baseSwapPairs) :
    prefixEmbedding p (cylinderSwap t.1 t.2) ∈ generatedSubgroup :=
  Subgroup.subset_closure (mem_generatorSet hp ht)

theorem base_mem {t : List Bool × List Bool} (ht : t ∈ baseSwapPairs) :
    cylinderSwap t.1 t.2 ∈ generatedSubgroup := by
  have := generator_mem (p := []) (by decide) ht
  rwa [prefixEmbedding_nil] at this

def halfSwap : Equiv.Perm (ℕ → Bool) := cylinderSwap [false] [true]

def rotation : Equiv.Perm (ℕ → Bool) :=
  cylinderSwap [true, false] [true, true] *
    (cylinderSwap [false] [true] * cylinderSwap [false, false] [true])

theorem halfSwap_mem : halfSwap ∈ generatedSubgroup :=
  base_mem (t := ([false], [true])) (by decide)

theorem rotation_mem : rotation ∈ generatedSubgroup := by
  have h3 : cylinderSwap [true, false] [true, true] ∈ generatedSubgroup := by
    have := generator_mem (p := [true]) (t := ([false], [true])) (by decide) (by decide)
    rwa [prefixEmbedding_cylinderSwap] at this
  exact Subgroup.mul_mem _ h3 (Subgroup.mul_mem _ halfSwap_mem
    (base_mem (t := ([false, false], [true])) (by decide)))

theorem replacesPrefix_halfSwap_false : ReplacesPrefix halfSwap [false] [true] :=
  replacesPrefix_cylinderSwap_left (by decide)

theorem replacesPrefix_halfSwap_true : ReplacesPrefix halfSwap [true] [false] :=
  replacesPrefix_cylinderSwap_right (by decide)

theorem replacesPrefix_rotation_00 : ReplacesPrefix rotation [false, false] [false] :=
  ((replacesPrefix_cylinderSwap_left (by decide)).mul
    (replacesPrefix_cylinderSwap_right (by decide))).mul
    (replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide))

theorem replacesPrefix_rotation_01 : ReplacesPrefix rotation [false, true] [true, false] :=
  ((replacesPrefix_cylinderSwap_of_incomparable (by decide) (by decide)).mul
    ((replacesPrefix_cylinderSwap_left (a := [false]) (b := [true]) (by decide)).append
      [true])).mul (replacesPrefix_cylinderSwap_right (by decide))

theorem replacesPrefix_rotation_1 : ReplacesPrefix rotation [true] [true, true] :=
  ((replacesPrefix_cylinderSwap_right (by decide)).mul
    ((replacesPrefix_cylinderSwap_left (a := [false]) (b := [true]) (by decide)).append
      [false])).mul (replacesPrefix_cylinderSwap_left (by decide))

theorem mem_of_conj {g h : Equiv.Perm (ℕ → Bool)} (hg : g ∈ generatedSubgroup)
    (hh : h ∈ generatedSubgroup) : h * g * h⁻¹ ∈ generatedSubgroup :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hg) (Subgroup.inv_mem _ hh)

theorem prefixEmbedding_two_mem {t : List Bool × List Bool} (ht : t ∈ baseSwapPairs)
    (c d : Bool) : prefixEmbedding [c, d] (cylinderSwap t.1 t.2) ∈ generatedSubgroup := by
  set s := cylinderSwap t.1 t.2
  have h0 : prefixEmbedding [false] s ∈ generatedSubgroup := generator_mem (by decide) ht
  have h1 : prefixEmbedding [true] s ∈ generatedSubgroup := generator_mem (by decide) ht
  have h00 : prefixEmbedding [false, false] s ∈ generatedSubgroup := by
    rw [← conj_prefixEmbedding replacesPrefix_rotation_00.inv s]
    exact mem_of_conj h0 (Subgroup.inv_mem _ rotation_mem)
  have h11 : prefixEmbedding [true, true] s ∈ generatedSubgroup := by
    rw [← conj_prefixEmbedding replacesPrefix_rotation_1 s]
    exact mem_of_conj h1 rotation_mem
  cases c <;> cases d
  · exact h00
  · rw [← conj_prefixEmbedding (q := [false, true])
      (replacesPrefix_halfSwap_true.append [true]) s]
    exact mem_of_conj h11 halfSwap_mem
  · rw [← conj_prefixEmbedding (q := [true, false])
      (replacesPrefix_halfSwap_false.append [false]) s]
    exact mem_of_conj h00 halfSwap_mem
  · exact h11

theorem prefixEmbedding_single_mem (c : Bool) {g : Equiv.Perm (ℕ → Bool)}
    (hg : g ∈ generatedSubgroup) : prefixEmbedding [c] g ∈ generatedSubgroup := by
  refine Subgroup.closure_induction (fun g hg => ?_) ?_ (fun g h _ _ hg hh => ?_)
    (fun g _ hg => ?_) hg
  · classical
    simp only [generatorSet, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
      List.mem_map] at hg
    obtain ⟨p, hp, t, ht, rfl⟩ := hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [prefixEmbedding_nil]
      exact generator_mem (by cases c <;> decide) ht
    · rw [prefixEmbedding_append]
      exact prefixEmbedding_two_mem ht c false
    · rw [prefixEmbedding_append]
      exact prefixEmbedding_two_mem ht c true
  · rw [map_one]
    exact Subgroup.one_mem _
  · rw [map_mul]
    exact Subgroup.mul_mem _ hg hh
  · rw [map_inv]
    exact Subgroup.inv_mem _ hg

theorem prefixEmbedding_mem_generated (w : List Bool) {g : Equiv.Perm (ℕ → Bool)}
    (hg : g ∈ generatedSubgroup) : prefixEmbedding w g ∈ generatedSubgroup := by
  induction w with
  | nil => rwa [prefixEmbedding_nil]
  | cons c w ih =>
    rw [show c :: w = [c] ++ w from rfl, ← prefixEmbedding_append]
    exact prefixEmbedding_single_mem c ih

theorem exists_replacesPrefix_false (c : Bool) (a : List Bool) :
    ∃ h ∈ generatedSubgroup, ReplacesPrefix h [false] (c :: a) := by
  induction a generalizing c with
  | nil =>
    cases c
    · exact ⟨1, Subgroup.one_mem _, replacesPrefix_one _⟩
    · exact ⟨halfSwap, halfSwap_mem, replacesPrefix_halfSwap_false⟩
  | cons d a ih =>
    obtain ⟨h, hG, hh⟩ := ih d
    have hP := replacesPrefix_prefixEmbedding hh [c]
    cases c
    · exact ⟨prefixEmbedding [false] h * rotation⁻¹,
        Subgroup.mul_mem _ (prefixEmbedding_mem_generated _ hG)
          (Subgroup.inv_mem _ rotation_mem), replacesPrefix_rotation_00.inv.mul hP⟩
    · exact ⟨prefixEmbedding [true] h * cylinderSwap [false] [true, false],
        Subgroup.mul_mem _ (prefixEmbedding_mem_generated _ hG)
          (base_mem (t := ([false], [true, false])) (by decide)),
        (replacesPrefix_cylinderSwap_left (by decide)).mul hP⟩

theorem cylinderSwap_false_true_mem (a b : List Bool) :
    cylinderSwap (false :: a) (true :: b) ∈ generatedSubgroup := by
  cases a with
  | nil =>
    cases b with
    | nil => exact halfSwap_mem
    | cons e b =>
      obtain ⟨h, hG, hh⟩ := exists_replacesPrefix_false e b
      rw [← conj_cylinderSwap (a := [false]) (b := [true, false]) (a' := [false])
        (b' := true :: e :: b) (by decide)
        (incomparable_false_true _ _)
        (replacesPrefix_prefixEmbedding_of_incomparable (by decide) h)
        (replacesPrefix_prefixEmbedding hh [true])]
      exact mem_of_conj (base_mem (t := ([false], [true, false])) (by decide))
        (prefixEmbedding_mem_generated _ hG)
  | cons e a =>
    obtain ⟨h, hG, hh⟩ := exists_replacesPrefix_false e a
    cases b with
    | nil =>
      rw [← conj_cylinderSwap (a := [false, false]) (b := [true]) (a' := false :: e :: a)
        (b' := [true]) (by decide)
        (incomparable_false_true _ _)
        (replacesPrefix_prefixEmbedding hh [false])
        (replacesPrefix_prefixEmbedding_of_incomparable (by decide) h)]
      exact mem_of_conj (base_mem (t := ([false, false], [true])) (by decide))
        (prefixEmbedding_mem_generated _ hG)
    | cons f b =>
      obtain ⟨k, hK, hk⟩ := exists_replacesPrefix_false f b
      rw [← conj_cylinderSwap (g := prefixEmbedding [false] h * prefixEmbedding [true] k)
        (a := [false, false]) (b := [true, false]) (a' := false :: e :: a)
        (b' := true :: f :: b) (by decide)
        (incomparable_false_true _ _)
        ((replacesPrefix_prefixEmbedding_of_incomparable (by decide) k).mul
          (replacesPrefix_prefixEmbedding hh [false]))
        ((replacesPrefix_prefixEmbedding hk [true]).mul
          (replacesPrefix_prefixEmbedding_of_incomparable (incomparable_false_true _ _) h))]
      exact mem_of_conj (base_mem (t := ([false, false], [true, false])) (by decide))
        (Subgroup.mul_mem _ (prefixEmbedding_mem_generated _ hG)
          (prefixEmbedding_mem_generated _ hK))

theorem cylinderSwap_mem_generated (a b : List Bool) (h : Incomparable a b) :
    cylinderSwap a b ∈ generatedSubgroup := by
  induction a generalizing b with
  | nil => exact absurd List.nil_prefix h.1
  | cons c a ih =>
    cases b with
    | nil => exact absurd List.nil_prefix h.2
    | cons d b =>
      by_cases hcd : c = d
      · subst hcd
        have h' : Incomparable a b := incomparable_cons_cons.1 h
        have := prefixEmbedding_mem_generated [c] (ih b h')
        rwa [prefixEmbedding_cylinderSwap] at this
      · cases c <;> cases d
        · exact absurd rfl hcd
        · exact cylinderSwap_false_true_mem a b
        · rw [cylinderSwap_comm]
          exact cylinderSwap_false_true_mem b a
        · exact absurd rfl hcd

theorem thompsonV_eq_closure : thompsonV = generatedSubgroup := by
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun σ hσ =>
      mem_of_isPrefixReplacement _ cylinderSwap_mem_generated hσ
  · refine (Subgroup.closure_le _).2 fun σ hσ => ?_
    classical
    simp only [generatorSet, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
      List.mem_map] at hσ
    obtain ⟨p, -, t, -, rfl⟩ := hσ
    exact prefixEmbedding_mem p (cylinderSwap_mem _ _)

theorem thompsonV_fg : Group.FG thompsonV :=
  Subgroup.isMulFG_iff.2 ⟨generatorSet, thompsonV_eq_closure.symm⟩

theorem thompsonV_eq_closure_cylinderSwaps :
    thompsonV = Subgroup.closure {σ | ∃ a b, Incomparable a b ∧ σ = cylinderSwap a b} := by
  apply le_antisymm
  · rw [thompsonV_eq_closure]
    refine (Subgroup.closure_le _).2 fun σ hσ => ?_
    classical
    simp only [generatorSet, Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
      List.mem_map] at hσ
    obtain ⟨p, -, t, ht, rfl⟩ := hσ
    rw [prefixEmbedding_cylinderSwap]
    refine Subgroup.subset_closure ⟨_, _, incomparable_append p ?_, rfl⟩
    simp only [baseSwapPairs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
  · exact (Subgroup.closure_le _).2 fun σ ⟨a, b, _, hσ⟩ => hσ ▸ cylinderSwap_mem a b

theorem replacesPrefix_of_halves {g : Equiv.Perm (ℕ → Bool)} {a b : List Bool}
    (h0 : ReplacesPrefix g (a ++ [false]) (b ++ [false]))
    (h1 : ReplacesPrefix g (a ++ [true]) (b ++ [true])) : ReplacesPrefix g a b := by
  intro y
  rw [← prefixAppend_initialSegment 1 y]
  have hs : initialSegment 1 y = [y 0] := rfl
  rw [hs]
  cases y 0
  · rw [prefixAppend_append, h0, ← prefixAppend_append]
  · rw [prefixAppend_append, h1, ← prefixAppend_append]

theorem cylinderSwap_eq_commutator {a b : List Bool} (h : Incomparable a b) :
    cylinderSwap a b = ⁅cylinderSwap (a ++ [false]) (b ++ [false]),
      cylinderSwap (a ++ [false]) (a ++ [true]) * cylinderSwap (b ++ [false]) (b ++ [true])⁆ := by
  have hft : Incomparable [false] [true] := by decide
  have i00 : Incomparable (a ++ [false]) (b ++ [false]) := (h.append_left _).append_right _
  have i01 : Incomparable (a ++ [false]) (b ++ [true]) := (h.append_left _).append_right _
  have i10 : Incomparable (a ++ [true]) (b ++ [false]) := (h.append_left _).append_right _
  have i11 : Incomparable (a ++ [true]) (b ++ [true]) := (h.append_left _).append_right _
  have ia : Incomparable (a ++ [false]) (a ++ [true]) := incomparable_append a hft
  have ib : Incomparable (b ++ [false]) (b ++ [true]) := incomparable_append b hft
  set x := cylinderSwap (a ++ [false]) (b ++ [false])
  set k := cylinderSwap (a ++ [false]) (a ++ [true]) * cylinderSwap (b ++ [false]) (b ++ [true])
  have hk0 : ReplacesPrefix k (a ++ [false]) (a ++ [true]) :=
    (replacesPrefix_cylinderSwap_of_incomparable i00 i01).mul
      (replacesPrefix_cylinderSwap_left ia)
  have hk1 : ReplacesPrefix k (b ++ [false]) (b ++ [true]) :=
    (replacesPrefix_cylinderSwap_left ib).mul
      (replacesPrefix_cylinderSwap_of_incomparable i01.symm i11.symm)
  have hconj : k * x * k⁻¹ = cylinderSwap (a ++ [true]) (b ++ [true]) :=
    conj_cylinderSwap i00 i11 hk0 hk1
  have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (cylinderSwap_mul_self _ _)
  have hcomm : ⁅x, k⁆ = x * cylinderSwap (a ++ [true]) (b ++ [true]) := by
    rw [commutatorElement_def, ← hconj, hxinv]
    group
  rw [hcomm]
  symm
  apply eq_cylinderSwap h
  · refine replacesPrefix_of_halves ?_ ?_
    · exact (replacesPrefix_cylinderSwap_of_incomparable ia i01).mul
        (replacesPrefix_cylinderSwap_left i00)
    · exact (replacesPrefix_cylinderSwap_left i11).mul
        (replacesPrefix_cylinderSwap_of_incomparable i01.symm ib.symm)
  · refine replacesPrefix_of_halves ?_ ?_
    · exact (replacesPrefix_cylinderSwap_of_incomparable i10.symm ib).mul
        (replacesPrefix_cylinderSwap_right i00)
    · exact (replacesPrefix_cylinderSwap_right i11).mul
        (replacesPrefix_cylinderSwap_of_incomparable ia.symm i10)
  · intro y hya hyb
    rw [Equiv.Perm.mul_apply,
      cylinderSwap_apply_of_not (fun hh => hya (inCylinder_append hh))
        (fun hh => hyb (inCylinder_append hh)),
      cylinderSwap_apply_of_not (fun hh => hya (inCylinder_append hh))
        (fun hh => hyb (inCylinder_append hh))]

theorem exists_commutator_eq_cylinderSwap {a b : List Bool} (h : Incomparable a b) :
    ∃ x ∈ thompsonV, ∃ k ∈ thompsonV, cylinderSwap a b = ⁅x, k⁆ :=
  ⟨_, cylinderSwap_mem _ _, _, Subgroup.mul_mem _ (cylinderSwap_mem _ _) (cylinderSwap_mem _ _),
    cylinderSwap_eq_commutator h⟩

end

end B0191
