module

public import B0009.SpaceTransfer

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

def Substitution (F : BlockCNF) (read : SubstFn) (expand : Clause → BlockCNF) : Prop :=
  ∀ C ∈ F, ∀ a, Sat read a C ↔ ∀ U ∈ expand C, Sat idSubst a U

variable {F : BlockCNF} {read : SubstFn} {expand : Clause → BlockCNF}
    {B : Blocks} {A : Clause} {k r c l : Nat}

theorem Substitution.origin (h : Substitution F read expand) :
    Origin F (F.biUnion expand) read := by
  intro U hu
  obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hu
  exact ⟨A, ha, fun a hit => (h A ha a).mp hit _ mem⟩

def bitSet (B : Blocks) (A : Clause) : Finset Nat := A.biUnion (fun l => B l.1)

def pattern (T : Finset Nat) : Assignment := fun i => decide (i ∈ T)

def exclude (V T : Finset Nat) : Clause := V.image fun i => (i, !pattern T i)

open scoped Classical in
noncomputable def expansion (B : Blocks) (read : SubstFn) (A : Clause) : BlockCNF :=
  let V := bitSet B A
  (V.powerset.filter fun T => ¬ Sat read (pattern T) A).image (exclude V)

theorem exclude_iff (V T : Finset Nat) (a : Assignment) :
    ¬ Sat idSubst a (exclude V T) ↔ ∀ i ∈ V, a i = pattern T i := by
  constructor
  · intro no i hi
    by_contra ne
    exact no ⟨(i, !pattern T i), mem_image_of_mem _ hi, Bool.eq_not_of_ne ne⟩
  · rintro same ⟨l, hl, on⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
    change a i = !pattern T i at on
    rw [same i hi] at on
    simp at on

theorem expansion_spec (free : NonAuthoritarian k (blocks F) B read) :
    Substitution F read (expansion B read) := by
  classical
  intro A ha a
  let V := bitSet B A
  have preserve (x y : Assignment) (eq : ∀ i ∈ V, x i = y i) :
      Sat read x A → Sat read y A := by
    rintro ⟨l, hl, on⟩
    have same := free.locality _ (mem_blocks ha hl) x y
      (fun i hi => eq i (mem_biUnion.mpr ⟨l, hl, hi⟩))
    exact ⟨l, hl, same.symm.trans on⟩
  constructor
  · intro hit U hu
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hu
    by_contra fail
    exact (mem_filter.mp ht).2 (preserve _ _ ((exclude_iff V T a).mp fail) hit)
  · intro yes
    let T := V.filter (fun i => a i)
    have eq (i : Nat) (hi : i ∈ V) : a i = pattern T i := by simp [pattern, T, hi]
    by_contra fail
    have bad : ¬ Sat read (pattern T) A :=
      fun hit => fail (preserve _ _ (fun i hi => (eq i hi).symm) hit)
    have mem : exclude V T ∈ expansion B read A :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), bad⟩)
    exact (exclude_iff V T a).mpr eq (yes _ mem)

theorem expansion_size (width : A.card ≤ c) (size : ∀ l ∈ A, (B l.1).card ≤ r) :
    (expansion B read A).card ≤ 2^(c*r) ∧
      ∀ U ∈ expansion B read A, ProperClause U ∧ U.card ≤ c*r := by
  classical
  have le : (bitSet B A).card ≤ c*r :=
    (card_biUnion_le_card_mul A (fun l => B l.1) r size).trans (Nat.mul_le_mul_right _ width)
  constructor
  · refine (card_image_le.trans (card_filter_le _ _)).trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) le
  · intro U hu
    obtain ⟨T, _, rfl⟩ := mem_image.mp hu
    refine ⟨(proper_iff _).mpr ⟨pattern T, ?_⟩, card_image_le.trans le⟩
    intro l hl
    obtain ⟨i, _, rfl⟩ := mem_image.mp hl
    simp

noncomputable def xorSubstitute (F : BlockCNF) (B : Blocks) :=
  F.biUnion (expansion B (xorSubst B))

end B0009.Resolution
