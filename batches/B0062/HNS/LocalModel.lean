module

public import HNS.Complete
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Tactic.Push

/-!
# Local models: words behave as in the group off a small set

For a finite set `S` of a group `G` and permutations `ρ s` of a finite set `V`,
`LocalRel ρ B R` says that off the exceptional set `B`, words of length at most
`R` in the generators act as their values in `G` do: equal values give equal
images, and a value different from `1` moves the point.

`exists_localRel` produces such a `B` on a core `K` of an ambient permutation
model `act : G → Perm W`, from an ambient bad set that contains the points where
a generator leaves the core, where multiplicativity fails, or where a non-trivial
short element has a fixed point.  The size of `B` is at most
`(1 + |S|) ^ R` times the size of the bad set inside the core.
-/

@[expose] public section

namespace HNS

open Finset

variable {G : Type*} [Group G] {S : Finset G}

/-- Evaluate a word in the generators as a permutation. -/
def evalWord {V : Type*} (ρ : ↥S → Equiv.Perm V) (u : List ↥S) : Equiv.Perm V :=
  (u.map ρ).prod

/-- The value of a word in the group. -/
def wordValue (u : List ↥S) : G := (u.map fun s ↦ (s : G)).prod

@[simp] theorem evalWord_nil {V : Type*} (ρ : ↥S → Equiv.Perm V) :
    evalWord ρ ([] : List ↥S) = 1 := rfl

@[simp] theorem evalWord_cons {V : Type*} (ρ : ↥S → Equiv.Perm V) (s : ↥S) (u : List ↥S) :
    evalWord ρ (s :: u) = ρ s * evalWord ρ u := by
  simp [evalWord]

theorem evalWord_append {V : Type*} (ρ : ↥S → Equiv.Perm V) (u u' : List ↥S) :
    evalWord ρ (u ++ u') = evalWord ρ u * evalWord ρ u' := by
  simp [evalWord]

@[simp] theorem wordValue_nil : wordValue ([] : List ↥S) = 1 := rfl

@[simp] theorem wordValue_cons (s : ↥S) (u : List ↥S) :
    wordValue (s :: u) = (s : G) * wordValue u := by
  simp [wordValue]

theorem wordValue_append (u u' : List ↥S) :
    wordValue (u ++ u') = wordValue u * wordValue u' := by
  simp [wordValue]

/-- Off `B`, words of length at most `R` act as their values in the group. -/
structure LocalRel {V : Type*} (ρ : ↥S → Equiv.Perm V) (B : Finset V) (R : ℕ) : Prop where
  rel : ∀ u u' : List ↥S, u.length ≤ R → u'.length ≤ R → wordValue u = wordValue u' →
    ∀ x, x ∉ B → evalWord ρ u x = evalWord ρ u' x
  sep : ∀ u : List ↥S, u.length ≤ R → wordValue u ≠ 1 →
    ∀ x, x ∉ B → evalWord ρ u x ≠ x

section Ambient

variable {W : Type*} [DecidableEq W] {K : Finset W}

open Classical in
/-- The points of the core whose forward `k`-neighbourhood avoids the bad set. -/
noncomputable def goodSet (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) : ℕ → Finset ↥K
  | 0 => Finset.univ.filter fun x ↦ (x : W) ∉ Bad
  | k + 1 => (goodSet ρ Bad k).filter fun x ↦ ∀ s : ↥S, ρ s x ∈ goodSet ρ Bad k

theorem goodSet_succ_subset (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) (k : ℕ) :
    goodSet ρ Bad (k + 1) ⊆ goodSet ρ Bad k := by
  classical
  intro x hx
  rw [goodSet] at hx
  exact (Finset.mem_filter.mp hx).1

theorem goodSet_subset_zero (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) (k : ℕ) :
    goodSet ρ Bad k ⊆ goodSet ρ Bad 0 := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact (goodSet_succ_subset ρ Bad k).trans ih

theorem notMem_bad_of_mem_goodSet (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) {k : ℕ}
    {x : ↥K} (hx : x ∈ goodSet ρ Bad k) : (x : W) ∉ Bad := by
  classical
  have h0 := goodSet_subset_zero ρ Bad k hx
  rw [goodSet] at h0
  exact (Finset.mem_filter.mp h0).2

theorem apply_mem_goodSet (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) {k : ℕ}
    {x : ↥K} (hx : x ∈ goodSet ρ Bad (k + 1)) (s : ↥S) : ρ s x ∈ goodSet ρ Bad k := by
  classical
  rw [goodSet] at hx
  exact (Finset.mem_filter.mp hx).2 s

/-- The complement of the good set grows by a factor of at most `1 + |S|` per step. -/
theorem card_compl_goodSet_succ_le (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) (k : ℕ) :
    (goodSet ρ Bad (k + 1))ᶜ.card ≤ (1 + S.card) * (goodSet ρ Bad k)ᶜ.card := by
  classical
  have hsub : (goodSet ρ Bad (k + 1))ᶜ ⊆
      (goodSet ρ Bad k)ᶜ ∪
        (Finset.univ : Finset ↥S).biUnion fun s ↦
          Finset.univ.filter fun x ↦ ρ s x ∈ (goodSet ρ Bad k)ᶜ := by
    intro x hx
    rw [Finset.mem_compl] at hx
    rw [Finset.mem_union, Finset.mem_compl]
    by_cases hk : x ∈ goodSet ρ Bad k
    · right
      have : ¬ ∀ s : ↥S, ρ s x ∈ goodSet ρ Bad k := by
        intro hall
        apply hx
        rw [goodSet]
        exact Finset.mem_filter.mpr ⟨hk, hall⟩
      push Not at this
      obtain ⟨s, hs⟩ := this
      rw [Finset.mem_biUnion]
      exact ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, Finset.mem_compl.mpr hs⟩⟩
    · exact Or.inl hk
  calc (goodSet ρ Bad (k + 1))ᶜ.card
      ≤ ((goodSet ρ Bad k)ᶜ ∪ (Finset.univ : Finset ↥S).biUnion fun s ↦
          Finset.univ.filter fun x ↦ ρ s x ∈ (goodSet ρ Bad k)ᶜ).card :=
        Finset.card_le_card hsub
    _ ≤ (goodSet ρ Bad k)ᶜ.card + ((Finset.univ : Finset ↥S).biUnion fun s ↦
          Finset.univ.filter fun x ↦ ρ s x ∈ (goodSet ρ Bad k)ᶜ).card :=
        Finset.card_union_le _ _
    _ ≤ (goodSet ρ Bad k)ᶜ.card +
          ∑ s : ↥S, (Finset.univ.filter fun x ↦ ρ s x ∈ (goodSet ρ Bad k)ᶜ).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ = (goodSet ρ Bad k)ᶜ.card + ∑ _s : ↥S, (goodSet ρ Bad k)ᶜ.card := by
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        exact card_filter_apply_mem (ρ s) _
    _ = (1 + S.card) * (goodSet ρ Bad k)ᶜ.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        ring

theorem card_compl_goodSet_zero (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) :
    (goodSet ρ Bad 0)ᶜ.card = (K ∩ Bad).card := by
  classical
  have h : (goodSet ρ Bad 0)ᶜ = Finset.univ.filter fun x : ↥K ↦ (x : W) ∈ Bad := by
    ext x
    rw [goodSet, Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro h
      by_contra hx
      exact h ⟨Finset.mem_univ x, fun hb ↦ hx ⟨Finset.mem_univ x, hb⟩⟩
    · rintro ⟨-, hb⟩ ⟨-, hnb⟩
      exact hnb hb
  rw [h]
  have himg : (Finset.univ.filter fun x : ↥K ↦ (x : W) ∈ Bad).map
      (Function.Embedding.subtype _) = K ∩ Bad := by
    ext y
    rw [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (Finset.mem_filter.mp hx).2⟩
    · rintro ⟨hK, hB⟩
      exact ⟨⟨y, hK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩
  rw [← himg, Finset.card_map]

theorem card_compl_goodSet_le (ρ : ↥S → Equiv.Perm ↥K) (Bad : Finset W) (k : ℕ) :
    (goodSet ρ Bad k)ᶜ.card ≤ (1 + S.card) ^ k * (K ∩ Bad).card := by
  induction k with
  | zero => rw [card_compl_goodSet_zero, pow_zero, one_mul]
  | succ k ih =>
      calc (goodSet ρ Bad (k + 1))ᶜ.card
          ≤ (1 + S.card) * (goodSet ρ Bad k)ᶜ.card := card_compl_goodSet_succ_le ρ Bad k
        _ ≤ (1 + S.card) * ((1 + S.card) ^ k * (K ∩ Bad).card) :=
            Nat.mul_le_mul_left _ ih
        _ = (1 + S.card) ^ (k + 1) * (K ∩ Bad).card := by ring

/-- On a good point, a short word acts as its value does in the ambient model. -/
theorem evalWord_eq_act (act : G → Equiv.Perm W) (hone : act 1 = 1)
    (ρ : ↥S → Equiv.Perm ↥K)
    (hρ : ∀ (s : ↥S) (x : ↥K), act s x ∈ K → (ρ s x : W) = act s x)
    (Bad : Finset W) (R : ℕ)
    (hleak : ∀ x ∈ K, x ∉ Bad → ∀ s : ↥S, act s x ∈ K)
    (hmul : ∀ x, x ∉ Bad → ∀ (s : ↥S) (u : List ↥S), u.length < R →
      act ((s : G) * wordValue u) x = act s (act (wordValue u) x))
    (u : List ↥S) :
    ∀ (k : ℕ), k ≤ R → u.length ≤ k → ∀ x : ↥K, x ∈ goodSet ρ Bad k →
      evalWord ρ u x ∈ goodSet ρ Bad (k - u.length) ∧
        ((evalWord ρ u x : ↥K) : W) = act (wordValue u) x := by
  induction u with
  | nil =>
      intro k _ _ x hx
      refine ⟨by simpa using hx, ?_⟩
      simp [hone]
  | cons s u ih =>
      intro k hkR hlen x hx
      rw [List.length_cons] at hlen
      obtain ⟨hy, hyval⟩ := ih k hkR (by omega) x hx
      have hk : k - u.length = (k - (u.length + 1)) + 1 := by omega
      rw [hk] at hy
      have hynb : ((evalWord ρ u x : ↥K) : W) ∉ Bad :=
        notMem_bad_of_mem_goodSet ρ Bad hy
      have hstay : act s ((evalWord ρ u x : ↥K) : W) ∈ K :=
        hleak _ (evalWord ρ u x).2 hynb s
      have hxnb : (x : W) ∉ Bad := notMem_bad_of_mem_goodSet ρ Bad hx
      refine ⟨?_, ?_⟩
      · rw [evalWord_cons, Equiv.Perm.mul_apply, List.length_cons]
        exact apply_mem_goodSet ρ Bad hy s
      · rw [evalWord_cons, Equiv.Perm.mul_apply, hρ s _ hstay, hyval, wordValue_cons,
          hmul x hxnb s u (by omega)]

/-- **Local relations on a core.**  Off a set of size at most
`(1 + |S|) ^ R · |K ∩ Bad|`, words of length at most `R` act on the core as
their values act in the ambient model. -/
theorem exists_localRel (act : G → Equiv.Perm W) (hone : act 1 = 1)
    (ρ : ↥S → Equiv.Perm ↥K)
    (hρ : ∀ (s : ↥S) (x : ↥K), act s x ∈ K → (ρ s x : W) = act s x)
    (Bad : Finset W) (R : ℕ)
    (hleak : ∀ x ∈ K, x ∉ Bad → ∀ s : ↥S, act s x ∈ K)
    (hmul : ∀ x, x ∉ Bad → ∀ (s : ↥S) (u : List ↥S), u.length < R →
      act ((s : G) * wordValue u) x = act s (act (wordValue u) x))
    (hfix : ∀ x, x ∉ Bad → ∀ u : List ↥S, u.length ≤ R → wordValue u ≠ 1 →
      act (wordValue u) x ≠ x) :
    ∃ B : Finset ↥K, B.card ≤ (1 + S.card) ^ R * (K ∩ Bad).card ∧
      (∀ x : ↥K, x ∉ B → ∀ u : List ↥S, u.length ≤ R →
        ((evalWord ρ u x : ↥K) : W) = act (wordValue u) x) ∧
      LocalRel ρ B R := by
  classical
  refine ⟨(goodSet ρ Bad R)ᶜ, card_compl_goodSet_le ρ Bad R, ?_, ?_, ?_⟩
  · intro x hx u hu
    rw [Finset.mem_compl, not_not] at hx
    exact (evalWord_eq_act act hone ρ hρ Bad R hleak hmul u R le_rfl hu x hx).2
  · intro u u' hu hu' hval x hx
    rw [Finset.mem_compl, not_not] at hx
    apply Subtype.ext
    rw [(evalWord_eq_act act hone ρ hρ Bad R hleak hmul u R le_rfl hu x hx).2,
      (evalWord_eq_act act hone ρ hρ Bad R hleak hmul u' R le_rfl hu' x hx).2, hval]
  · intro u hu hval x hx heq
    rw [Finset.mem_compl, not_not] at hx
    have h1 := (evalWord_eq_act act hone ρ hρ Bad R hleak hmul u R le_rfl hu x hx).2
    rw [heq] at h1
    exact hfix x (notMem_bad_of_mem_goodSet ρ Bad hx) u hu hval h1.symm

end Ambient

end HNS
