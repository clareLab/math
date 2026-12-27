module

public import B0009.Projection
public import B0009.Precise

@[expose] public section

open B0009.Statements

namespace B0009
open Finset

def parity (S : Finset Nat) (a : Assignment) : Bool :=
  decide ((S.filter fun i => a i).card % 2 = 1)

def toggle (a : Assignment) (x : Nat) : Assignment :=
  fun i => if i = x then !a i else a i

theorem parity_local {S : Finset Nat} {a b : Assignment}
    (h : ∀ i ∈ S, a i = b i) : parity S a = parity S b := by
  have eq : (S.filter fun i => a i) = S.filter fun i => b i := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun hi => by rw [h i hi])
  rw [parity, parity, eq]

theorem parity_toggle (S : Finset Nat) (a : Assignment) {x : Nat} (hx : x ∈ S) :
    parity S (toggle a x) = !parity S a := by
  have same : ((S.erase x).filter fun i => toggle a x i) = (S.erase x).filter fun i => a i := by
    ext i
    simp only [mem_filter]
    exact and_congr_right (fun hi => by simp [toggle, (mem_erase.mp hi).1])
  have fresh : x ∉ (S.erase x).filter fun i => a i :=
    fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
  rw [← insert_erase hx, parity, parity, filter_insert, filter_insert, same]
  have atX : toggle a x x = !a x := by simp [toggle]
  rw [atX]
  apply Bool.eq_iff_iff.mpr
  cases h : a x <;> simp [card_insert_of_notMem fresh] <;> omega

theorem parity_extend {S V : Finset Nat} (h : V.card < S.card) (a : Assignment) (b : Bool) :
    ∃ c : Assignment, parity S c = b ∧ ∀ i ∈ V, c i = a i := by
  by_cases e : parity S a = b
  · exact ⟨a, e, fun _ _ => rfl⟩
  obtain ⟨x, hx, fresh⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨toggle a x, ?_, fun i hi => ?_⟩
  · rw [parity_toggle S a hx, Bool.eq_not_of_ne e, Bool.not_not]
  · simp [toggle, show i ≠ x from fun he => fresh (he ▸ hi)]

abbrev Blocks := Nat → Finset Nat

def xorSubst (B : Blocks) : SubstFn := fun i => parity (B i)

structure NonAuthoritarian (k : Nat) (J : Finset Nat) (B : Blocks) (read : SubstFn) : Prop where
  locality : ∀ i ∈ J, ∀ a c, (∀ v ∈ B i, a v = c v) → read i a = read i c
  free : ∀ i ∈ J, ∀ (y : Bool) (V : Finset Nat), V ⊆ B i → V.card ≤ k →
    ∀ a : Assignment, ∃ c : Assignment, read i c = y ∧ ∀ v ∈ V, c v = a v

theorem xor_free {J : Finset Nat} {B : Blocks} {k : Nat}
    (size : ∀ i ∈ J, k < (B i).card) : NonAuthoritarian k J B (xorSubst B) where
  locality _ _ _ _ h := parity_local h
  free i hi b V _ le a := parity_extend (V := V) (le.trans_lt (size i hi)) a b

namespace XOR

variable {J : Finset Nat} {B : Blocks} {k : Nat}

abbrev Index (J : Finset Nat) := (↥J ⊕ Nat)

def Value : Index J → Type
  | .inl _ => Bool
  | .inr _ => Unit

def belongs (J : Finset Nat) (B : Blocks) (x : Nat) := ∃ i : J, x ∈ B i

open scoped Classical in
noncomputable def partition (disj : (J : Set Nat).PairwiseDisjoint B) : Partition (Index J) where
  owner x := if h : belongs J B x then .inl h.choose else .inr x
  cells
    | .inl i => B i
    | .inr x => if belongs J B x then ∅ else {x}
  mem := by
    intro x b
    cases b with
    | inl i =>
      by_cases h : belongs J B x
      · rw [dite_eq_left h, Sum.inl.injEq]
        refine ⟨fun hi => ?_, fun he => he ▸ h.choose_spec⟩
        apply Subtype.ext
        by_contra ne
        exact disjoint_left.mp (disj h.choose.property i.property ne) h.choose_spec hi
      · simp [h, show x ∉ B i from fun hx => h ⟨i, hx⟩]
    | inr j =>
      by_cases e : x = j
      · subst j
        by_cases h : belongs J B x <;> simp [h]
      · by_cases h : belongs J B x <;> by_cases u : belongs J B j <;> simp [e, h, u]

noncomputable def liftLabels {read : SubstFn} (disj : (J : Set Nat).PairwiseDisjoint B)
    (h : NonAuthoritarian k J B read) : Labels (partition disj) k Value where
  read
    | .inl i => read i
    | .inr _ => fun _ => ()
  locality := by
    intro b a c eq
    cases b with
    | inl i => exact h.locality i i.property a c eq
    | inr => rfl
  extend := by
    intro b y V sub le a
    cases b with
    | inl i => exact h.free i i.property y V sub le a
    | inr => exact ⟨a, Subsingleton.elim (α := Unit) _ _, fun _ _ => rfl⟩

theorem lift_small {r : Nat} (disj : (J : Set Nat).PairwiseDisjoint B) (pos : 0 < r)
    (size : ∀ i ∈ J, (B i).card ≤ r) (b : Index J) :
    ((partition disj).cells b).card ≤ r := by
  cases b with
  | inl i => exact size _ i.property
  | inr i =>
    simp only [partition]
    split <;> simp; omega

def liftTarget (J : Finset Nat) (y : Assignment) : ∀ b : Index J, Value b
  | .inl i => y i
  | .inr _ => ()

end XOR

variable {D : Family} {B : Blocks} {J : Finset Nat} {k : Nat}

theorem label_projection {read : SubstFn} {r : Nat} (pos : 0 < r) (hk : 0 < k)
    (width : ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k)
    (disj : (J : Set Nat).PairwiseDisjoint B) (size : ∀ i ∈ J, (B i).card ≤ r)
    (free : NonAuthoritarian k J B read) :
    ∃ P : Finset Nat, P ⊆ J ∧ P.card ≤ projectionBound k r D.card ∧
      ∀ a, Models D a → ∀ y : Assignment, (∀ i ∈ P, y i = read i a) →
        ∃ x, Models D x ∧ ∀ i ∈ J, read i x = y i := by
  let lab := XOR.liftLabels disj free
  obtain ⟨Q, cap, extend⟩ := projection_arity (D := fun i : D => i.val) hk
    (XOR.lift_small disj pos size) (fun i => width i i.property) lab
  rw [Fintype.card_coe] at cap
  let name : XOR.Index J → Nat := Sum.elim Subtype.val id
  let P := Q.image name ∩ J
  refine ⟨P, inter_subset_right, (card_le_card inter_subset_left).trans
    (card_image_le.trans cap), ?_⟩
  intro a ha y same
  have fixed (b : XOR.Index J) (hb : b ∈ Q) : XOR.liftTarget J y b = lab.read b a := by
    cases b with
    | inl i => exact same i (mem_inter.mpr ⟨mem_image_of_mem name hb, i.property⟩)
    | inr => rfl
  obtain ⟨x, hx, eq⟩ := extend a (fun i => ha i i.property) (XOR.liftTarget J y) fixed
  exact ⟨x, fun d hd => hx ⟨d, hd⟩, fun i hi => eq (.inl ⟨i, hi⟩)⟩

end B0009
