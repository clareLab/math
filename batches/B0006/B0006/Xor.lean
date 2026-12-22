module

public import B0006.LocalFunctions
public import B0006.Statements.Resolution
import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace B0006
open Finset Statements

def toggle (a : Assignment) (x : Nat) : Assignment :=
  fun i => if i = x then !a i else a i

theorem parity_local {S : Finset Nat} {a b : Assignment}
    (h : ∀ i ∈ S, a i = b i) : parity S a = parity S b := by
  rw [parity, parity, filter_congr fun i hi => by rw [h i hi]]

theorem parity_toggle (S : Finset Nat) (a : Assignment) {x : Nat} (hx : x ∈ S) :
    parity S (toggle a x) = !parity S a := by
  have same : ((S.erase x).filter fun i => toggle a x i) = (S.erase x).filter fun i => a i :=
    filter_congr fun i hi => by simp [toggle, (mem_erase.mp hi).1]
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

theorem xor_free {J : Finset Nat} {B : Blocks} {k : Nat}
    (size : ∀ i ∈ J, k < (B i).card) : NonAuthoritarian k J B (xorRead B) where
  locality _ _ _ _ h := parity_local h
  free i hi b V _ le a := parity_extend (V := V) (le.trans_lt (size i hi)) a b

namespace XorBlocks

variable {J : Finset Nat} {B : Blocks} {k : Nat}

abbrev Index (J : Finset Nat) := (↥J ⊕ Nat)

def Value : Index J → Type
  | .inl _ => Bool
  | .inr _ => Unit

def inBlocks (J : Finset Nat) (B : Blocks) (x : Nat) := ∃ i : J, x ∈ B i

open scoped Classical in
noncomputable def partition (disj : (J : Set Nat).PairwiseDisjoint B) : Partition (Index J) where
  blockOf x := if h : inBlocks J B x then .inl h.choose else .inr x
  block
    | .inl i => B i
    | .inr x => if inBlocks J B x then ∅ else {x}
  mem := by
    intro x b
    cases b with
    | inl i =>
      by_cases h : inBlocks J B x
      · rw [dite_eq_left h, Sum.inl.injEq]
        refine ⟨fun hi => ?_, fun he => he ▸ h.choose_spec⟩
        apply Subtype.ext
        by_contra ne
        exact disjoint_left.mp (disj h.choose.property i.property ne) h.choose_spec hi
      · simp [h, show x ∉ B i from fun hx => h ⟨i, hx⟩]
    | inr j =>
      by_cases e : x = j
      · subst j
        by_cases h : inBlocks J B x <;> simp [h]
      · by_cases h : inBlocks J B x <;> by_cases u : inBlocks J B j <;> simp [e, h, u]

noncomputable def localFunctions {read : BlockFunction} (disj : (J : Set Nat).PairwiseDisjoint B)
    (h : NonAuthoritarian k J B read) : LocalFunctions (partition disj) k Value where
  read
    | .inl i => read i
    | .inr _ => fun _ => ()
  locality
    | .inl i, a, c, eq => h.locality i i.property a c eq
    | .inr _, _, _, _ => rfl
  extend
    | .inl i, y, V, sub, le, a => h.free i i.property y V sub le a
    | .inr _, _, _, _, _, a => ⟨a, rfl, fun _ _ => rfl⟩

theorem card_block_le {r : Nat} (disj : (J : Set Nat).PairwiseDisjoint B) (pos : 0 < r)
    (size : ∀ i ∈ J, (B i).card ≤ r) (b : Index J) :
    ((partition disj).block b).card ≤ r := by
  cases b with
  | inl i => exact size _ i.property
  | inr i =>
    simp only [partition]
    split <;> simp; omega

def extendValues (J : Finset Nat) (y : Assignment) : ∀ b : Index J, Value b
  | .inl i => y i
  | .inr _ => ()

end XorBlocks

variable {D : Family} {G : BlockCNF} {B : Blocks} {J : Finset Nat} {k : Nat}

theorem exists_determining_set {read : BlockFunction} {r : Nat} (pos : 0 < r) (hk : 0 < k)
    (width : ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k)
    (disj : (J : Set Nat).PairwiseDisjoint B) (size : ∀ i ∈ J, (B i).card ≤ r)
    (free : NonAuthoritarian k J B read) :
    ∃ P : Finset Nat, P ⊆ J ∧ P.card ≤ projectionBound k r D.card ∧
      ∀ a, Models D a → ∀ y : Assignment, (∀ i ∈ P, y i = read i a) →
        ∃ x, Models D x ∧ ∀ i ∈ J, read i x = y i := by
  let lab := XorBlocks.localFunctions disj free
  obtain ⟨Q, cap, extend⟩ := projection_arity (D := fun i : D => i.val) hk
    (XorBlocks.card_block_le disj pos size) (fun i => width i i.property) lab
  rw [Fintype.card_coe] at cap
  let name : XorBlocks.Index J → Nat := Sum.elim Subtype.val id
  let P := Q.image name ∩ J
  refine ⟨P, inter_subset_right, (card_le_card inter_subset_left).trans
    (card_image_le.trans cap), ?_⟩
  intro a ha y same
  have fixed (b : XorBlocks.Index J) (hb : b ∈ Q) :
      XorBlocks.extendValues J y b = lab.read b a := by
    cases b with
    | inl i => exact same i (mem_inter.mpr ⟨mem_image_of_mem name hb, i.property⟩)
    | inr => rfl
  obtain ⟨x, hx, eq⟩ := extend a (fun i => ha i i.property) (XorBlocks.extendValues J y) fixed
  exact ⟨x, fun d hd => hx ⟨d, hd⟩, fun i hi => eq (.inl ⟨i, hi⟩)⟩

theorem xor_projection (hk : 0 < k) (width : ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k)
    (disj : (J : Set Nat).PairwiseDisjoint B) (size : ∀ i ∈ J, (B i).card = k+1) :
    ∃ P : Finset Nat, P ⊆ J ∧ P.card ≤ blockBound k D.card ∧
      ∀ a, Models D a → ∀ y : Assignment, (∀ i ∈ P, y i = xorRead B i a) →
        ∃ x, Models D x ∧ ∀ i ∈ J, xorRead B i x = y i :=
  exists_determining_set (Nat.succ_pos k) hk width disj (fun i hi => (size i hi).le)
    (xor_free (fun i hi => by rw [size i hi]; exact Nat.lt_succ_self _))

theorem precise_block_bound (hk : 0 < k) (width : ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k)
    (disj : (blocks G : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks G, (B i).card = k+1)
    (clean : ∀ C ∈ G, ProperClause C) (precise : Precise D (xorRead B) G) :
    (blocks G).card ≤ blockBound k D.card := by
  obtain ⟨P, _, cap, project⟩ := xor_projection hk width disj size
  apply le_trans _ cap
  apply card_le_card
  intro b hb
  by_contra outside
  apply precise.essential clean b hb
  intro a ha
  exact project a ha (fun i => if i = b then !xorRead B i a else xorRead B i a)
    (fun i hi => ite_eq_right (show i ≠ b from fun e => outside (e ▸ hi)))

theorem xor_bound : XorBound := by
  intro k D G B hk width disj size clean precise
  show (xorVars B G).card ≤ (k + 1) * branches k k ^ (k - 1) * D.card ^ k
  have cap := (precise_block_bound hk width disj size clean precise).trans
    (blockBound_le _ _ hk)
  rw [xorVars, card_biUnion disj, sum_congr rfl size, sum_const]
  simpa only [smul_eq_mul, Nat.mul_assoc, Nat.mul_comm (blocks G).card] using
    Nat.mul_le_mul_left (k+1) cap

end B0006
