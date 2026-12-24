module

public import B0009.LocalResolution
public import B0009.QuadraticTradeoff

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution XorPebbling

namespace Batch

noncomputable def encode (k : Nat) (D : BlockCNF) : Family :=
  D.biUnion (bundle k)

def stepVars (k : Nat) := 3 * lineWidth k
def stepLength (k : Nat) := 3 * expansionSize k + expansionSize k * nodes (stepVars k)
def capacity (k m : Nat) := (m+4) * expansionSize k + 2 * stepVars k + 1

variable {k m l n : Nat} {D E P : BlockCNF} {p : Shape} {X : Clause}

theorem encode_mono (k : Nat) (sub : D ⊆ E) : encode k D ⊆ encode k E := by
  intro x hx
  obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨A, sub ha, mem⟩

theorem encode_count (k : Nat) (small : ∀ A ∈ D, A.card ≤ 3) :
    (encode k D).card ≤ D.card * expansionSize k :=
  card_biUnion_le_card_mul D _ _ (fun A ha => count k (small A ha))

theorem encode_scope (k : Nat) (small : ∀ A ∈ P, A.card ≤ 3) (few : P.card ≤ 3) :
    ∃ V, V.card ≤ stepVars k ∧ Scoped (encode k P) V := by
  refine ⟨P.biUnion (bitSet (bits k)), ?_, ?_⟩
  · have size (A : Clause) (ha : A ∈ P) : (bitSet (bits k) A).card ≤ lineWidth k :=
      (card_biUnion_le_card_mul A (fun x => bits k x.1) (k+1)
        (fun _ _ => (XorBlocks.row_card ..).le)).trans (Nat.mul_le_mul_right _ (small A ha))
    exact (card_biUnion_le_card_mul P _ _ size).trans (Nat.mul_le_mul_right _ few)
  · intro Y hy
    obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hy
    obtain ⟨C, hc, rfl⟩ := mem_image.mp mem
    obtain ⟨T, _, rfl⟩ := mem_image.mp hc
    refine ⟨_, rfl, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨A, ha, hi⟩

theorem encode_models (k : Nat) (D : BlockCNF) (a : Assignment) :
    Models (encode k D) a ↔ ∀ A ∈ D, Sat idSubst (fun v => xorSubst (bits k) v a) A := by
  constructor
  · intro h A ha
    exact (bundle_models k A a).mp (fun _ hx => h _ (mem_biUnion.mpr ⟨A, ha, hx⟩))
  · intro h X hx
    obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hx
    exact (bundle_models k A a).mpr (h A ha) X mem

theorem compile_bundle {Q : BlockCNF} {H F Y : Family} {s : Nat}
    (path : Built Q 1 s H l Syntax) (sub : F ⊆ H)
    (scope : ∃ V, V.card ≤ n ∧ Scoped F V)
    (short : ∀ Z ∈ Y, ∃ C, ProperClause C ∧ Z = asDNF C)
    (ent : ∀ a, Models F a → Models Y a)
    (hspace : (H ∪ Y).card + 2*n + 1 ≤ s) :
    Built Q 1 s (H ∪ Y) (l + Y.card * nodes n) Syntax := by
  induction Y using Finset.induction_on with
  | empty => simpa
  | @insert Z Y fresh ih =>
    rw [union_insert] at hspace ⊢
    have cap := card_le_card (subset_insert Z (H ∪ Y))
    have prev := ih (fun U hu => short _ (mem_insert_of_mem hu))
      (fun a ha U hu => ent a ha U (mem_insert_of_mem hu)) (by omega)
    obtain ⟨C, clean, rfl⟩ := short Z (mem_insert_self ..)
    obtain ⟨V, bound, fields⟩ := scope
    rw [card_insert_of_notMem fresh, Nat.succ_mul, ← Nat.add_assoc]
    exact resolve_local n V bound (fun a ha => ent a ha _ (mem_insert_self ..))
      clean (fields.mono subset_union_left) (sub.trans subset_union_left) prev (by omega)

structure Run (p : Shape) (k m : Nat) (D : BlockCNF) (l : Nat) : Prop where
  short : ∀ A ∈ D, A.card ≤ 3
  proof : Built (problem p.graph k) 1 (capacity k m) (encode k D) (l * stepLength k) Syntax

theorem Run.empty : Run p k m ∅ 0 :=
  ⟨by simp, by simp [encode]; exact Built.empty⟩

theorem Run.erase (h : Run p k m D l) (sub : E ⊆ D) : Run p k m E l :=
  ⟨fun _ ha => h.short _ (sub ha), h.proof.erase (encode_mono _ sub)⟩

theorem Run.mono (h : Run p k m D l) (le : l ≤ n) : Run p k m D n :=
  ⟨h.short, h.proof.mono (Nat.mul_le_mul_right _ le)⟩

theorem Run.step (h : Run p k m D l) (fits : D.card ≤ m)
    (few : P.card ≤ 3) (sub : P ⊆ D ∪ formula p.graph) (small : X.card ≤ 3)
    (ent : ∀ a, (∀ A ∈ P, Sat idSubst a A) → Sat idSubst a X) :
    Run p k m (insert X D) (l+1) := by
  have narrow (A : Clause) (ha : A ∈ P) : A.card ≤ 3 :=
    (mem_union.mp (sub ha)).elim (h.short A) (p.parent_width A)
  have old := (encode_count k h.short).trans (Nat.mul_le_mul_right _ fits)
  have need := (encode_count k narrow).trans (Nat.mul_le_mul_right _ few)
  have out : (bundle k X).card ≤ expansionSize k := count k small
  have cap : (encode k D ∪ encode k P ∪ bundle k X).card + 2*stepVars k + 1 ≤ capacity k m := by
    have a := (card_union_le ..).trans (Nat.add_le_add old need)
    have b := (card_union_le ..).trans (Nat.add_le_add a out)
    rw [capacity, Nat.add_mul]
    omega
  have read : Built (problem p.graph k) 1 (capacity k m) (encode k D ∪ encode k P)
      (l * stepLength k + (encode k P).card) Syntax := by
    have sz := card_le_card (subset_union_left (s₁ := encode k D ∪ encode k P)
      (s₂ := bundle k X))
    refine h.proof.add_with ⟨by omega, ?_⟩ ?_ ?_
    · intro Z hz
      have inc : encode k D ∪ encode k P ⊆ encode k (D ∪ P) :=
        union_subset (encode_mono _ subset_union_left) (encode_mono _ subset_union_right)
      obtain ⟨A, _, mem⟩ := mem_biUnion.mp (inc hz)
      exact narrow_axioms (by decide : 0 < 1) _ Z mem
    · intro B C Z inc rule
      cases rule with
      | cut a b => exact .cut (inc a) (inc b)
      | introAnd a b => exact .introAnd (inc a) (inc b)
      | elimAnd a b => exact .elimAnd (inc a) b
      | weaken a b => exact .weaken (inc a) b
    · intro Z hz
      obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hz
      rcases mem_union.mp (sub ha) with keep | ax
      · exact .inr (.weaken (mem_biUnion.mpr ⟨A, keep, mem⟩) (Subset.refl _))
      · obtain ⟨C, hc, rfl⟩ := mem_image.mp mem
        exact .inl (mem_image_of_mem _ (mem_biUnion.mpr ⟨A, ax, hc⟩))
  have final := compile_bundle read subset_union_right (encode_scope k narrow few)
    (Y := bundle k X) (by
      intro Z hz
      obtain ⟨C, hc, rfl⟩ := mem_image.mp hz
      exact ⟨C, ((expansion_size (B := bits k) (read := xorSubst (bits k)) small
        (fun _ _ => (XorBlocks.row_card ..).le)).2 C hc).1, rfl⟩)
    (fun a ha => (bundle_models ..).mpr (ent _ ((encode_models ..).mp ha))) cap
  constructor
  · intro A ha
    rcases mem_insert.mp ha with rfl | old
    · exact small
    · exact h.short A old
  · have keep : encode k (insert X D) ⊆ encode k D ∪ encode k P ∪ bundle k X := by
      intro Z hz
      obtain ⟨A, ha, mem⟩ := mem_biUnion.mp hz
      rcases mem_insert.mp ha with rfl | old
      · exact mem_union_right _ mem
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨A, old, mem⟩))
    apply (final.erase keep).mono
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right (nodes (stepVars k)) out
    unfold stepLength
    omega

theorem Run.close (h : Run p k m D l) (done : (∅ : Clause) ∈ D) :
    ∃ d t, Refutes (problem p.graph k) 1 (capacity k m) Syntax d t ∧ t ≤ l * stepLength k := by
  apply h.proof.refute
  refine mem_biUnion.mpr ⟨∅, done, mem_image.mpr ⟨∅, ?_, by simp [asDNF]⟩⟩
  classical
  refine mem_image.mpr ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩, ?_⟩
  · simp [Sat]
  · simp [exclude, bitSet]

end Batch
end B0009.Pebbling.Repeated
