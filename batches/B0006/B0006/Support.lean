module

public import B0006.Xor

@[expose] public section

namespace B0006
open Finset Statements

variable {D : Family} {read : BlockFunction} {J P : Finset Nat} {C : Finset Literal}

open scoped Classical in
noncomputable def projection (D : Family) (read : BlockFunction) (J : Finset Nat) : BlockCNF :=
  (J ×ˢ (univ : Finset Bool)).powerset.filter fun C =>
    ProperClause C ∧ Precise D read {C}

theorem mem_projection :
    C ∈ projection D read J ↔
      (∀ l ∈ C, l.1 ∈ J) ∧ ProperClause C ∧ Precise D read {C} := by
  classical
  simp [projection, subset_iff]

theorem projected_blocks : blocks (projection D read J) ⊆ J := by
  intro b hb
  obtain ⟨C, hc, h⟩ := mem_biUnion.mp hb
  obtain ⟨l, hl, rfl⟩ := mem_image.mp h
  exact (mem_projection.mp hc).1 l hl

theorem projection_precise : Precise D read (projection D read J) :=
  precise_iff.mpr ⟨fun a ha C hc => (mem_projection.mp hc).2.2.1 a ha C (mem_singleton_self _),
    fun C hc => (precise_iff.mp (mem_projection.mp hc).2.2).2 C (mem_singleton_self _)⟩

theorem min_prime (X : Clause) (h : ∀ a, Models D a → Hit read a X) :
    ∃ U ⊆ X, Precise D read {U} := by
  classical
  let options := X.powerset.filter fun C => ∀ a, Models D a → Hit read a C
  obtain ⟨U, hu, minimal⟩ := options.exists_min_image card
    ⟨X, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩⟩
  obtain ⟨subset, implied⟩ := mem_filter.mp hu
  refine ⟨U, mem_powerset.mp subset, precise_iff_subclauses.mpr ⟨?_, ?_⟩⟩
  · intro a ha C hc
    obtain rfl := mem_singleton.mp hc
    exact implied a ha
  · intro C hc V strict hv
    obtain rfl := mem_singleton.mp hc
    exact (card_lt_card strict).not_ge (minimal V
      (mem_filter.mpr ⟨mem_powerset.mpr (strict.1.trans (mem_powerset.mp subset)), hv⟩))

def Realizable (D : Family) (read : BlockFunction) (J : Finset Nat) (y : Assignment) : Prop :=
  ∃ x, Models D x ∧ ∀ i ∈ J, read i x = y i

theorem projection_spec (y : Assignment) :
    Realizable D read J y ↔
      ∀ C ∈ projection D read J, ∃ l ∈ C, y l.1 = l.2 := by
  classical
  constructor
  · rintro ⟨x, hx, eq⟩ C hc
    obtain ⟨l, hl, on⟩ := projection_precise.1 x hx C hc
    exact ⟨l, hl, (eq _ ((mem_projection.mp hc).1 l hl)).symm.trans on⟩
  · intro hy
    by_contra absent
    let bad := J.image (fun i => (i, !y i))
    have cover : ∀ a, Models D a → Hit read a bad := by
      intro a ha
      by_contra miss
      apply absent
      refine ⟨a, ha, fun i hi => ?_⟩
      by_contra ne
      exact miss ⟨(i, !y i), mem_image_of_mem _ hi, Bool.eq_not_of_ne ne⟩
    obtain ⟨U, sub, prime⟩ := min_prime bad cover
    have inside (l : Literal) (hl : l ∈ U) : l.1 ∈ J ∧ y l.1 ≠ l.2 := by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (sub hl)
      exact ⟨hi, by simp⟩
    have hU : U ∈ projection D read J := mem_projection.mpr
      ⟨fun l hl => (inside l hl).1,
       (proper_iff U).mpr ⟨y, fun l hl => (inside l hl).2⟩, prime⟩
    obtain ⟨l, hl, on⟩ := hy U hU
    exact (inside l hl).2 on

def Determines (D : Family) (read : BlockFunction) (J P : Finset Nat) : Prop :=
  ∀ a, Models D a → ∀ y : Assignment, (∀ i ∈ P, y i = read i a) → Realizable D read J y

theorem determines_iff :
    Determines D read J P ↔ blocks (projection D read J) ⊆ P := by
  constructor
  · intro safe b hb
    by_contra miss
    apply projection_precise.essential (fun _ hc => (mem_projection.mp hc).2.1) b hb
    intro a ha
    obtain ⟨x, hx, eq⟩ := safe a ha (fun i => if i = b then !read i a else read i a)
      (fun i hi => ite_eq_right (show i ≠ b from fun e => miss (e ▸ hi)))
    exact ⟨x, hx, fun i hi => eq i (projected_blocks hi)⟩
  · intro sub a ha y same
    apply (projection_spec y).mpr
    intro C hc
    obtain ⟨l, hl, on⟩ := projection_precise.1 a ha C hc
    exact ⟨l, hl, (same _ (sub (mem_blocks hc hl))).trans on⟩

theorem projection_support {B : Blocks} {k r : Nat} (hk : 0 < k) (pos : 0 < r)
    (width : ∀ d ∈ D, ∀ t ∈ d, t.card ≤ k)
    (disj : (J : Set Nat).PairwiseDisjoint B) (size : ∀ i ∈ J, (B i).card ≤ r)
    (free : NonAuthoritarian k J B read) :
    (blocks (projection D read J)).card ≤ (fanout r k)^(k-1) * D.card^k := by
  obtain ⟨_, _, cap, project⟩ := exists_determining_set pos hk width disj size free
  exact ((card_le_card (determines_iff.mp project)).trans cap).trans (projectionBound_le _ _ _ hk)

theorem proper_iff_falsifiable {B : Blocks} {k r : Nat} (hk : 0 < k) (pos : 0 < r)
    (disj : (J : Set Nat).PairwiseDisjoint B) (size : ∀ i ∈ J, (B i).card ≤ r)
    (free : NonAuthoritarian k J B read) (inside : ∀ l ∈ C, l.1 ∈ J) :
    ProperClause C ↔ ∃ a : Assignment, ¬Hit read a C := by
  rw [proper_iff]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨P, _, cap, lift⟩ := exists_determining_set (D := ∅) pos hk (by simp) disj size free
    have e : P = ∅ := by simpa [projectionBound] using cap
    obtain ⟨a, _, ok⟩ := lift (fun _ => false) (by simp [Models]) v (by simp [e])
    exact ⟨a, fun ⟨l, hl, on⟩ => hv l hl ((ok _ (inside l hl)).symm.trans on)⟩
  · rintro ⟨a, h⟩
    exact ⟨fun i => read i a, fun l hl he => h ⟨l, hl, he⟩⟩

end B0006
