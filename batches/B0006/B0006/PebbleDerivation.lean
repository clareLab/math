module

public import B0006.Strategy
public import B0006.Derivable
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace B0006
open Finset Statements

def row (m i : Nat) : Finset Nat := (range m).image (Nat.pair i)
def bits (k : Nat) : Blocks := row (k+1)

theorem row_card (m i : Nat) : (row m i).card = m := by
  rw [row, card_image_of_injective, card_range]
  intro a b h
  exact (Nat.pair_eq_pair.mp h).2

theorem apart (k : Nat) (J : Finset Nat) : (J : Set Nat).PairwiseDisjoint (bits k) := by
  intro i _ j _ ne
  refine disjoint_left.mpr ?_
  intro b hi hj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hi
  obtain ⟨y, _, h⟩ := mem_image.mp hj
  exact ne (Nat.pair_eq_pair.mp h.symm).1

section

variable {B : Blocks} {A : Clause} {c r : Nat} {read : BlockFunction}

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

end

section

variable {g : Graph} {B : Blocks} {k s d l : Nat}

theorem xor_pebbling_of_refutes (hk : 0 < k)
    (disj : (blocks (formula g) : Set Nat).PairwiseDisjoint B)
    (size : ∀ i ∈ blocks (formula g), (B i).card = k+1)
    (h : Refutes (xorSubstitute (formula g) B) k s Semantic d l) :
    ∃ t, Complete g (2 * supportBound k (k+1) s + 1) t ∧ t+1 ≤ 4*d ∧ t+1 ≤ 4*l := by
  have free := xor_free (k := k) (J := blocks (formula g)) (B := B)
    (fun i hi => by rw [size _ hi]; omega)
  exact pebbling_of_refutes hk (Nat.succ_pos k) disj (fun i hi => (size i hi).le)
    free (expansion_spec free).origin h

end

def lineWidth (k : Nat) := 3*(k+1)

def unitSize (k : Nat) := 2^(k+1)
def axiomSize (k : Nat) := 2^(3*(k+1))
def stepLength (k : Nat) := axiomSize k + unitSize k
def spaceFor (k cap : Nat) := cap*unitSize k + stepLength k
abbrev space (k : Nat) := spaceFor k 2

noncomputable def substFormulas (k : Nat) (A : Clause) : Family :=
  (expansion (bits k) (xorRead (bits k)) A).image asDNF

noncomputable def pebbleFormulas (k : Nat) (V : Finset Nat) : Family :=
  V.biUnion fun v => substFormulas k {(v, true)}

noncomputable def problem (g : Graph) (k : Nat) := xorSubstitute (formula g) (bits k)

variable {k s l n : Nat} {g : Graph} {V U : Finset Nat} {A : Clause}

theorem xor_substitution (k : Nat) (F : BlockCNF) :
    Substitution F (xorRead (bits k)) (expansion (bits k) (xorRead (bits k))) := by
  apply expansion_spec (k := k)
  exact xor_free (fun _ _ => by simp [bits, row_card])

theorem card_substFormulas_le (k : Nat) (h : A.card ≤ n) : (substFormulas k A).card ≤ 2^(n*(k+1)) :=
  card_image_le.trans (expansion_size h (fun _ _ => (row_card ..).le)).1

theorem card_unit_substFormulas_le (k v : Nat) :
    (substFormulas k {(v, true)}).card ≤ unitSize k := by
  simpa only [one_mul, unitSize] using card_substFormulas_le k (card_singleton (v, true)).le

theorem models_substFormulas (k : Nat) (A : Clause) (a : Assignment) :
    Models (substFormulas k A) a ↔ Hit (xorRead (bits k)) a A := by
  rw [(xor_substitution k {A}) A (mem_singleton_self _) a]
  simp only [Models, substFormulas, forall_mem_image, clause_iff]

theorem models_pebbleFormulas (k : Nat) (V : Finset Nat) (a : Assignment) :
    Models (pebbleFormulas k V) a ↔ ∀ i ∈ V, xorRead (bits k) i a = true := by
  constructor
  · intro h i hi
    have := (models_substFormulas k {(i, true)} a).mp
      (fun C hc => h C (mem_biUnion.mpr ⟨i, hi, hc⟩))
    simpa [Hit] using this
  · intro h C hc
    obtain ⟨i, hi, hc⟩ := mem_biUnion.mp hc
    exact (models_substFormulas k _ a).mpr ⟨(i, true), mem_singleton_self _, h i hi⟩ C hc

abbrev PebblesDerived (g : Graph) (k s : Nat) (V : Finset Nat) (l : Nat) :=
  Derivable (problem g k) k s (pebbleFormulas k V) l (Clausal (lineWidth k))

theorem pebblesDerived_empty (g : Graph) (k s : Nat) : PebblesDerived g k s ∅ 0 := by
  simpa [PebblesDerived, pebbleFormulas] using
    (Derivable.empty (Q := problem g k) (s := s) (k := k) (rule := Clausal (lineWidth k)))

theorem derive_step {cap : Nat} {Y : Family} (hk : 0 < k) (hspace : spaceFor k cap ≤ s)
    (prior : PebblesDerived g k s V l) (fits : V.card ≤ cap)
    (ax : A ∈ formula g) (arity : A.card ≤ 3) (out : Narrow k Y)
    (limited : ∀ X ∈ Y, Short (lineWidth k) X)
    (small : Y.card ≤ unitSize k)
    (force : ∀ a, (∀ v ∈ V, xorRead (bits k) v a = true) →
      Hit (xorRead (bits k)) a A → Models Y a) :
    Derivable (problem g k) k s (pebbleFormulas k V ∪ substFormulas k A ∪ Y) (l + stepLength k)
      (Clausal (lineWidth k)) := by
  have inv : Narrow k (pebbleFormulas k V) := by
    intro X hx t ht
    obtain ⟨v, _, mem⟩ := mem_biUnion.mp hx
    exact narrow_axioms hk _ X mem t ht
  have sz : (pebbleFormulas k V).card ≤ cap*unitSize k :=
    (card_biUnion_le_card_mul V _ _ (fun v _ => card_unit_substFormulas_le k v)).trans
      (Nat.mul_le_mul_right _ fits)
  have read : (substFormulas k A).card ≤ axiomSize k := card_substFormulas_le k arity
  have enough : Within k s (pebbleFormulas k V ∪ substFormulas k A ∪ Y) := by
    refine ⟨?_, (inv.union (narrow_axioms hk _)).union out⟩
    have cap := (card_union_le (pebbleFormulas k V) (substFormulas k A)).trans
      (Nat.add_le_add sz read)
    exact (card_union_le ..).trans ((Nat.add_le_add cap small).trans
      (by unfold spaceFor stepLength at hspace; omega))
  have loaded := prior.add_clausal (enough.subset subset_union_left) (by
    intro X hx
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hx
    exact .inl (mem_image_of_mem _ (mem_biUnion.mpr ⟨A, ax, hc⟩)))
  have final := loaded.add_clausal enough (by
    intro X hx
    refine .inr ⟨fun a ha => force a ((models_pebbleFormulas ..).mp ?_)
      ((models_substFormulas ..).mp ?_) X hx, limited X hx⟩
    · exact fun C hc => ha C (mem_union_left _ hc)
    · exact fun C hc => ha C (mem_union_right _ hc))
  exact final.mono (by unfold stepLength; omega)

theorem derive_vertex {v cap : Nat} (hk : 0 < k) (hspace : spaceFor k cap ≤ s)
    (prior : PebblesDerived g k s V l) (fits : V.card ≤ cap)
    (hv : v ∈ g.vertices) (degree : (g.parents v).card ≤ 2)
    (ready : g.parents v ⊆ V) (keep : U ⊆ V) :
    PebblesDerived g k s (insert v U) (l + stepLength k) := by
  have ax : axiomAt g v ∈ formula g := mem_insert_of_mem (mem_image_of_mem _ hv)
  have arity : (axiomAt g v).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans degree))
  have limited : ∀ X ∈ substFormulas k {(v, true)}, Short (lineWidth k) X := by
    intro X hx
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hx
    have info := (expansion_size (B := bits k) (read := xorRead (bits k)) (r := k+1)
      (show ({(v, true)} : Clause).card ≤ 3 by simp) (fun _ _ => (row_card ..).le)).2 C hc
    exact ⟨C, info.1, info.2, rfl⟩
  have final := derive_step hk hspace prior fits ax arity (Y := substFormulas k {(v, true)})
    (narrow_axioms hk _) limited (card_unit_substFormulas_le ..) (by
      intro a yes hit
      apply (models_substFormulas ..).mpr
      obtain ⟨q, hq, on⟩ := hit
      rcases mem_insert.mp hq with rfl | pre
      · exact ⟨_, mem_singleton_self _, on⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp pre
        exact (Bool.false_ne_true (on.symm.trans (yes _ (ready hi)))).elim)
  apply final.erase
  intro X hx
  obtain ⟨u, hu, mem⟩ := mem_biUnion.mp hx
  rcases mem_insert.mp hu with rfl | old
  · exact mem_union_right _ mem
  · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨u, keep old, mem⟩))

theorem finish_clausal (hk : 0 < k) (hspace : space k ≤ s)
    (prior : PebblesDerived g k s {g.target} l) :
    ∃ d t, Refutes (problem g k) k s (Clausal (lineWidth k)) d t ∧ t ≤ l + stepLength k := by
  have final := derive_step (cap := 2) hk hspace prior (by simp) (mem_insert_self ..) (by simp)
    narrow_false (by
      intro X hx
      obtain rfl := mem_singleton.mp hx
      exact ⟨∅, by simp [ProperClause], by simp, by simp [asDNF]⟩)
    (by rw [card_singleton]; exact Nat.one_le_pow _ _ (by decide)) (by
      intro a yes hit
      obtain ⟨q, hq, on⟩ := hit
      obtain rfl := mem_singleton.mp hq
      exact (Bool.false_ne_true (on.symm.trans (yes _ (mem_singleton_self _)))).elim)
  exact final.refute (by simp)

end B0006
