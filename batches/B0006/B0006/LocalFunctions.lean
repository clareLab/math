module

public import B0006.Partition

@[expose] public section

namespace B0006
open Finset Statements

def projectionBound (k r m : Nat) := m * (fanout r (m*k)) ^ (k-1)

theorem projectionBound_le (k r m : Nat) (pos : 0 < k) :
    projectionBound k r m ≤ (fanout r k)^(k-1) * m^k := by
  cases m with
  | zero => simp [projectionBound]
  | succ m =>
    have step : fanout r ((m+1)*k) ≤ fanout r k * (m+1) := by
      unfold fanout
      rw [Nat.mul_comm (m+1) k, Nat.mul_right_comm k (m+1), Nat.add_mul, Nat.add_mul,
        Nat.one_mul]
      omega
    unfold projectionBound
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left step (k-1))).trans ?_
    rw [mul_pow, Nat.mul_left_comm, ← pow_succ', show k-1+1 = k by omega]

abbrev blockBound (k m : Nat) := projectionBound k (k+1) m

theorem blockBound_le (k m : Nat) (pos : 0 < k) :
    blockBound k m ≤ (branches k k)^(k-1) * m^k :=
  projectionBound_le k (k+1) m pos

variable {β ι : Type} [DecidableEq β] [Fintype ι] {k : Nat}

structure LocalFunctions (d : Partition β) (k : Nat) (L : β → Type) where
  read : ∀ b, Assignment → L b
  locality : ∀ b a c, (∀ v ∈ d.block b, a v = c v) → read b a = read b c
  extend : ∀ b (y : L b) (V : Finset Nat), V ⊆ d.block b → V.card ≤ k →
    ∀ a : Assignment, ∃ c : Assignment, read b c = y ∧ ∀ v ∈ V, c v = a v

def ValuesExtend {L : β → Type} (read : ∀ b, Assignment → L b) (D : ι → Finset Term)
    (P : Finset β) : Prop :=
  ∀ a, (∀ i, Holds a (D i)) → ∀ target : ∀ b, L b, (∀ b ∈ P, target b = read b a) →
    ∃ c, (∀ i, Holds c (D i)) ∧ ∀ b, read b c = target b

namespace Partition

variable (d : Partition β) {D : ι → Finset Term}

theorem exists_witnesses {r : Nat} (hk : 0 < k) (small : ∀ b, (d.block b).card ≤ r)
    (width : ∀ i, ∀ t ∈ D i, t.card ≤ k) :
    ∃ (P : Finset β) (R : ι → Finset β), P.card ≤ projectionBound k r (Fintype.card ι) ∧
      (∀ i j, i ≠ j → Disjoint (R i) (R j)) ∧
      ∀ a, (∀ i, Holds a (D i)) → ∀ i, d.Witness k (Fintype.card ι*k) (D i) a P (R i) := by
  classical
  let m := Fintype.card ι
  let bound := (fanout r (m*k))^(k-1)
  let E (i : ι) := (D i).filter Consistent
  have roots (i : ι) : ∃ G H, G.card + H.card ≤ bound ∧ d.Covers k (m*k) (E i) ∅ G H := by
    apply d.exists_covers small
    · exact fun t ht => width i t (mem_filter.mp ht).1
    · exact fun t ht => (mem_filter.mp ht).2
    · simp
    · intro t ht
      rw [sdiff_empty, show k-1+1 = k by omega]
      exact (d.support_le _).trans (width i t (mem_filter.mp ht).1)
  choose G H ok using roots
  let J := Σ i : ι, ↥(H i)
  let U (j : J) := j.2.val
  obtain ⟨P, S, sub, cap, hU, sep⟩ := exists_distinct_representatives U (univ.biUnion G)
  let R (i : ι) := univ.biUnion (fun u : ↥(H i) => S ⟨i, u⟩)
  refine ⟨P, R, ?_, ?_, ?_⟩
  · have size : Fintype.card J = ∑ i, (H i).card := by simp [J]
    rw [size] at cap
    refine cap.trans ((Nat.add_le_add_right card_biUnion_le _).trans ?_)
    rw [← sum_add_distrib]
    simpa [projectionBound, bound, m] using sum_le_card_nsmul univ
      (fun i => (G i).card + (H i).card) bound (fun i _ => (ok i).1)
  · intro i j ne
    refine disjoint_left.mpr ?_
    intro b hi hj
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp hi
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (sep ⟨i, u⟩ ⟨j, v⟩ (fun e => ne (congrArg Sigma.fst e))) hu hv
  · intro a sat i
    obtain ⟨t, ht, yes⟩ := sat i
    refine Witness.mono ((ok i).2 a P (R i) (empty_subset _) ?_ ?_ (by simp [Agrees])
      ⟨t, mem_filter.mpr ⟨ht, a, yes⟩, yes⟩) (filter_subset _ _)
    · exact fun b h => sub (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
    · intro u hu
      rcases hU ⟨i, ⟨u, hu⟩⟩ with all | ⟨b, hb, hs, hp⟩
      · exact .inl all
      · exact .inr ⟨b, hb, mem_biUnion.mpr ⟨⟨u, hu⟩, mem_univ _, hs⟩, hp⟩

theorem exists_terms {P : Finset β} {R : ι → Finset β} {a : Assignment}
    (width : ∀ i, ∀ t ∈ D i, t.card ≤ k)
    (sep : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (witnesses : ∀ i, d.Witness k (Fintype.card ι*k) (D i) a P (R i)) :
    ∃ t : ι → Term, (∀ i, t i ∈ D i ∧ Consistent (t i)) ∧
      ∀ i j, i ≠ j → ∀ l ∈ t i, d.blockOf l.1 ∈ d.support (t j) →
        d.blockOf l.1 ∈ P ∧ a l.1 = l.2 := by
  classical
  choose base info using witnesses
  let good (i : ι) (s : Finset β) := ∃ t ∈ D i, Consistent t ∧
    d.Agrees a (base i ∩ P) t ∧ d.support t = s
  have pick (i : ι) (used : Finset β) (le : used.card ≤ Fintype.card ι*k) :
      ∃ s, good i s ∧ s.card ≤ k ∧ ∀ b ∈ s, b ∈ used → b ∈ base i := by
    obtain ⟨t, ht, ok, agree, fresh⟩ := (info i).2.2 used le
    exact ⟨_, ⟨t, ht, ok, agree, rfl⟩, (d.support_le _).trans (width i t ht), fresh⟩
  obtain ⟨X, hX, overlap⟩ := exists_compatible_choice k base (fun i => (info i).1) good pick
  choose t sel using hX
  refine ⟨t, fun i => ⟨(sel i).1, (sel i).2.1⟩, ?_⟩
  intro i j ne l hl hj
  rw [(sel j).2.2.2] at hj
  have hi : d.blockOf l.1 ∈ X i := by
    rw [← (sel i).2.2.2]
    exact mem_image_of_mem _ hl
  obtain ⟨bi, bj⟩ := overlap i j ne _ hi hj
  have hp : d.blockOf l.1 ∈ P := by
    by_contra miss
    exact disjoint_left.mp (sep i j ne)
      ((mem_union.mp ((info i).2.1 bi)).resolve_left miss)
      ((mem_union.mp ((info j).2.1 bj)).resolve_left miss)
  exact ⟨hp, (sel i).2.2.1 l hl (mem_inter.mpr ⟨bi, hp⟩)⟩

end Partition

variable {d : Partition β} {L : β → Type} (lab : LocalFunctions d k L)

theorem LocalFunctions.exists_assignment {a : Assignment} {P : Finset β} {t : ι → Term}
    (clean : ∀ i, Consistent (t i)) (width : ∀ i, (t i).card ≤ k)
    (shared : ∀ i j, i ≠ j → ∀ l ∈ t i, d.blockOf l.1 ∈ d.support (t j) →
      d.blockOf l.1 ∈ P ∧ a l.1 = l.2)
    (target : ∀ b, L b) (keep : ∀ b ∈ P, target b = lab.read b a) :
    ∃ c, (∀ i, Fits c (t i)) ∧ ∀ b, lab.read b c = target b := by
  classical
  have localChoice (b : β) : ∃ x, lab.read b x = target b ∧
      ∀ i, ∀ l ∈ t i, d.blockOf l.1 = b → x l.1 = l.2 := by
    by_cases multi : ∃ i j, i ≠ j ∧ b ∈ d.support (t i) ∧ b ∈ d.support (t j)
    · obtain ⟨i, j, ne, hi, hj⟩ := multi
      obtain ⟨l, hl, e⟩ := mem_image.mp hi
      have hp := (shared i j ne l hl (e.symm ▸ hj)).1
      refine ⟨a, (keep b (e ▸ hp)).symm, ?_⟩
      intro q z hz eq
      by_cases h : q = i
      · subst q
        exact (shared i j ne z hz (eq.symm ▸ hj)).2
      · exact (shared q i h z hz (eq.symm ▸ hi)).2
    by_cases used : ∃ i, b ∈ d.support (t i)
    · obtain ⟨i, hi⟩ := used
      obtain ⟨v, hv⟩ := clean i
      let S := (t i).image Prod.fst ∩ d.block b
      have cap : S.card ≤ k := (card_le_card inter_subset_left).trans
        (card_image_le.trans (width i))
      obtain ⟨x, yes, fit⟩ := lab.extend b (target b) S inter_subset_right cap v
      refine ⟨x, yes, ?_⟩
      intro j l hl eq
      have same : i = j := by
        by_contra h
        exact multi ⟨i, j, h, hi, mem_image.mpr ⟨l, hl, eq⟩⟩
      subst j
      exact (fit l.1 (mem_inter.mpr ⟨mem_image_of_mem _ hl, (d.mem _ _).mpr eq⟩)).trans (hv l hl)
    · obtain ⟨x, yes, _⟩ := lab.extend b (target b) ∅ (empty_subset _) (by simp) a
      exact ⟨x, yes, fun i l hl eq => (used ⟨i, mem_image.mpr ⟨l, hl, eq⟩⟩).elim⟩
  choose x hx using localChoice
  refine ⟨fun i => x (d.blockOf i) i, fun i l hl => (hx _).2 i l hl rfl, fun b => ?_⟩
  refine (lab.locality b _ (x b) ?_).trans (hx b).1
  intro i hi
  rw [(d.mem i b).mp hi]

theorem projection_arity {r : Nat} {D : ι → Finset Term}
    (hk : 0 < k) (small : ∀ b, (d.block b).card ≤ r)
    (width : ∀ i, ∀ t ∈ D i, t.card ≤ k) (lab : LocalFunctions d k L) :
    ∃ P, P.card ≤ projectionBound k r (Fintype.card ι) ∧ ValuesExtend lab.read D P := by
  obtain ⟨P, R, cap, sep, witnesses⟩ := d.exists_witnesses hk small width
  refine ⟨P, cap, fun a sat target keep => ?_⟩
  obtain ⟨t, ht, shared⟩ := d.exists_terms width sep (witnesses a sat)
  obtain ⟨x, hx, labels⟩ := lab.exists_assignment (fun i => (ht i).2) (fun i => width i _ (ht i).1)
    shared target keep
  exact ⟨x, fun i => ⟨_, (ht i).1, hx i⟩, labels⟩

end B0006
