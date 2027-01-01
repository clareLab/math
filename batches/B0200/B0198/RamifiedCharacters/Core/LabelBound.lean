module

public import B0198.RamifiedCharacters.Core.LabelCounts
public import B0198.RamifiedCharacters.Core.AffineSolutionCounts
public import B0198.RamifiedCharacters.Core.DetectionModules
public import Mathlib.GroupTheory.Index

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

variable {D : Datum}

instance residueFinite (d : LowDatum D) : Finite (Residue D d.lattice 1) :=
  residue_finite (lattice_stable d)

instance residueFintype (d : LowDatum D) : Fintype (Residue D d.lattice 1) :=
  Fintype.ofFinite _

instance residueDualFintype (d : LowDatum D) : Fintype (Residue D d.lattice 1 →+ ZMod 2) :=
  @Fintype.ofFinite _ finite_addMonoidHom

theorem nat_card_subtype_eq_filter {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

def frobeniusImage (d : LowDatum D) (p : PrimeIdeal D.F) : AddSubgroup (Residue D d.lattice 1) :=
  (residueActionHom (lattice_stable d) 1 (selPhi D.L p) - AddMonoidHom.id _).range

theorem mem_frobeniusImage {d : LowDatum D} {p : PrimeIdeal D.F} {x : Residue D d.lattice 1} :
    x ∈ frobeniusImage d p ↔ ∃ t, residueAction D d.lattice 1 (selPhi D.L p) t - t = x :=
  Iff.rfl

theorem frobeniusCondition_iff {d : LowDatum D} {p : PrimeIdeal D.F}
    {s : Residue D d.lattice 1} {x : Residue D d.lattice 1 × ZMod 2} :
    FrobeniusCondition d p s x ↔ x.1 + x.2 • s - frobeniusOffset d p s ∈ frobeniusImage d p := by
  rw [mem_frobeniusImage]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

def secondValue (d : LowDatum D) {a : SquareClass D.F}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (p : oddSupportFinset D a)
    (m : oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) : Residue D d.lattice 1 :=
  (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1)).1 +
    (zS (selPhi D.L p.1) + ∑ q, sectionExtended d q.1 (m q) (selPhi D.L p.1)).2 • (m p).1 -
      frobeniusOffset d p.1 (m p).1

def annihilatorCard (d : LowDatum D) (p : PrimeIdeal D.F) : ℕ :=
  Nat.card {l : Residue D d.lattice 1 →+ ZMod 2 // ∀ h ∈ frobeniusImage d p, l h = 0}

def smallLabels (d : LowDatum D) (X : ℕ) (a : SquareClass D.F)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    Set (oddSupportFinset D a → Residue D d.lattice 1 × ZMod 2) :=
  {m | (∀ p, (m p).2 = 1) ∧
    (∀ p, d.column (selPhi D.L p.1) =
      residueAction D d.lattice 1 (selPhi D.L p.1) (m p).1 - (m p).1) ∧
    ∀ p, p.1 ∉ largePrimes D X a → secondValue d zS p m ∈ frobeniusImage d p.1}

open scoped Classical in
theorem annihilatorCard_eq_filter (d : LowDatum D) (p : PrimeIdeal D.F) :
    annihilatorCard d p = (Finset.univ.filter fun l : Residue D d.lattice 1 →+ ZMod 2 =>
      ∀ h ∈ frobeniusImage d p, l h = 0).card :=
  nat_card_subtype_eq_filter _

theorem annihilatorCard_pos (d : LowDatum D) (p : PrimeIdeal D.F) : 0 < annihilatorCard d p := by
  have : Finite (Residue D d.lattice 1 →+ ZMod 2) := finite_addMonoidHom
  have : Nonempty {l : Residue D d.lattice 1 →+ ZMod 2 // ∀ h ∈ frobeniusImage d p, l h = 0} :=
    ⟨⟨0, fun _ _ => rfl⟩⟩
  exact Nat.card_pos

open scoped Classical in
theorem annihilatorCard_eq_ker (d : LowDatum D) (p : PrimeIdeal D.F) :
    annihilatorCard d p = Nat.card
      (residueActionHom (lattice_stable d) 1 (selPhi D.L p) - AddMonoidHom.id _).ker := by
  set f := residueActionHom (lattice_stable d) 1 (selPhi D.L p) - AddMonoidHom.id _
  have h1 := card_annihilator_mul_card (frobeniusImage d p)
  have h2 := AddSubgroup.card_ker_mul_card_range f
  have e2 : Nat.card f.range = (Finset.univ.filter fun x => x ∈ frobeniusImage d p).card :=
    nat_card_subtype_eq_filter (· ∈ frobeniusImage d p)
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  rw [annihilatorCard_eq_filter]
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [h2, e2, h1, Nat.card_eq_fintype_card]

open scoped Classical in
theorem card_first_solutions_le (d : LowDatum D) (p : PrimeIdeal D.F)
    (v : Residue D d.lattice 1) :
    (Finset.univ.filter fun s => v = residueAction D d.lattice 1 (selPhi D.L p) s - s).card ≤
      annihilatorCard d p := by
  set f := residueActionHom (lattice_stable d) 1 (selPhi D.L p) - AddMonoidHom.id _
  have hf : ∀ s, f s = residueAction D d.lattice 1 (selPhi D.L p) s - s := fun _ => rfl
  rw [annihilatorCard_eq_ker]
  by_cases hne : (Finset.univ.filter fun s =>
      v = residueAction D d.lattice 1 (selPhi D.L p) s - s).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀' := (Finset.mem_filter.1 hs₀).2
    calc _ ≤ (Finset.univ.filter fun x => x ∈ f.ker).card := by
          refine Finset.card_le_card_of_injOn (fun s => s - s₀) ?_ ?_
          · intro s hs
            rw [Finset.mem_coe, Finset.mem_filter] at hs ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [AddMonoidHom.mem_ker, map_sub, hf, hf, ← hs.2, ← hs₀', sub_self]
          · intro s _ s' _ e
            exact sub_left_injective e
      _ = Nat.card f.ker := (nat_card_subtype_eq_filter (· ∈ f.ker)).symm
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

theorem annihilatorCard_of_split {d : LowDatum D} (hd : HasReferencePair d) {p : PrimeIdeal D.F}
    (hp : IsSplitIn (referenceField d) p) :
    annihilatorCard d p = Fintype.card (Residue D d.lattice 1) := by
  have hφ : selPhi D.L p ∈ (residualField D d.lattice).fixingSubgroup :=
    fixingSubgroup_referenceField_le hd (hp _ (selPhi_spec p).2)
  have hker : (residueActionHom (lattice_stable d) 1 (selPhi D.L p) -
      AddMonoidHom.id _).ker = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero]
    exact residueAction_eq_of_mem (lattice_stable d) hφ x
  rw [annihilatorCard_eq_ker, hker, AddSubgroup.card_top, Nat.card_eq_fintype_card]

open scoped Classical in
theorem card_smallLabels_le (hsec : Local.SectionFamilies) {d : LowDatum D}
    (hd : HasReferencePair d) {X : ℕ} {a : SquareClass D.F} (ha : SmallRank' D X a)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) :
    ((smallLabels d X a zS).ncard : ℝ) ≤
      ∏ p ∈ Finset.univ.filter (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a),
        (annihilatorCard d p.1 : ℝ) := by
  have hR : IsSectionData d (sectionData d) := Classical.epsilon_spec (hsec D d)
  have hext : ∀ q s g, sectionExtended d q (s, 0) g = (sectionV d q s g, 0) := hR.2.2.2.2.2.2
  let split : oddSupportFinset D a → Prop := fun p =>
    p.1 ∈ largePrimes D X a ∧ IsSplitIn (referenceField d) p.1
  let small : oddSupportFinset D a → Prop := fun p => p.1 ∉ largePrimes D X a
  let Sol : oddSupportFinset D a → Finset (Residue D d.lattice 1) := fun p =>
    Finset.univ.filter fun s =>
      d.column (selPhi D.L p.1) = residueAction D d.lattice 1 (selPhi D.L p.1) s - s
  let w : oddSupportFinset D a → ℕ := fun p => annihilatorCard d p.1
  let g : oddSupportFinset D a → (oddSupportFinset D a → Residue D d.lattice 1) →
      Residue D d.lattice 1 := fun t s => secondValue d zS t fun p => (s p, 1)
  let B : oddSupportFinset D a → oddSupportFinset D a →
      Residue D d.lattice 1 →+ Residue D d.lattice 1 := fun t i =>
    (Pi.evalAddMonoidHom (fun _ => Residue D d.lattice 1) (selPhi D.L t.1)).comp (sectionV d i.1)
  have hsmallmem : ∀ q, q ∈ smallPrimes D X a ↔
      ∃ h : q ∈ oddSupportFinset D a, small ⟨q, h⟩ := by
    intro q
    constructor
    · rintro ⟨hq, hn⟩
      exact ⟨mem_oddSupportFinset.2 hq, fun hl => absurd hl.2 (not_lt.2 hn)⟩
    · rintro ⟨h, hs⟩
      exact ⟨mem_oddSupportFinset.1 h, le_of_not_gt fun hlt => hs ⟨mem_oddSupportFinset.1 h, hlt⟩⟩
  have hfin : ∀ F : PrimeIdeal D.F → ZMod 2,
      ∑ᶠ q ∈ smallPrimes D X a, F q = ∑ q ∈ Finset.univ.filter small, F q.1 := by
    intro F
    have e : smallPrimes D X a =
        ↑((oddSupportFinset D a).filter fun q => q ∉ largePrimes D X a) := by
      ext q
      rw [Finset.coe_filter]
      constructor
      · intro hq
        obtain ⟨h, hs⟩ := (hsmallmem q).1 hq
        exact ⟨h, hs⟩
      · rintro ⟨h, hs⟩
        exact (hsmallmem q).2 ⟨h, hs⟩
    rw [e, finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort (oddSupportFinset D a)]
  have key := card_affine_labels_le split small Sol w
    (fun p _ => card_first_solutions_le d p.1 _)
    (fun p hp => annihilatorCard_of_split hd hp.2) (fun t => frobeniusImage d t.1)
    (fun t _ => (annihilatorCard_eq_filter d t.1).symm) g B ?_ ?_
  · let T : Set (oddSupportFinset D a → Residue D d.lattice 1) :=
      {s | (∀ p, s p ∈ Sol p) ∧ ∀ t, small t → g t s ∈ frobeniusImage d t.1}
    have hsub : smallLabels d X a zS ⊆ (fun s p => (s p, (1 : ZMod 2))) '' T := by
      intro m hm
      have em : (fun p => ((m p).1, (1 : ZMod 2))) = m :=
        funext fun p => Prod.ext rfl (hm.1 p).symm
      refine ⟨fun p => (m p).1, ⟨fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.2.1 p⟩,
        fun t ht => ?_⟩, em⟩
      show secondValue d zS t (fun p => ((m p).1, 1)) ∈ _
      rw [em]
      exact hm.2.2 t ht
    have hcard : ((smallLabels d X a zS).ncard : ℝ) ≤ (T.ncard : ℝ) := by
      have h1 := Set.ncard_le_ncard hsub ((Set.toFinite T).image _)
      have h2 := Set.ncard_image_le (f := fun s p => (s p, (1 : ZMod 2))) (Set.toFinite T)
      exact_mod_cast h1.trans h2
    have hS : 0 < ∏ t ∈ Finset.univ.filter small, (w t : ℝ) :=
      Finset.prod_pos fun t _ => by exact_mod_cast annihilatorCard_pos d t.1
    have hsplitprod : ∏ p, (w p : ℝ) = (∏ p ∈ Finset.univ.filter
        (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a), (w p : ℝ)) *
          ∏ t ∈ Finset.univ.filter small, (w t : ℝ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun p : oddSupportFinset D a => p.1 ∈ largePrimes D X a)]
    rw [hsplitprod] at key
    exact hcard.trans (le_of_mul_le_mul_right key hS)
  · intro t ht s s' hss'
    have htt : s t = s' t := hss' t fun h => ht h.1
    have hdiff : ∀ q : oddSupportFinset D a, sectionExtended d q.1 (s q, 1) (selPhi D.L t.1) =
        sectionExtended d q.1 (s' q, 1) (selPhi D.L t.1) +
          (sectionV d q.1 (s q - s' q) (selPhi D.L t.1), 0) := by
      intro q
      have e : ((s q, 1) : Residue D d.lattice 1 × ZMod 2) = (s' q, 1) + (s q - s' q, 0) :=
        Prod.ext (by simp) (by simp)
      rw [e, map_add, Pi.add_apply, hext]
    have hfilt : ∑ q, sectionV d q.1 (s q - s' q) (selPhi D.L t.1) =
        ∑ i ∈ Finset.univ.filter split, B t i (s i - s' i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : split q
      · rw [ite_eq_left hq]
        rfl
      · rw [ite_eq_right hq, hss' q hq, sub_self, map_zero, Pi.zero_apply]
    rw [← hfilt]
    simp only [g, secondValue, htt, hdiff, Finset.sum_add_distrib, Prod.fst_add, Prod.snd_add,
      Prod.fst_sum, Prod.snd_sum, add_zero]
    abel
  · intro l hl hsum t ht
    let l' : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod 2) := fun q =>
      if h : q ∈ oddSupportFinset D a then l ⟨q, h⟩ else 0
    have hl' : ∀ q : oddSupportFinset D a, l' q.1 = l q := fun q => by
      exact dite_eq_left_of_eq_true (eq_true q.2)
    have h0 := ha d hd l' (fun q hq x => ?_) (fun i hi hsp s => ?_)
    · have e := h0 t.1 ((hsmallmem t.1).2 ⟨t.2, ht⟩)
      rw [hl'] at e
      exact e
    · obtain ⟨hq, hqs⟩ := (hsmallmem q).1 hq
      rw [show l' q = l ⟨q, hq⟩ from hl' ⟨q, hq⟩]
      have e := hl ⟨q, hq⟩ hqs _ (mem_frobeniusImage.2 ⟨x, rfl⟩)
      rw [map_sub, sub_eq_zero] at e
      exact e
    · have hiP : i ∈ oddSupportFinset D a := mem_oddSupportFinset.2 hi.1
      rw [hfin]
      have e := hsum ⟨i, hiP⟩ ⟨hi, hsp⟩ s
      simp only [B, hl', AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply] at e ⊢
      convert e using 2

end B0198.Moment
