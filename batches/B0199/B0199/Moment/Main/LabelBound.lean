module

public import B0199.Moment.Main.LabelCounts
public import B0199.Moment.Main.AffineCounts

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

def frobeniusMap (d : LowDatum D) (q : PrimeIdeal D.F) :
    Residue D d.lattice 1 →+ Residue D d.lattice 1 :=
  (residueAct D d.lattice 1 (selPhi D q)).toAddMonoidHom - AddMonoidHom.id _

theorem frobeniusMap_apply (d : LowDatum D) (q : PrimeIdeal D.F) (s : Residue D d.lattice 1) :
    frobeniusMap d q s = residueAct D d.lattice 1 (selPhi D q) s - s := rfl

def kernelCard (d : LowDatum D) (q : PrimeIdeal D.F) : ℕ := Nat.card (frobeniusMap d q).ker

theorem kernelCard_pos (d : LowDatum D) (q : PrimeIdeal D.F) : 0 < kernelCard d q := by
  have : Finite (Residue D d.lattice 1) := residue_finite (lattice_stable d) 1
  exact Nat.card_pos

theorem card_first_solutions_le (d : LowDatum D) (q : PrimeIdeal D.F)
    (v : Residue D d.lattice 1) :
    {s | v = residueAct D d.lattice 1 (selPhi D q) s - s}.ncard ≤ kernelCard d q := by
  have : Finite (Residue D d.lattice 1) := residue_finite (lattice_stable d) 1
  rcases Set.eq_empty_or_nonempty {s | v = residueAct D d.lattice 1 (selPhi D q) s - s} with
    h | ⟨s₀, hs₀⟩
  · rw [h, Set.ncard_empty]
    exact Nat.zero_le _
  · have h1 := Set.ncard_le_ncard_of_injOn (fun s => s - s₀)
      (s := {s | v = residueAct D d.lattice 1 (selPhi D q) s - s})
      (t := ((frobeniusMap d q).ker : Set (Residue D d.lattice 1)))
      (fun s hs => by
        show frobeniusMap d q (s - s₀) = 0
        have h1 : v = residueAct D d.lattice 1 (selPhi D q) s - s := hs
        have h2 : v = residueAct D d.lattice 1 (selPhi D q) s₀ - s₀ := hs₀
        rw [map_sub, frobeniusMap_apply, frobeniusMap_apply, ← h1, ← h2, sub_self])
      (fun s _ s' _ e => sub_left_injective e) (Set.toFinite _)
    rw [← Nat.card_coe_set_eq] at h1
    exact h1

theorem kernelCard_of_split (d : LowDatum D) {q : PrimeIdeal D.F} (hq : IsSplitIn (K1 d) q) :
    kernelCard d q = Nat.card (Residue D d.lattice 1) := by
  have hT := lattice_stable d
  have hφ : selPhi D q ∈ (residualField D d.lattice).fixingSubgroup :=
    K1_le_residualField_fixing d (hq _ (selPhi_spec D q).2)
  have hk : selPhi D q ∈ residualKernel d.lattice := by
    rw [← (residualField_spec hT).1]
    exact hφ
  have hker : (frobeniusMap d q).ker = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [AddMonoidHom.mem_ker, frobeniusMap_apply, hk.1 x, sub_self]
  rw [kernelCard, hker, AddSubgroup.card_top]

def secondValue (d : LowDatum D) {P : Finset (PrimeIdeal D.F)} (γ : PrimeIdeal D.F → ZMod D.p)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) (t : P)
    (s : P → Residue D d.lattice 1) : Residue D d.lattice 1 :=
  (zS (selPhi D t.1) + ∑ q, sectionExtended d q.1 (labelVector d (γ q.1) (s q)) (selPhi D t.1)).1 -
    (zS (selPhi D t.1) +
      ∑ q, sectionExtended d q.1 (labelVector d (γ q.1) (s q)) (selPhi D t.1)).2.val • s t -
    frobeniusOffset d t.1 (s t)

def smallLabels (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    Set (P → Residue D d.lattice 1) :=
  {s | (∀ q, d.column (selPhi D q.1) = residueAct D d.lattice 1 (selPhi D q.1) (s q) - s q) ∧
    ∀ t : P, ¬ IsLargePrime H t.1 → secondValue d γ zS t s ∈ (frobeniusMap d t.1).range}

theorem frobeniusCondition_iff {d : LowDatum D} {q : PrimeIdeal D.F}
    {s : Residue D d.lattice 1} {x : Residue D d.lattice 1 × ZMod D.p} :
    FrobeniusCondition d q s x ↔ x.1 - x.2.val • s - frobeniusOffset d q s ∈
      (frobeniusMap d q).range :=
  ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

theorem labelSet_subset_smallLabels (d : LowDatum D) (H : ℝ) (P : Finset (PrimeIdeal D.F))
    (γ : PrimeIdeal D.F → ZMod D.p) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    labelSet d H P γ zS ⊆ smallLabels d H P γ zS :=
  fun _ hs => ⟨hs.1, fun t _ => frobeniusCondition_iff.1 (hs.2.1 t)⟩

theorem nsmul_inv_val {d : LowDatum D} {c : ZMod D.p} (hc : c ≠ 0)
    (s : Residue D d.lattice 1) : c.val • (c⁻¹.val • s) = s := by
  rw [← mul_nsmul', ← nsmul_mod_p, ← ZMod.val_mul, mul_inv_cancel₀ hc, ZMod.val_one, one_nsmul]

set_option linter.deprecated false in
open scoped Classical in
theorem card_smallLabels_le (hsec : Local.SectionFamiliesP) {d : LowDatum D} {H : ℝ}
    {P : Finset (PrimeIdeal D.F)} {γ : PrimeIdeal D.F → ZMod D.p} (hγ : ∀ q : P, γ q.1 ≠ 0)
    (hSR : SmallRank D H ↑P) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod D.p) :
    ((smallLabels d H P γ zS).ncard : ℝ) ≤
      ∏ q ∈ Finset.univ.filter (fun q : P => IsLargePrime H q.1), (kernelCard d q.1 : ℝ) := by
  have hT := lattice_stable d
  have : Finite (Residue D d.lattice 1) := residue_finite hT 1
  have hR := hsec D d
  have hext : ∀ q s g, sectionExtended d q (s, 0) g = (sectionV d q s g, 0) :=
    hR.2.2.2.2.2.1
  let split : P → Prop := fun q => IsLargePrime H q.1 ∧ IsSplitIn (K1 d) q.1
  let small : P → Prop := fun q => ¬ IsLargePrime H q.1
  let Sol : P → Set (Residue D d.lattice 1) := fun q =>
    {s | d.column (selPhi D q.1) = residueAct D d.lattice 1 (selPhi D q.1) s - s}
  let w : P → ℕ := fun q => kernelCard d q.1
  let B : P → P → Residue D d.lattice 1 →+ Residue D d.lattice 1 := fun t i =>
    AddMonoidHom.mk' (fun s => sectionV d i.1 ((γ i.1).val • s) (selPhi D t.1))
      fun a b => by rw [smul_add, map_add, Pi.add_apply]
  have hsmall : ∀ q, q ∈ smallPrimes D H ↑P ↔ ∃ h : q ∈ P, small ⟨q, h⟩ := by
    intro q
    constructor
    · rintro ⟨hq, hn⟩
      exact ⟨hq, fun hl => absurd hl (not_lt.2 hn)⟩
    · rintro ⟨h, hs⟩
      exact ⟨h, le_of_not_gt hs⟩
  have hfin : ∀ F : PrimeIdeal D.F → ZMod D.p,
      ∑ᶠ q ∈ smallPrimes D H ↑P, F q = ∑ q ∈ Finset.univ.filter small, F q.1 := by
    intro F
    have e : smallPrimes D H ↑P = ↑(P.filter fun q => ¬ IsLargePrime H q) := by
      ext q
      rw [Finset.coe_filter]
      constructor
      · intro hq
        obtain ⟨h, hs⟩ := (hsmall q).1 hq
        exact ⟨h, hs⟩
      · rintro ⟨h, hs⟩
        exact (hsmall q).2 ⟨h, hs⟩
    rw [e, finsum_mem_coe_finset, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_coe_sort P]
  have key := card_affine_labels_le_p D.p (residue_one_p_smul d.lattice) split small Sol w
    (fun q _ => card_first_solutions_le d q.1 _) (fun q hq => kernelCard_of_split d hq.2)
    (fun t => (frobeniusMap d t.1).range)
    (fun t _ => card_quotient_range_eq_card_ker (frobeniusMap d t.1))
    (fun t s => secondValue d γ zS t s) B ?_ ?_
  · have hS : 0 < ∏ t ∈ Finset.univ.filter small, (w t : ℝ) :=
      Finset.prod_pos fun t _ => by exact_mod_cast kernelCard_pos d t.1
    have hsplitprod : ∏ q, (w q : ℝ) = (∏ q ∈ Finset.univ.filter
        (fun q : P => IsLargePrime H q.1), (w q : ℝ)) *
          ∏ t ∈ Finset.univ.filter small, (w t : ℝ) := by
      rw [Finset.prod_filter_mul_prod_filter_not]
    have key' : ((smallLabels d H P γ zS).ncard : ℝ) * ∏ t ∈ Finset.univ.filter small, (w t : ℝ) ≤
        ∏ q, (w q : ℝ) := key
    rw [hsplitprod] at key'
    exact le_of_mul_le_mul_right key' hS
  · intro t ht m m' hmm'
    have htt : m t = m' t := hmm' t fun h => ht h.1
    have hdiff : ∀ q : P,
        sectionExtended d q.1 (labelVector d (γ q.1) (m q)) (selPhi D t.1) =
          sectionExtended d q.1 (labelVector d (γ q.1) (m' q)) (selPhi D t.1) +
            (B t q (m q - m' q), 0) := by
      intro q
      have e : labelVector d (γ q.1) (m q) = labelVector d (γ q.1) (m' q) +
          ((γ q.1).val • (m q - m' q), 0) := by
        unfold labelVector
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, smul_sub]
        abel
      rw [e, map_add, Pi.add_apply, hext]
      rfl
    have hfilt : ∑ q, B t q (m q - m' q) = ∑ i ∈ Finset.univ.filter split, B t i (m i - m' i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : split q
      · rw [if_pos hq]
      · rw [if_neg hq, hmm' q hq, sub_self, map_zero]
    rw [← hfilt]
    simp only [secondValue, htt, hdiff, Finset.sum_add_distrib, Prod.fst_add, Prod.snd_add,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_const_zero, add_zero]
    abel
  · intro l hl hsum t ht
    let l' : PrimeIdeal D.F → (Residue D d.lattice 1 →+ ZMod D.p) := fun q =>
      if h : q ∈ P then l ⟨q, h⟩ else 0
    have hl' : ∀ q : P, l' q.1 = l q := fun q => dif_pos q.2
    have h0 := hSR d l' (fun q hq x => ?_) (fun i hi hsp s => ?_)
    · have e := h0 t.1 ((hsmall t.1).2 ⟨t.2, ht⟩)
      rw [hl'] at e
      exact e
    · obtain ⟨hq, hqs⟩ := (hsmall q).1 hq
      rw [show l' q = l ⟨q, hq⟩ from hl' ⟨q, hq⟩]
      have e := hl ⟨q, hq⟩ hqs _ ⟨x, rfl⟩
      rw [frobeniusMap_apply, map_sub, sub_eq_zero] at e
      exact e
    · rw [hfin]
      have e := hsum ⟨i, hi.1⟩ ⟨hi.2, hsp⟩ ((γ i)⁻¹.val • s)
      simp only [B, AddMonoidHom.mk'_apply] at e
      rw [nsmul_inv_val (hγ ⟨i, hi.1⟩)] at e
      refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) e
      rw [hl' q]

end B0199.Moment
