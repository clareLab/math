module

public import B0169.BinomialSum

@[expose] public section

namespace B0169

open Finset Function B0055 B0055.Statements Labelling

open scoped Classical

namespace BinomialSum

variable {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

theorem mem_partitionLabellings {M D : ℕ} {m : Fin M → ℕ} {L : Labelling (Fin M) D}
    (hL : L ∈ partitionLabellings M D m) : IsPartition univ L.supp ∧ L.count = m :=
  (mem_filter.1 hL).2

noncomputable def topForm (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (Φ : BinomialSum V) (D : ℕ)
    (j : Fin Φ.q) (h : Fin D → V) : ZMod p :=
  if Φ.termDegree p j = D then
    binomialTopForm p (Φ.term j).R (Φ.term j).s (Φ.term j).m h
  else 0

theorem IsValid.cubeDiff_monomial {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (j : Fin Φ.q) (h : Fin D → V) (x : V) :
    cubeDiff (Φ.monomial p j) h x = toCircle p (Φ.topForm p D j h) := by
  unfold topForm
  split_ifs with hb
  · have := (hΦ.term j).cubeDiff_eq (D := D) (by rw [term_degreeBound, hb]) h x
    rwa [show (Φ.term j).toFun p = Φ.monomial p j from funext (term_toFun Φ j)] at this
  · rw [toCircle_zero, cubeDiff_eq_mixedDiff]
    refine (hΦ.isNonclassicalPoly_monomial j).mixedDiff_eq_zero ?_ h x
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_ne (hΦ.termDegree_le j) hb

theorem IsValid.cubeDiff_toFun {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (h : Fin D → V) (x : V) :
    cubeDiff (Φ.toFun p) h x = toCircle p (∑ j, (Φ.z j : ZMod p) * Φ.topForm p D j h) := by
  show cubeDiff (fun y => ∑ j, Φ.z j • Φ.monomial p j y) h x = _
  rw [cubeDiff_eq_mixedDiff, mixedDiff_sum, toCircle_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mixedDiff_zsmul, ← cubeDiff_eq_mixedDiff, hΦ.cubeDiff_monomial j h x,
    toCircle_intCast_mul]

noncomputable def blockFactor (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (Φ : BinomialSum V)
    {D : ℕ}
    (B : Finset (Fin D)) (i : Fin Φ.k) (h : Fin D → V) : ZMod p :=
  binomialFactor p (Φ.R i) (Φ.s i) B h

noncomputable def labelFactor (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (Φ : BinomialSum V)
    {D : ℕ} (j : Fin Φ.q) (L : Labelling (Fin (Φ.support j).card) D) (B : Finset (Fin D))
    (h : Fin D → V) : ZMod p :=
  (L B).elim 1 fun a => Φ.blockFactor p B ((Φ.support j).equivFin.symm a) h

def FirstBlock (Φ : BinomialSum V) (D : ℕ) (i₀ : Fin D) : Type :=
  {x : Finset (Fin D) × Fin Φ.k // i₀ ∈ x.1 ∧ x.1 ≠ univ}

noncomputable instance (Φ : BinomialSum V) (D : ℕ) (i₀ : Fin D) :
    Fintype (Φ.FirstBlock D i₀) :=
  Subtype.fintype _

noncomputable def restPart (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (Φ : BinomialSum V)
    {D : ℕ} (j : Fin Φ.q) (B : Finset (Fin D)) (i : Fin Φ.k) (h : Fin D → V) : ZMod p :=
  if Φ.termDegree p j = D then
    ∑ L ∈ partitionLabellings (Φ.support j).card D (Φ.term j).m,
      if (L B).map (fun a => ((Φ.support j).equivFin.symm a : Fin Φ.k)) = some i then
        ∏ B' ∈ L.supp.erase B, Φ.labelFactor p j L B' h
      else 0
  else 0

theorem binomialFactor_isMultilinearOn (Φ : BinomialSum V) {D : ℕ} (hΦ : ∀ i, 2 ≤ Φ.s i)
    (hR : ∀ i, HasPadicDegree p (Φ.s i) (Φ.R i)) (B : Finset (Fin D)) (i : Fin Φ.k) :
    IsMultilinearOn B (Φ.blockFactor p B i) := by
  have hk : 1 ≤ Φ.s i + (B.card - Φ.s i) / (p - 1) * (p - 1) := by
    have := hΦ i
    omega
  exact blockEval_isMultilinearOn (isMultilinearOn_topForm
    ((hR i).isNonclassicalPoly hp.out.pos _) hk) B

theorem IsValid.restPart_isMultilinearOn {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (j : Fin Φ.q) (B : Finset (Fin D)) (i : Fin Φ.k) :
    IsMultilinearOn Bᶜ (Φ.restPart p j B i) := by
  unfold restPart
  split_ifs with hb
  · refine IsMultilinearOn.sum _ fun L hL => ?_
    by_cases hc : (L B).map (fun a => ((Φ.support j).equivFin.symm a : Fin Φ.k)) = some i
    · have hB : B ∈ L.supp := by
        rw [mem_supp]
        cases hLB : L B with
        | none => rw [hLB] at hc; simp at hc
        | some a => rfl
      have hP := (mem_partitionLabellings hL).1.erase hB
      rw [← compl_eq_univ_sdiff] at hP
      refine (IsMultilinearOn.prod hP (F := fun B' h => Φ.labelFactor p j L B' h)
        fun B' hB' => ?_).congr fun h => by simp only [hc, ↓reduceIte]
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_supp.1 (mem_of_mem_erase hB'))
      refine (binomialFactor_isMultilinearOn Φ hΦ.two_le_s hΦ.degree B'
        ((Φ.support j).equivFin.symm a)).congr fun h => ?_
      simp only [labelFactor, ha, Option.elim]
    · exact IsMultilinearOn.zero.congr fun h => by simp only [hc, ↓reduceIte]
  · exact IsMultilinearOn.zero

theorem IsValid.binomialEval_eq {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (j : Fin Φ.q) (i₀ : Fin D) (L : Labelling (Fin (Φ.support j).card) D)
    (hL : L ∈ partitionLabellings (Φ.support j).card D (Φ.term j).m) (h : Fin D → V) :
    binomialEval p (Φ.term j).R (Φ.term j).s L h =
      ∑ x : Φ.FirstBlock D i₀,
        if (L x.1.1).map (fun a => ((Φ.support j).equivFin.symm a : Fin Φ.k)) = some x.1.2 then
          Φ.blockFactor p x.1.1 x.1.2 h * ∏ B' ∈ L.supp.erase x.1.1, Φ.labelFactor p j L B' h
        else 0 := by
  obtain ⟨hP, hcount⟩ := mem_partitionLabellings hL
  obtain ⟨B₀, hB₀, hi₀⟩ := (hP.mem_iff i₀).1 (mem_univ i₀)
  obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (mem_supp.1 hB₀)
  have h2 : 2 ≤ L.supp.card := by
    rw [BinomialTerm.card_supp_eq_sum_count, hcount]
    exact (hΦ.term j).two_le_sum
  have hne : B₀ ≠ univ := (hP.ssubset_of_two_le h2 hB₀).ne
  let x₀ : Φ.FirstBlock D i₀ := ⟨(B₀, (Φ.support j).equivFin.symm a₀), hi₀, hne⟩
  rw [sum_eq_single x₀]
  · simp only [x₀, ha₀, Option.map_some, ↓reduceIte]
    have h1 : binomialEval p (Φ.term j).R (Φ.term j).s L h =
        ∏ B ∈ L.supp, Φ.labelFactor p j L B h := by
      have h0 : binomialEval p (Φ.term j).R (Φ.term j).s L h =
          ∏ B, Φ.labelFactor p j L B h := rfl
      rw [h0]
      refine (prod_subset (subset_univ _) fun B _ hB => ?_).symm
      show (L B).elim 1 (fun a => Φ.blockFactor p B ((Φ.support j).equivFin.symm a) h) = 1
      rw [eq_none_of_notMem_supp hB]
      rfl
    rw [h1, ← mul_prod_erase _ _ hB₀]
    simp only [labelFactor, ha₀, Option.elim]
  · intro x _ hx
    split_ifs with hc
    · exfalso
      apply hx
      have hxB : x.1.1 ∈ L.supp := by
        rw [mem_supp]
        cases hLB : L x.1.1 with
        | none => rw [hLB] at hc; simp at hc
        | some a => rfl
      have hx1 : x.1.1 = B₀ := hP.eq_of_mem hxB hB₀ x.2.1 hi₀
      have hx2 : x.1.2 = (Φ.support j).equivFin.symm a₀ := by
        rw [hx1, ha₀, Option.map_some] at hc
        exact (Option.some_injective _ hc).symm
      exact Subtype.ext (Prod.ext hx1 hx2)
    · rfl
  · intro h0
    exact absurd (mem_univ x₀) h0

theorem IsValid.topForm_eq {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D) (j : Fin Φ.q)
    (i₀ : Fin D) (h : Fin D → V) :
    Φ.topForm p D j h =
      ∑ x : Φ.FirstBlock D i₀, Φ.blockFactor p x.1.1 x.1.2 h * Φ.restPart p j x.1.1 x.1.2 h := by
  unfold topForm restPart
  split_ifs with hb
  · rw [binomialTopForm]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun L hL => ?_
    rw [hΦ.binomialEval_eq j i₀ L hL h]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_ite, mul_zero]
  · simp

theorem IsValid.decompOn_topForm {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (hD : 1 ≤ D) :
    DecompOn (Set.univ : Set V) univ (fun h => ∑ j, (Φ.z j : ZMod p) * Φ.topForm p D j h)
      (2 ^ D * Φ.k) := by
  let i₀ : Fin D := ⟨0, hD⟩
  let G : Φ.FirstBlock D i₀ → (Fin D → V) → ZMod p := fun x h =>
    ∑ j, (Φ.z j : ZMod p) * Φ.restPart p j x.1.1 x.1.2 h
  have hne : ∀ x : Φ.FirstBlock D i₀, x.1.1 ≠ x.1.1ᶜ := fun x =>
    ne_compl_of_nonempty ⟨i₀, x.2.1⟩
  let t : Φ.FirstBlock D i₀ → Term (ZMod p) V D := fun x =>
    ⟨{x.1.1, x.1.1ᶜ}, fun B => if B = x.1.1 then Φ.blockFactor p x.1.1 x.1.2 else G x, 1⟩
  have hc : ∀ x : Φ.FirstBlock D i₀, x.1.1ᶜ.Nonempty := fun x =>
    nonempty_iff_ne_empty.2 fun h0 => x.2.2 ((compl_eq_empty_iff _).1 h0)
  refine ⟨Φ.FirstBlock D i₀, inferInstance, t, ?_, fun x => ⟨⟨isPartition_pair ⟨i₀, x.2.1⟩
    (hc x), fun B hB => ?_⟩, ?_⟩, fun h _ => ?_⟩
  · calc Fintype.card (Φ.FirstBlock D i₀)
        ≤ Fintype.card (Finset (Fin D) × Fin Φ.k) := Fintype.card_subtype_le _
      _ = 2 ^ D * Φ.k := by simp [Fintype.card_prod, Fintype.card_finset]
  · rcases mem_insert.1 hB with rfl | hB
    · simp only [t, ↓reduceIte]
      exact binomialFactor_isMultilinearOn Φ hΦ.two_le_s hΦ.degree _ _
    · rw [mem_singleton.1 hB]
      simp only [t, (hne x).symm, ↓reduceIte]
      exact IsMultilinearOn.sum _ fun j _ =>
        (hΦ.restPart_isMultilinearOn j x.1.1 x.1.2).const_mul _
  · simp only [t]
    rw [card_pair (hne x)]
  · simp only [Term.eval, t, one_mul]
    have he : ∀ x : Φ.FirstBlock D i₀, ∏ B ∈ ({x.1.1, x.1.1ᶜ} : Finset (Finset (Fin D))),
        (if B = x.1.1 then Φ.blockFactor p x.1.1 x.1.2 else G x) h =
        Φ.blockFactor p x.1.1 x.1.2 h * G x h := fun x => by
      rw [prod_pair (hne x)]
      simp only [(hne x).symm, ↓reduceIte]
    simp only [he, G, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hΦ.topForm_eq j i₀ h, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring

theorem IsValid.exists_topForm {D : ℕ} {Φ : BinomialSum V} (hΦ : Φ.IsValid p D)
    (hD : 1 ≤ D) :
    ∃ T : (Fin D → V) → ZMod p, (∀ h x, cubeDiff (Φ.toFun p) h x = toCircle p (T h)) ∧
      DecompOn (Set.univ : Set V) univ T (2 ^ D * Φ.k) :=
  ⟨_, hΦ.cubeDiff_toFun, hΦ.decompOn_topForm hD⟩

end BinomialSum

end B0169
