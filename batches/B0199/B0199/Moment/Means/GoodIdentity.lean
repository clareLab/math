module

public import B0199.Moment.Means.PaddedTuples
public import B0199.Moment.Means.GoodBound

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

abbrev Triple (D : Datum) (d : LowDatum D) (m : ℕ) :=
  (fr : Shape D d m) × (fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2

def BaseFixed (fr : Shape D d m) (table : fr.TablePosition → fr.TablePosition → fr.TableEntry)
    (ℓ : fr.StrictLabel 2) (t : ActiveTuple m D.F) : Prop :=
  fr.IsAdmissible t ∧ (∀ s, RecordSplits d (fr.record s)) ∧ fr.table t = table ∧
  fr.twistAt t ∈ charSample D.p D.L (enlargedSet D) fr.H ∧
  Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1 (regConst D).2
    fr.H (fr.twistAt t) ∧
  Arith.RegularP D.p (enlargedSet D) (levelFields D m) (windowList m) (regConstK D m).1
    (regConstK D m).2 fr.H (fr.twistAt t) ∧
  fr.IsFirstEligible ℓ ∧
  0 < fullCount d fr.H (fr.twistAt t) ∧ fullCount d fr.H (fr.twistAt t) ≤ fr.R ∧
  allowedCount D d.lattice (fr.twistAt t) ≤ fr.R ∧
  ∃ τ ∈ representatives D d.lattice 2 (fr.twistAt t), fr.strictLabel 2 t τ = ℓ ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g) ∧
    IsFull d 2 fr.H (fr.twistAt t) τ

def GoodLift (R : ℕ) (H : ℝ) (j : Triple D d m) (t : ActiveTuple m D.F) : Prop :=
  j.1.H = H ∧ j.1.R = R ∧ BaseFixed j.1 j.2.1 j.2.2 t ∧
    HasLift D d.lattice 2 (m - 1) (j.1.twistAt t) (j.1.labelledRep t 2 j.2.2) ∧
    j.1.twistAt t ∈ Good D m H

theorem regular_congr {Ks : List (IntermediateField D.F D.L)} {Is : List (ℝ → ℝ × ℝ)}
    {C₀ w H : ℝ} {χ χ' : PChar D.p D.F D.L}
    (h : supportSet D.p D.L (enlargedSet D) χ = supportSet D.p D.L (enlargedSet D) χ') :
    Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w H χ ↔
      Arith.RegularP D.p (enlargedSet D) Ks Is C₀ w H χ' := by
  unfold Arith.RegularP
  rw [h]

theorem lowRegular_of_lowGood {H : ℝ} {χ : PChar D.p D.F D.L} (h : χ ∈ LowGood D H) :
    Arith.RegularP D.p (enlargedSet D) (lowFields D) lowIntervals (regConst D).1 (regConst D).2
      H χ := by
  obtain ⟨⟨χ', hs, hr⟩, -, -⟩ := h
  exact (regular_congr hs).mp hr

theorem labelledRep_eq (hinj : StrictLabelInjective) {fr : Shape D d m} {t : ActiveTuple m D.F}
    (ht : fr.IsAdmissible t) {k : ℕ} (hk : 1 ≤ k) {τ : Gal(D.L/D.F) → Residue D d.lattice k}
    (hτ : τ ∈ representatives D d.lattice k (fr.twistAt t)) :
    fr.labelledRep t k (fr.strictLabel k t τ) = τ := by
  have hspec : fr.labelledRep t k (fr.strictLabel k t τ) ∈
      representatives D d.lattice k (fr.twistAt t) ∧
        fr.strictLabel k t (fr.labelledRep t k (fr.strictLabel k t τ)) =
          fr.strictLabel k t τ :=
    Classical.epsilon_spec (p := fun θ => θ ∈ representatives D d.lattice k (fr.twistAt t) ∧
      fr.strictLabel k t θ = fr.strictLabel k t τ) ⟨τ, hτ, rfl⟩
  exact hinj D d m fr t k hk ht _ hspec.1 τ hτ hspec.2

theorem recordSplits_of_firstEligible {fr : Shape D d m} {ℓ : fr.StrictLabel 2}
    (h : fr.IsFirstEligible ℓ) : ∀ s, RecordSplits d (fr.record s) := by
  intro s
  rcases s with i | j
  · exact (h.1 i).1.1
  · fin_cases j
    · exact h.2.1.1
    · exact h.2.1.2.1

theorem goodLift_of_choice {R : ℕ} {H : ℝ} (i : liftCarrier d H)
    (hi : i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H}) (j : Triple D d m)
    (t : ActiveTuple m D.F)
    (hq : j.1.H = H ∧ j.1.R = R ∧ j.1.IsAdmissible t ∧ j.1.table t = j.2.1 ∧
      j.1.strictLabel 2 t i.2.1 = j.2.2 ∧ j.1.IsFirstEligible j.2.2 ∧
      j.1.twistAt t = i.1.1 ∧ j.1.labelledRep t 2 j.2.2 = i.2.1) :
    GoodLift R H j t := by
  obtain ⟨⟨hlow, hf0, hfR, haR, hfull, hcol, hlift⟩, hgood⟩ := hi
  obtain ⟨hH, hR, had, htab, hlab, hfe, htw, hrep⟩ := hq
  have hgood' : j.1.twistAt t ∈ Good D m H := htw ▸ hgood
  refine ⟨hH, hR, ⟨had, recordSplits_of_firstEligible hfe, htab, ?_, ?_, ?_, hfe, ?_, ?_, ?_,
    ?_⟩, ?_, hgood'⟩
  · rw [hH, htw]; exact i.1.2
  · rw [hH, htw]; exact lowRegular_of_lowGood hlow
  · rw [hH, htw]; exact hgood.2.1
  · rw [hH, htw]; exact hf0
  · rw [hH, hR, htw]; exact hfR
  · rw [hR, htw]; exact haR
  · refine ⟨i.2.1, by rw [htw]; exact i.2.2, hlab, hcol, ?_⟩
    rw [hH, htw]
    exact hfull
  · rw [hrep, htw]
    exact hlift

open scoped Classical in
theorem good_sum_eq (hFM : Main.FirstMomentBoundsP) (hFE : FirstEligibleChoice)
    (hinj : StrictLabelInjective) (R : ℕ) (H : ℝ) (hm : 3 ≤ m)
    (f : PChar D.p D.F D.L → (Gal(D.L/D.F) → Residue D d.lattice 2) → ℂ) :
    ∃ J : Finset (Triple D d m), (∀ j ∈ J, j.1.H = H ∧ j.1.R = R ∧ ∃ t, GoodLift R H j t) ∧
      ∑ᶠ i ∈ liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H}, f i.1.1 i.2.1 =
        ∑ j ∈ J, ∑ t ∈ candTuples j.1,
          if GoodLift R H j t then f (j.1.twistAt t) (j.1.labelledRep t 2 j.2.2) else 0 := by
  classical
  set G := liftSet d R (m - 1) H ∩ {i | i.1.1 ∈ Good D m H} with hGdef
  have hG : G.Finite := ((hFM.1 D d).1 R (m - 1) H).subset Set.inter_subset_left
  have hex : ∀ i ∈ hG.toFinset, ∃! q : (fr : Shape D d m) ×
      (fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2 ×
        ActiveTuple m D.F,
      q.1.H = H ∧ q.1.R = R ∧ q.1.IsAdmissible q.2.2.2 ∧ q.1.table q.2.2.2 = q.2.1 ∧
      q.1.strictLabel 2 q.2.2.2 i.2.1 = q.2.2.1 ∧ q.1.IsFirstEligible q.2.2.1 ∧
      q.1.twistAt q.2.2.2 = i.1.1 ∧ q.1.labelledRep q.2.2.2 2 q.2.2.1 = i.2.1 := by
    intro i hi
    have hi' := hG.mem_toFinset.mp hi
    exact hFE D d m R H hm i.1.1 hi'.2 i.2.1 i.2.2 hi'.1.2.2.2.2.2.1 hi'.1.2.2.2.2.1
  choose q hq hqu using hex
  let J : Finset (Triple D d m) := hG.toFinset.attach.image fun a =>
    ⟨(q a.1 a.2).1, (q a.1 a.2).2.1, (q a.1 a.2).2.2.1⟩
  refine ⟨J, ?_, ?_⟩
  · intro j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(hq a.1 a.2).1, (hq a.1 a.2).2.1, (q a.1 a.2).2.2.2,
      goodLift_of_choice a.1 (hG.mem_toFinset.mp a.2) _ _ (hq a.1 a.2)⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hG]
  simp only [← Finset.sum_filter]
  rw [Finset.sum_sigma']
  let tw : ((_ : Triple D d m) × ActiveTuple m D.F) → PChar D.p D.F D.L :=
    fun x => x.1.1.twistAt x.2
  let rp : ((_ : Triple D d m) × ActiveTuple m D.F) → Gal(D.L/D.F) → Residue D d.lattice 2 :=
    fun x => x.1.1.labelledRep x.2 2 x.1.2.2
  refine Finset.sum_bij (fun i hi => ⟨⟨(q i hi).1, (q i hi).2.1, (q i hi).2.2.1⟩,
    (q i hi).2.2.2⟩) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_sigma, Finset.mem_filter]
    refine ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_, ?_⟩
    · exact (mem_candTuples _ _).mpr fun s => (hq i hi).2.2.1.1 s
    · exact goodLift_of_choice i (hG.mem_toFinset.mp hi) _ _ (hq i hi)
  · intro i hi i' hi' he
    have h1 : tw ⟨⟨(q i hi).1, (q i hi).2.1, (q i hi).2.2.1⟩, (q i hi).2.2.2⟩ =
        tw ⟨⟨(q i' hi').1, (q i' hi').2.1, (q i' hi').2.2.1⟩, (q i' hi').2.2.2⟩ := by
      rw [he]
    have h2 : rp ⟨⟨(q i hi).1, (q i hi).2.1, (q i hi).2.2.1⟩, (q i hi).2.2.2⟩ =
        rp ⟨⟨(q i' hi').1, (q i' hi').2.1, (q i' hi').2.2.1⟩, (q i' hi').2.2.2⟩ := by
      rw [he]
    have e1 : i.1.1 = i'.1.1 := (hq i hi).2.2.2.2.2.2.1.symm.trans
      (h1.trans (hq i' hi').2.2.2.2.2.2.1)
    have e2 : HEq i.2.1 i'.2.1 := by
      have := (hq i hi).2.2.2.2.2.2.2.symm.trans (h2.trans (hq i' hi').2.2.2.2.2.2.2)
      exact heq_of_eq this
    obtain ⟨⟨χ, hχ⟩, ⟨τ, hτ⟩⟩ := i
    obtain ⟨⟨χ', hχ'⟩, ⟨τ', hτ'⟩⟩ := i'
    simp only at e1 e2
    subst e1
    cases eq_of_heq e2
    rfl
  · intro x hx
    rw [Finset.mem_sigma, Finset.mem_filter] at hx
    obtain ⟨hxJ, hxc, hH, hR, hbase, hlift, hgood⟩ := hx
    obtain ⟨hadm, -, htab, hsam, -, -, hfe, hf0, hfR, haR, τ, hτ, hlab, hcol, hfull⟩ := hbase
    have hrep : x.1.1.labelledRep x.2 2 x.1.2.2 = τ := by
      rw [← hlab]
      exact labelledRep_eq hinj hadm (by norm_num) hτ
    let i : liftCarrier d H := ⟨⟨x.1.1.twistAt x.2, hH ▸ hsam⟩,
      ⟨x.1.1.labelledRep x.2 2 x.1.2.2, by rw [hrep]; exact hτ⟩⟩
    have hiG : i ∈ G := by
      refine ⟨⟨((hFM.2 D).1 m hm).1 H hgood, hH ▸ hf0, ?_, ?_, ?_, ?_, hlift⟩, hgood⟩
      · rw [hH, hR] at hfR; exact hfR
      · rw [hR] at haR; exact haR
      · show IsFull d 2 H (x.1.1.twistAt x.2) (x.1.1.labelledRep x.2 2 x.1.2.2)
        rw [hrep]; rw [hH] at hfull; exact hfull
      · intro g
        show residueMap D d.lattice _ (x.1.1.labelledRep x.2 2 x.1.2.2 g) = _
        rw [hrep]; exact hcol g
    have hi : i ∈ hG.toFinset := hG.mem_toFinset.mpr hiG
    refine ⟨i, hi, ?_⟩
    have hxq : (⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ : (fr : Shape D d m) ×
        (fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2 ×
          ActiveTuple m D.F) = q i hi := by
      refine hqu i hi _ ⟨hH, hR, hadm, htab, ?_, hfe, rfl, rfl⟩
      show x.1.1.strictLabel 2 x.2 (x.1.1.labelledRep x.2 2 x.1.2.2) = x.1.2.2
      rw [hrep, hlab]
    have key : ∀ Q : (fr : Shape D d m) ×
        (fr.TablePosition → fr.TablePosition → fr.TableEntry) × fr.StrictLabel 2 ×
          ActiveTuple m D.F, ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩ = Q →
        (⟨⟨Q.1, Q.2.1, Q.2.2.1⟩, Q.2.2.2⟩ : (_ : Triple D d m) × ActiveTuple m D.F) = x := by
      rintro Q rfl
      rfl
    exact key _ hxq
  · intro i hi
    have e1 := (hq i hi).2.2.2.2.2.2.1
    have e2 := (hq i hi).2.2.2.2.2.2.2
    dsimp only
    rw [e1, e2]

end B0199.Moment.Means
