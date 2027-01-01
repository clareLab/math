module

public import B0199.Moment.Means.GoodIdentity
public import B0199.Moment.Means.TwistValues

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube NumberField

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem isAllowedTuple_of_admissible {fr : Shape D d m} {t : ActiveTuple m D.F}
    (h : fr.IsAdmissible t) : IsAllowedTuple t := fun s => ⟨(h.1 s).1, (h.1 s).2.1⟩

theorem record_eq_of_cand {H : ℝ} {e e' : GridRecord D m} {q : PrimeIdeal D.F}
    (h : q ∈ candP D m H e) (h' : q ∈ candP D m H e') (hγ : e.2.2 = e'.2.2) : e = e' := by
  obtain ⟨-, -, -, hc, hs⟩ := h
  obtain ⟨-, -, -, hc', hs'⟩ := h'
  refine Prod.ext (hc.symm.trans hc') (Prod.ext (funext fun i => ?_) hγ)
  exact Bool.eq_iff_iff.mpr ((hs i).symm.trans (hs' i))

theorem shape_eq_of (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {fr fr' : Shape D d m} {t : ActiveTuple m D.F} (hH : fr.H = fr'.H) (hR : fr.R = fr'.R)
    (ha : fr.IsAdmissible t) (ha' : fr'.IsAdmissible t) (hγ : ∀ s, fr.γ s = fr'.γ s)
    (htw : fr.twistAt t = fr'.twistAt t) : fr = fr' := by
  have hx := isAllowedTuple_of_admissible ha
  have hrec : ∀ s, fr.record s = fr'.record s := fun s =>
    record_eq_of_cand (ha.1 s) (hH ▸ ha'.1 s) (hγ s)
  have hbase : fr.base = fr'.base := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    have e1 := twistAt_spec hsec fr t hx g
    have e2 := twistAt_spec hsec fr' t hx g
    rw [htw] at e1
    have hs : ∑ s, fr.γ s * sectionScalar d (t s) 1 g =
        ∑ s, fr'.γ s * sectionScalar d (t s) 1 g :=
      Finset.sum_congr rfl fun s _ => by rw [hγ s]
    rw [hs] at e1
    exact add_right_cancel (e1.symm.trans e2)
  have hin : fr.inactive = fr'.inactive := by
    apply Finset.coe_injective
    rw [← ha.2.2.2, ← ha'.2.2.2, hbase]
  have hA : fr.recordA = fr'.recordA := hrec (posA m)
  have hB : fr.recordB = fr'.recordB := by
    have := hrec (posB m)
    simpa [Shape.record, posB] using this
  have hP : fr.prefixRecords = fr'.prefixRecords := funext fun i => hrec (.inl i)
  cases fr
  cases fr'
  simp only at hH hR hA hB hP hin hbase
  subst hH hR hA hB hP hin hbase
  rfl

theorem mem_support_of_admissible (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    {fr : Shape D d m} {t : ActiveTuple m D.F} (ha : fr.IsAdmissible t) (s : Position m) :
    t s ∈ supportSet D.p D.L (enlargedSet D) (fr.twistAt t) := by
  have hinj : Function.Injective t := fun s s' h => by
    have := ha.2.2.1 (a₁ := .inr s) (a₂ := .inr s') h
    exact Sum.inr_injective this
  have hb : ∀ s, t s ∉ supportSet D.p D.L (enlargedSet D) fr.base := by
    intro s hs
    rw [ha.2.2.2] at hs
    have := ha.2.2.1 (a₁ := .inl ⟨t s, hs⟩) (a₂ := .inr s) rfl
    exact Sum.inl_ne_inr this
  rw [supportSet_twistAt htame hES hsec fr t (isAllowedTuple_of_admissible ha) hinj ha.2.1 hb]
  exact Or.inr ⟨s, rfl⟩

def fullSet (d : LowDatum D) (H : ℝ) (χ : PChar D.p D.F D.L) :
    Set (Gal(D.L/D.F) → Residue D d.lattice 2) :=
  {θ | θ ∈ representatives D d.lattice 2 χ ∧
    (∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (θ g) = d.column g) ∧
    IsFull d 2 H χ θ}

theorem fibre_card_le (htame : Local.TameGeneratorP) (hES : Arith.EnlargedSetSpec)
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d))
    (hinj : StrictLabelInjective) (H : ℝ) (R : ℕ) (χ : PChar D.p D.F D.L)
    (hsupp : (supportSet D.p D.L (enlargedSet D) χ).Finite)
    (s : Finset ((_ : Triple D d m) × ActiveTuple m D.F))
    (hs : ∀ x ∈ s, x.1.1.H = H ∧ x.1.1.R = R ∧ BaseFixed x.1.1 x.1.2.1 x.1.2.2 x.2 ∧
      x.1.1.twistAt x.2 = χ) :
    s.card ≤ (supportSet D.p D.L (enlargedSet D) χ).ncard ^ Fintype.card (Position m) *
      Fintype.card (Position m → ZMod D.p) * fullCount d H χ := by
  classical
  by_cases hfin : (fullSet d H χ).Finite
  · let U := Fintype.piFinset (fun _ : Position m => hsupp.toFinset) ×ˢ
      (Finset.univ : Finset (Position m → ZMod D.p)) ×ˢ hfin.toFinset
    have hcard : U.card = (supportSet D.p D.L (enlargedSet D) χ).ncard ^
        Fintype.card (Position m) * Fintype.card (Position m → ZMod D.p) * fullCount d H χ := by
      simp only [U, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ]
      rw [← Set.ncard_eq_toFinset_card _ hsupp, ← Set.ncard_eq_toFinset_card _ hfin]
      unfold fullCount fullSet
      ring
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun x => (x.2, fun s => x.1.1.γ s,
      x.1.1.labelledRep x.2 2 x.1.2.2)) ?_ ?_
    · intro x hx
      obtain ⟨hH, -, ⟨had, -, -, -, -, -, -, -, -, -, τ, hτ, hlab, hcol, hfull⟩, htw⟩ := hs x hx
      have hrep : x.1.1.labelledRep x.2 2 x.1.2.2 = τ := by
        rw [show x.1.2.2 = x.1.1.strictLabel 2 x.2 τ from hlab.symm]
        exact labelledRep_eq hinj had (by norm_num) hτ
      simp only [U, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
        Set.Finite.mem_toFinset, Finset.mem_univ, true_and]
      refine ⟨fun s => ?_, ?_⟩
      · rw [← htw]
        exact mem_support_of_admissible htame hES hsec had s
      · rw [hrep, ← htw, ← hH]
        exact ⟨hτ, hcol, hfull⟩
    · intro x hx x' hx' he
      obtain ⟨hH, hR, ⟨had, -, htab, -, -, -, -, -, -, -, τ, hτ, hlab, -, -⟩, htw⟩ := hs x hx
      obtain ⟨hH', hR', ⟨had', -, htab', -, -, -, -, -, -, -, τ', hτ', hlab', -, -⟩, htw'⟩ :=
        hs x' hx'
      simp only [Prod.mk.injEq] at he
      obtain ⟨ht, hγ, hl⟩ := he
      obtain ⟨⟨fr, table, ℓ⟩, t⟩ := x
      obtain ⟨⟨fr', table', ℓ'⟩, t'⟩ := x'
      simp only at ht hγ hl hH hR had htab hlab htw hH' hR' had' htab' hlab' htw' hτ hτ'
      subst ht
      have hfr : fr = fr' := shape_eq_of hsec (hH.trans hH'.symm) (hR.trans hR'.symm) had had'
        (fun s => congrFun hγ s) (htw.trans htw'.symm)
      subst hfr
      have hrep : fr.labelledRep t 2 ℓ = τ := by
        rw [show ℓ = fr.strictLabel 2 t τ from hlab.symm]
        exact labelledRep_eq hinj had (by norm_num) hτ
      have hrep' : fr.labelledRep t 2 ℓ' = τ' := by
        rw [show ℓ' = fr.strictLabel 2 t τ' from hlab'.symm]
        exact labelledRep_eq hinj had' (by norm_num) hτ'
      have hττ : τ = τ' := hrep.symm.trans (hl.trans hrep')
      subst hττ
      have hℓ : ℓ = ℓ' := hlab.symm.trans hlab'
      subst hℓ
      have htable : table = table' := htab.symm.trans htab'
      subst htable
      rfl
  · have hempty : s = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun x hx => hfin ?_
      obtain ⟨hH, -, ⟨-, -, -, -, -, -, -, hf0, -⟩, htw⟩ := hs x hx
      rw [← htw, ← hH]
      exact Set.finite_of_ncard_pos hf0
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

end B0199.Moment.Means
