module

public import B0199.Moment.Cube.PrefixCorners

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem K1_le_Kprime (d : LowDatum D) (m : ℕ) : K1 d ≤ Kprime d m :=
  le_fixedField_closure fun _ hg => hg.1

theorem localAllowed_congr {k : ℕ} {χ χ' : PChar D.p D.F D.L} {v : Place D.F}
    (h : ∀ g ∈ decomposition D.L v, χ.1 g = χ'.1 g) :
    localAllowed D T k χ v = localAllowed D T k χ' v := by
  have e : χ.1.comp (decomposition D.L v).subtype = χ'.1.comp (decomposition D.L v).subtype :=
    MonoidHom.ext fun g => h g.1 g.2
  unfold localAllowed
  rw [e]

variable {d : LowDatum D} {m : ℕ}

theorem Shape.not_mem_enlargedSet_of_inactive (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {w : PrimeIdeal D.F} (hw : w ∈ fr.inactive) :
    w ∉ enlargedSet D := by
  have h : w ∈ supportSet D.p D.L (enlargedSet D) fr.base := by
    rw [hadm.2.2.2]
    exact hw
  exact h.1

theorem Shape.twistAt_old (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hadm : fr.IsAdmissible x)
    (hrec : ∀ s, RecordSplits d (fr.record s)) {v : Place D.F} (hv : IsOld (enlargedSet D) v)
    {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L v) : (fr.twistAt x).1 g = fr.base.1 g := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hzero : ∀ s, sectionScalar d (x s) 1 g = 0 := by
    intro s
    have hsplit : IsSplitIn (K1 d) (x s) := fun h hh =>
      fixingSubgroup_le_of_le (K1_le_Kprime d m) (fr.split_of_admissible hadm s (hrec s) h hh)
    obtain ⟨c, hc⟩ := (hsec (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.2 hsplit v hv
    rw [hc g hg, sub_self]
  have e := fr.twistAt_spec x hsec hx g
  simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at e
  exact Multiplicative.toAdd.injective e

theorem Shape.twistAt_inactive (fr : Shape D d m) {x x' : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hT : Local.TameGeneratorP)
    (hS : Arith.EnlargedSetSpec) (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (htab : fr.table x = fr.table x') {w : PrimeIdeal D.F} (hw : w ∈ fr.inactive) :
    ∀ g ∈ decomposition D.L (.inl w), (fr.twistAt x).1 g = (fr.twistAt x').1 g := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hx' : ∀ s, x' s ∉ enlargedSet D ∧ Ideal.absNorm (x' s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm'.1 s).1, (hadm'.1 s).2.1⟩
  have hwS := fr.not_mem_enlargedSet_of_inactive hadm hw
  have hpw : (D.p : 𝓞 D.F) ∉ w.asIdeal := fun h => hwS ((hS D).2.1 _ h)
  have hcoc : ∀ y : ActiveTuple m D.F, ∀ g g' : Gal(D.L/D.F),
      Multiplicative.toAdd ((fr.twistAt y).1 (g * g')) =
        Multiplicative.toAdd ((fr.twistAt y).1 g) + Multiplicative.toAdd ((fr.twistAt y).1 g') :=
    fun y g g' => by rw [map_mul, toAdd_mul]
  have hin : ∀ y : ActiveTuple m D.F, fr.IsAdmissible y → ∀ g ∈ inertiaAt D w,
      Multiplicative.toAdd ((fr.twistAt y).1 g) = Multiplicative.toAdd (fr.base.1 g) := by
    intro y hy g hg
    have hy' : ∀ s, y s ∉ enlargedSet D ∧ Ideal.absNorm (y s).asIdeal ≡ 1 [MOD D.p] :=
      fun s => ⟨(hy.1 s).1, (hy.1 s).2.1⟩
    have hz : ∀ s, sectionScalar d (y s) 1 g = 0 := fun s =>
      (hsec (y s) (hy' s).1 (hy' s).2 1 rfl).2.2.2.1 w hwS
        (fun e => fr.ne_inactive hy s (e ▸ hw)) g hg
    rw [fr.twistAt_spec y hsec hy' g]
    simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]
  have hφ : ∀ s, sectionScalar d (x s) 1 (selPhi D w) = sectionScalar d (x' s) 1 (selPhi D w) := by
    intro s
    have e := congrArg (fun t => (t.scalar.evaluation 1 : ZMod D.p))
      (congrFun (congrFun htab (.inr s)) (.inl ⟨w, hw⟩))
    simp only [Shape.table, Shape.fixedPlaceTable, sectionEntry, Shape.primeAt, ↓reduceIte] at e
    exact e
  intro g hg
  have key := scalar_isGaloisAction.eq_on_decomposition hT hpw
    (fun g => Multiplicative.toAdd ((fr.twistAt x).1 g))
    (fun g => Multiplicative.toAdd ((fr.twistAt x').1 g))
    ((fr.twistAt x).2.comp _) ((fr.twistAt x').2.comp _) (hcoc x) (hcoc x')
    (fun g hg => by rw [hin x hadm g hg, hin x' hadm' g hg]) (by
      show Multiplicative.toAdd ((fr.twistAt x).1 (selPhi D w)) =
        Multiplicative.toAdd ((fr.twistAt x').1 (selPhi D w))
      rw [fr.twistAt_spec x hsec hx, fr.twistAt_spec x' hsec hx']
      simp only [hφ]) g hg
  exact Multiplicative.toAdd.injective key

theorem Shape.localAllowed_eq_of_table (fr : Shape D d m) {x x' : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hT : Local.TameGeneratorP)
    (hS : Arith.EnlargedSetSpec) (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (hrec : ∀ s, RecordSplits d (fr.record s)) (htab : fr.table x = fr.table x') (k : ℕ)
    (v : Place D.F) (hv : IsOld (enlargedSet D) v ∨ ∃ q ∈ fr.inactive, v = .inl q) :
    localAllowed D d.lattice k (fr.twistAt x) v = localAllowed D d.lattice k (fr.twistAt x') v := by
  refine localAllowed_congr fun g hg => ?_
  rcases hv with ho | ⟨w, hw, rfl⟩
  · rw [fr.twistAt_old hsec hadm hrec ho hg, fr.twistAt_old hsec hadm' hrec ho hg]
  · exact fr.twistAt_inactive hsec hT hS hadm hadm' htab hw g hg

end B0199.Moment.Cube
