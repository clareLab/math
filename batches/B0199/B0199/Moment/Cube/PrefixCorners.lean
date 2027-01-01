module

public import B0199.Moment.Cube.EndpointAgreement
public import B0199.Moment.Cube.SectionActions
public import B0199.Moment.Cube.SeparatingSet

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {T : Set (SpaceP D.p D.n)}

theorem residueMap_residueMap {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (x : Residue D T c) :
    residueMap D T h1 (residueMap D T h2 x) = residueMap D T (h1.trans h2) x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem column_one (d : LowDatum D) : d.column 1 = 0 := by
  have e := column_cocycle d 1 1
  rw [one_mul, residueAct_one] at e
  exact (add_eq_left.mp e.symm)

theorem column_vanish (hcols : Main.LowColumnsSpec) (d : LowDatum D) :
    ∀ g ∈ (residualField D d.lattice).fixingSubgroup, d.column g = 0 := by
  intro g hg
  have hlow := (hcols D d.lattice d.1.1.2 d.column).mp d.1.2.2
  have e := hlow.2.2 1 g hg
  rw [one_mul, column_one] at e
  exact e

theorem le_fixedField_closure {K : IntermediateField D.F D.L} {X : Set Gal(D.L/D.F)}
    (hX : X ⊆ K.fixingSubgroup) : K ≤ IntermediateField.fixedField (Subgroup.closure X) := by
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((Subgroup.closure_le _).mpr hX hg) x hx

theorem fixingSubgroup_le_of_le {K K' : IntermediateField D.F D.L} (h : K ≤ K')
    {g : Gal(D.L/D.F)} (hg : g ∈ K'.fixingSubgroup) : g ∈ K.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x (h hx)

theorem residualField_le_K1 (d : LowDatum D) : residualField D d.lattice ≤ K1 d :=
  le_fixedField_closure fun _ hg => hg.1

theorem residualField_le_Kprime (d : LowDatum D) (m : ℕ) :
    residualField D d.lattice ≤ Kprime d m :=
  le_fixedField_closure fun _ hg => fixingSubgroup_le_of_le (residualField_le_K1 d) hg.1

theorem split_residual (hL : Main.LowLatticesSpec) (d : LowDatum D) {m : ℕ} {q : PrimeIdeal D.F}
    (hq : IsSplitIn (Kprime d m) q) :
    ∀ g ∈ decomposition D.L (.inl q), g ∈ (residualField D d.lattice).fixingSubgroup ∧
      ∀ y ∈ Lat D d.lattice, InLamPow D d.lattice 1 (D.ρ g y - y) := by
  intro g hg
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  have h1 := fixingSubgroup_le_of_le (residualField_le_Kprime d m) (hq g hg)
  refine ⟨h1, fun y hy => ?_⟩
  rw [fixingSubgroup_residualField hstab] at h1
  have e := h1.1 (Submodule.Quotient.mk ⟨y, hy⟩)
  rw [residueAct_mk] at e
  rw [← toResidue_eq_iff (lat_rho D d.lattice g y hy) hy, toResidue_of_mem hy,
    toResidue_of_mem (lat_rho D d.lattice g y hy)]
  exact e

variable {d : LowDatum D} {m : ℕ}

theorem Shape.split_of_admissible (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (s : Position m) (hs : RecordSplits d (fr.record s)) :
    IsSplitIn (Kprime d m) (x s) := by
  obtain ⟨i, hi, hb⟩ := hs
  have := ((hadm.1 s).2.2.2.2 i).mpr hb
  rw [hi] at this
  exact this

theorem Shape.ne_inactive (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) (s : Position m) : x s ∉ fr.inactive := fun h =>
  Sum.inl_ne_inr (hadm.2.2.1 (show fr.primeAt x (.inl ⟨x s, h⟩) = fr.primeAt x (.inr s) from rfl))

theorem Shape.ne_of_ne (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hadm : fr.IsAdmissible x) {s s' : Position m} (h : s ≠ s') : x s ≠ x s' := fun e =>
  h (Sum.inr_injective (hadm.2.2.1 (show fr.primeAt x (.inr s) = fr.primeAt x (.inr s') from e)))

theorem Shape.twistAt_selTau (fr : Shape D d m) {x : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hT : Local.TameGeneratorP)
    (hS : Arith.EnlargedSetSpec) (hadm : fr.IsAdmissible x) (s₀ : Position m) :
    Multiplicative.toAdd ((fr.twistAt x).1 (selTau D (x s₀))) = fr.γ s₀ := by
  have hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hadm.1 s).1, (hadm.1 s).2.1⟩
  have hq := (hx s₀).1
  have hpq : (D.p : 𝓞 D.F) ∉ (x s₀).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hτ : selTau D (x s₀) ∈ inertiaAt D (x s₀) := (hT D _ hpq).1.1
  have hbase : fr.base.1 (selTau D (x s₀)) = 1 := by
    by_contra hne
    have hmem : x s₀ ∈ supportSet D.p D.L (enlargedSet D) fr.base := ⟨hq, _, hτ, hne⟩
    rw [hadm.2.2.2] at hmem
    exact fr.ne_inactive hadm s₀ hmem
  rw [fr.twistAt_spec x hsec hx, hbase, toAdd_one, zero_add,
    Finset.sum_eq_single s₀]
  · rw [(hsec (x s₀) (hx s₀).1 (hx s₀).2 1 rfl).2.2.1, mul_one]
  · intro s _ hs
    rw [(hsec (x s) (hx s).1 (hx s).2 1 rfl).2.2.2.1 (x s₀) hq (fr.ne_of_ne hadm hs).symm _ hτ,
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s₀) h

theorem Shape.scalar_eq_on_decomposition (fr : Shape D d m) {x x' : ActiveTuple m D.F}
    (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d)) (hT : Local.TameGeneratorP)
    (hS : Arith.EnlargedSetSpec) (hadm : fr.IsAdmissible x) (hadm' : fr.IsAdmissible x')
    (htab : fr.table x = fr.table x') {s s₀ : Position m} (hs : s ≠ s₀) (h₀ : x s₀ = x' s₀) :
    ∀ g ∈ decomposition D.L (.inl (x s₀)),
      sectionScalar d (x s) 1 g = sectionScalar d (x' s) 1 g := by
  have hq := (hadm.1 s₀).1
  have hpq : (D.p : 𝓞 D.F) ∉ (x s₀).asIdeal := fun h => hq ((hS D).2.1 _ h)
  have hR := hsec (x s) (hadm.1 s).1 (hadm.1 s).2.1 1 rfl
  have hR' := hsec (x' s) (hadm'.1 s).1 (hadm'.1 s).2.1 1 rfl
  refine scalar_isGaloisAction.eq_on_decomposition hT hpq _ _ hR.1 hR'.1 hR.2.1 hR'.2.1
    (fun g hg => ?_) ?_
  · rw [hR.2.2.2.1 (x s₀) hq (fr.ne_of_ne hadm hs).symm g hg,
      hR'.2.2.2.1 (x s₀) hq (h₀ ▸ (fr.ne_of_ne hadm' hs).symm) g hg]
  · have e := congrArg (fun t => (t.scalar.evaluation 1 : ZMod D.p))
      (congrFun (congrFun htab (.inr s)) (.inr s₀))
    simp only [Shape.table, Shape.fixedPlaceTable, sectionEntry, Shape.primeAt, ↓reduceIte] at e
    rw [← h₀] at e
    exact e

theorem levelOneLabel_eq_zero {γ : ZMod D.p} (hγ : γ ≠ 0) {x : Residue D d.lattice 2}
    (hx : residueMap D d.lattice (show 1 ≤ 2 by norm_num) x = 0) (h : levelOneLabel d γ x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hz1 : InLamPow D d.lattice 1 z := by
    rw [← toResidue_eq_zero_iff z.2, toResidue_of_mem z.2]
    exact hx
  obtain ⟨y₀, hy₀, ez⟩ := hz1
  obtain ⟨W, hW, hWc, hWe⟩ := exists_lam_eq_mul (T := d.lattice) hγ
  have hex : ∃ s : Residue D d.lattice 1, ∃ y z' : Lat D d.lattice,
      (z' : SpaceP D.p D.n) = (D.Z ^ γ.val - 1) (y : SpaceP D.p D.n) ∧
      (Submodule.Quotient.mk z : Residue D d.lattice 2) = Submodule.Quotient.mk z' ∧
        s = (Submodule.Quotient.mk y : Residue D d.lattice 1) :=
    ⟨_, ⟨W y₀, hW y₀ hy₀⟩, z, by rw [ez, pow_one, hWe]; rfl, rfl, rfl⟩
  obtain ⟨y, z', ez', ex, es⟩ := Classical.epsilon_spec hex
  have hs : levelOneLabel d γ (Submodule.Quotient.mk z) = Submodule.Quotient.mk y := es
  rw [hs, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D d.lattice] at h
  obtain ⟨y₁, ey₁⟩ := h
  rw [ex, Submodule.Quotient.mk_eq_zero, mem_lamLat_iff D d.lattice]
  obtain ⟨w, hw, ew⟩ := Z_pow_sub_one_mem (T := d.lattice) γ.val y₁.2
  refine ⟨⟨w, hw⟩, ?_⟩
  have hc : Commute (D.Z ^ γ.val - 1) (lam D) :=
    ((Commute.refl D.Z).pow_left _ |>.sub_left (Commute.one_left _)).sub_right
      (Commute.one_right _)
  rw [ez', ey₁, pow_one, ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, ew, pow_one,
    ← mul_apply_eq_comp, ← pow_two]

end B0199.Moment.Cube
