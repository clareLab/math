module

public import B0199.Moment.Cube.EligibleUnique

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem logLevel_of_large {H : ℝ} {q : PrimeIdeal D.F}
    (hq : Real.exp (Real.log (Real.log H) ^ 8) < primeNorm q) :
    logLevel H q = cellLevel H (cellOf H q) := by
  simp only [logLevel, cellLevel, cellOf, not_le.mpr hq, ↓reduceIte]

theorem exists_eligible {H : ℝ} {χ : PChar D.p D.F D.L} (hreq : Req D m H χ)
    {τ : Gal(D.L/D.F) → Residue D d.lattice 2} (hτ : τ ∈ representatives D d.lattice 2 χ)
    (hτr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g)
    (hfull : IsFull d 2 H χ τ) (s : Position m) (w : Residue D d.lattice 1) :
    ∃ q, q ∈ supportSet D.p D.L (enlargedSet D) χ ∧ LargeSplitAt d m H q ∧
      InWindowAt m H s q ∧ inertiaLabel D d.lattice 2 τ χ q = w := by
  obtain ⟨q, ⟨hqs, hqZ⟩, hsp, h1, h2, hl⟩ := hreq d τ hτ hτr hfull _ (window_mem m s) w
  rw [logLevel_of_large hqZ] at h1 h2
  exact ⟨q, hqs, ⟨hqZ, hsp⟩, ⟨h1, h2⟩, hl⟩

theorem exists_isFirstEligibleAt {H : ℝ} {χ : PChar D.p D.F D.L}
    {τ : Gal(D.L/D.F) → Residue D d.lattice 2}
    (hfin : (supportSet D.p D.L (enlargedSet D) χ).Finite)
    (hpre : ∀ i, ∃ q, PrefixEligibleAt d m H χ τ i q)
    (hend : ∃ q q', EndEligibleAt d m H χ τ q q') :
    ∃ x, IsFirstEligibleAt d m H χ τ x := by
  have fpre : ∀ i, {q | PrefixEligibleAt d m H χ τ i q}.Finite :=
    fun i => hfin.subset fun q hq => hq.1
  choose xi hxi using fun i => Set.exists_min_image _ (cellOf H) (fpre i) (hpre i)
  have fA : {q | ∃ q', EndEligibleAt d m H χ τ q q'}.Finite :=
    hfin.subset fun q hq => by
      obtain ⟨_, h⟩ := hq
      exact h.1
  obtain ⟨q₀, q₀', h₀⟩ := hend
  obtain ⟨A, ⟨B₀, hAB₀⟩, hAmin⟩ := Set.exists_min_image _ (cellOf H) fA ⟨q₀, q₀', h₀⟩
  have fB : {q' | EndEligibleAt d m H χ τ A q'}.Finite := hfin.subset fun q h => h.2.1
  obtain ⟨B, hAB, hBmin⟩ := Set.exists_min_image _ (cellOf H) fB ⟨B₀, hAB₀⟩
  obtain ⟨x, hxi', hxA, hxB⟩ : ∃ x : ActiveTuple m D.F, (∀ i, x (.inl i) = xi i) ∧
      x (posA m) = A ∧ x (posB m) = B :=
    ⟨Sum.elim xi (fun j => if j = 0 then A else B), fun i => rfl, by simp [posA],
      by simp [posB]⟩
  refine ⟨x, fun i => ?_, ?_, fun q q' h => ?_, fun q' h => ?_⟩
  · rw [hxi']
    exact ⟨(hxi i).1, (hxi i).2⟩
  · rw [hxA, hxB]
    exact hAB
  · rw [hxA]
    exact hAmin q ⟨q', h⟩
  · rw [hxB]
    rw [hxA] at h
    exact hBmin q' h

open scoped Classical in
def recordOf (D : Datum) (m : ℕ) (H : ℝ) (χ : PChar D.p D.F D.L) (q : PrimeIdeal D.F) :
    GridRecord D m :=
  (cellOf H q, fun i => decide (IsSplitIn ((levelFields D m).get i) q),
    Multiplicative.toAdd (χ.1 (selTau D q)))

def baseOf (d : LowDatum D) (χ : PChar D.p D.F D.L) (x : ActiveTuple m D.F) :
    PChar D.p D.F D.L :=
  haveI : Nonempty (PChar D.p D.F D.L) := ⟨⟨1, by exact IsLocallyConstant.const 1⟩⟩
  Classical.epsilon fun ψ : PChar D.p D.F D.L => ∀ g, Multiplicative.toAdd (ψ.1 g) =
    Multiplicative.toAdd (χ.1 g) -
      ∑ s, Multiplicative.toAdd (χ.1 (selTau D (x s))) * sectionScalar d (x s) 1 g

theorem baseOf_spec (hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d))
    (χ : PChar D.p D.F D.L) {x : ActiveTuple m D.F}
    (hx : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p])
    (g : Gal(D.L/D.F)) :
    Multiplicative.toAdd ((baseOf d χ x).1 g) = Multiplicative.toAdd (χ.1 g) -
      ∑ s, Multiplicative.toAdd (χ.1 (selTau D (x s))) * sectionScalar d (x s) 1 g := by
  have hR := fun s => hsec (x s) (hx s).1 (hx s).2 1 rfl
  have hR1 : ∀ s, sectionScalar d (x s) 1 1 = 0 := fun s => by
    have e := (hR s).2.1 1 1
    rw [one_mul] at e
    exact add_eq_left.mp e.symm
  let f : Gal(D.L/D.F) →* Multiplicative (ZMod D.p) :=
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (χ.1 g) -
        ∑ s, Multiplicative.toAdd (χ.1 (selTau D (x s))) * sectionScalar d (x s) 1 g)
      map_one' := by simp [hR1]
      map_mul' := fun a b => by
        rw [← ofAdd_add]
        congr 1
        rw [map_mul, toAdd_mul]
        simp only [(hR _).2.1 a b, mul_add, Finset.sum_add_distrib]
        abel }
  have hf : IsLocallyConstant f := by
    have h1 : IsLocallyConstant fun g => Multiplicative.toAdd (χ.1 g) := χ.2.comp _
    have h2 := isLocallyConstant_finsetSum Finset.univ
      (fun s g => Multiplicative.toAdd (χ.1 (selTau D (x s))) * sectionScalar d (x s) 1 g)
      fun s => (hR s).1.comp _
    exact (IsLocallyConstant.comp₂ h1 h2 fun a b => a - b).comp
      (fun a : ZMod D.p => Multiplicative.ofAdd a)
  exact Classical.epsilon_spec (p := fun ψ : PChar D.p D.F D.L => ∀ g,
    Multiplicative.toAdd (ψ.1 g) = Multiplicative.toAdd (χ.1 g) -
      ∑ s, Multiplicative.toAdd (χ.1 (selTau D (x s))) * sectionScalar d (x s) 1 g)
    ⟨⟨f, hf⟩, fun _ => rfl⟩ g

def shapeOf (d : LowDatum D) (m : ℕ) (H : ℝ) (R : ℕ) (χ : PChar D.p D.F D.L)
    (x : ActiveTuple m D.F)
    (hfin : (supportSet D.p D.L (enlargedSet D) χ \ Set.range x).Finite) : Shape D d m where
  H := H
  R := R
  prefixRecords i := recordOf D m H χ (x (.inl i))
  recordA := recordOf D m H χ (x (posA m))
  recordB := recordOf D m H χ (x (posB m))
  inactive := hfin.toFinset
  base := baseOf d χ x

theorem shapeOf_record {H : ℝ} {R : ℕ} {χ : PChar D.p D.F D.L} {x : ActiveTuple m D.F}
    (hfin : (supportSet D.p D.L (enlargedSet D) χ \ Set.range x).Finite) (s : Position m) :
    (shapeOf d m H R χ x hfin).record s = recordOf D m H χ (x s) := by
  rcases s with i | ⟨_ | _ | j, hj⟩
  · rfl
  · rfl
  · rfl
  · omega

theorem inertia_hom_vanish (hT : Local.TameGeneratorP) (hζ : Main.ZetaSpec)
    {q : PrimeIdeal D.F} (hpq : (D.p : 𝓞 D.F) ∉ q.asIdeal) (z : Gal(D.L/D.F) → ZMod D.p)
    (hz : IsLocallyConstant z) (hadd : ∀ g h, z (g * h) = z g + z h)
    (h0 : z (selTau D q) = 0) : ∀ g ∈ inertiaAt D q, z g = 0 := by
  have hp : D.p.Prime := Fact.out
  obtain ⟨hnorm, -, -, -⟩ := hT D q hpq
  obtain ⟨hP, hl⟩ := primeAbove_spec (L := D.L) q
  have h1 : z 1 = 0 := by
    have e := hadd 1 1
    rw [mul_one] at e
    exact left_eq_add.mp e
  let ψ : (primeAbove D.L q).inertia Gal(D.L/D.F) →* Multiplicative (ZMod D.p) :=
    { toFun := fun s => Multiplicative.ofAdd (z s.1)
      map_one' := by
        show Multiplicative.ofAdd (z 1) = 1
        rw [h1]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (z (a.1 * b.1)) = _
        rw [hadd]
        rfl }
  let _ : TopologicalSpace (Multiplicative (ZMod D.p)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod D.p)) := ⟨rfl⟩
  have hcont : Continuous ψ :=
    ((hz.comp fun a => Multiplicative.ofAdd a).comp_continuous continuous_subtype_val).continuous
  have hpg : IsPGroup D.p (Multiplicative (ZMod D.p)) := fun x => ⟨1, by
    rw [pow_one, ← ofAdd_toAdd x, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      ofAdd_zero]⟩
  obtain ⟨π, y, hπ, hy⟩ := exists_uniformiser_root (L := D.L) q hp.pos
  have hτy : selTau D q y = (zetaL D : D.L) * y := hnorm.2 π y hπ hy
  intro g hg
  have hmem := Local.inertia_image_cyclic q (primeAbove D.L q) hpq hP hl (zetaL D : D.L)
    (IsPrimitiveRoot.coe_units_iff.mpr (hζ D)) π y hy ⟨_, hnorm.1⟩ hτy _ ψ hcont hpg ⟨g, hg⟩
  have hτ1 : ψ ⟨_, hnorm.1⟩ = 1 := by
    show Multiplicative.ofAdd (z (selTau D q)) = 1
    rw [h0]
    rfl
  rw [hτ1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
  exact congrArg Multiplicative.toAdd hmem

theorem exists_shape (hT : Local.TameGeneratorP) (hsecs : Local.SectionFamiliesP)
    (hS : Arith.EnlargedSetSpec) (hζ : Main.ZetaSpec) (hcf : Arith.CharacterFibres)
    (hm : 3 ≤ m) (R : ℕ) (H : ℝ) {χ : PChar D.p D.F D.L} (hχ : χ ∈ Good D m H)
    {τ : Gal(D.L/D.F) → Residue D d.lattice 2} (hτ : τ ∈ representatives D d.lattice 2 χ)
    (hτr : ∀ g, residueMap D d.lattice (show 1 ≤ 2 by norm_num) (τ g) = d.column g)
    (hfull : IsFull d 2 H χ τ) (hform : ∃ a b, residueForm D d.lattice a b ≠ 0) :
    ∃ (fr : Shape D d m) (x : ActiveTuple m D.F), fr.H = H ∧ fr.R = R ∧ fr.IsAdmissible x ∧
      fr.twistAt x = χ ∧ IsFirstEligibleAt d m H χ τ x := by
  classical
  have hsec : IsSectionFamilyP d (fun _ t => t) (sectionScalar d) := (hsecs D d).2.2.2.2.1
  obtain ⟨-, -, hreq⟩ := hχ
  obtain ⟨E, C, -, -, hsupp, hrest, -, -⟩ :=
    hcf D.p D.F D.L (enlargedSet D) (fun q hq => (hS D).2.1 q hq)
  have hfinχ := (hsupp χ).1
  have hne1 : ∀ q ∈ supportSet D.p D.L (enlargedSet D) χ, χ.1 (selTau D q) ≠ 1 :=
    (hrest (zetaL D) (selTau D) (hζ D)
      (fun q hq _ => (hT D q (fun h => hq ((hS D).2.1 q h))).1)).1 χ
  have hb : 1 < Real.log (Real.log H) := by
    obtain ⟨q, -, -, hw, -⟩ := exists_eligible hreq hτ hτr hfull (.inl ⟨0, by omega⟩) 0
    obtain ⟨q', -, -, hw', -⟩ := exists_eligible hreq hτ hτr hfull (posA m) 0
    exact one_lt_of_windows hm (lt_of_le_of_lt hw.1 hw.2) (lt_of_le_of_lt hw'.1 hw'.2)
  obtain ⟨a, b, hab⟩ := hform
  obtain ⟨x, hx⟩ := exists_isFirstEligibleAt hfinχ
    (fun i => by
      obtain ⟨q, h1, h2, h3, h4⟩ := exists_eligible hreq hτ hτr hfull (.inl i) 0
      exact ⟨q, h1, h2, h4, h3⟩)
    (by
      obtain ⟨q, h1, h2, h3, h4⟩ := exists_eligible hreq hτ hτr hfull (posA m) a
      obtain ⟨q', h1', h2', h3', h4'⟩ := exists_eligible hreq hτ hτr hfull (posB m) b
      exact ⟨q, q', h1, h1', h2, h2', h3, h3', by rw [h4, h4']; exact hab⟩)
  have hxs : ∀ s, x s ∈ supportSet D.p D.L (enlargedSet D) χ ∧ LargeSplitAt d m H (x s) ∧
      InWindowAt m H s (x s) := by
    obtain ⟨hp, hAB, -, -⟩ := hx
    rintro (i | ⟨_ | _ | j, hj⟩)
    · exact ⟨(hp i).1.1, (hp i).1.2.1, (hp i).1.2.2.2⟩
    · exact ⟨hAB.1, hAB.2.2.1, hAB.2.2.2.2.1⟩
    · exact ⟨hAB.2.1, hAB.2.2.2.1, hAB.2.2.2.2.2.1⟩
    · omega
  have hxN : ∀ s, x s ∉ enlargedSet D ∧ Ideal.absNorm (x s).asIdeal ≡ 1 [MOD D.p] :=
    fun s => ⟨(hxs s).1.1, ((hsupp χ).2 _ (hxs s).1).2⟩
  have hxinj : Function.Injective x := by
    intro s s' e
    have h1 := (hxs s).2.2
    have h2 := (hxs s').2.2
    rw [e] at h1
    exact window_disjoint hb h1 h2
  have hfin : (supportSet D.p D.L (enlargedSet D) χ \ Set.range x).Finite :=
    hfinχ.subset Set.sdiff_subset
  set fr := shapeOf d m H R χ x hfin with hfr
  have hγ : ∀ s, fr.γ s = Multiplicative.toAdd (χ.1 (selTau D (x s))) := fun s => by
    unfold Shape.γ
    rw [shapeOf_record]
    rfl
  have hbase := baseOf_spec hsec χ hxN
  have hsecx := fun s => hsec (x s) (hxN s).1 (hxN s).2 1 rfl
  have hτx : ∀ s, selTau D (x s) ∈ inertiaAt D (x s) := fun s =>
    (hT D _ (fun h => (hxN s).1 ((hS D).2.1 _ h))).1.1
  have hbaseI : ∀ q, q ∉ Set.range x → ∀ g ∈ inertiaAt D q, q ∉ enlargedSet D →
      (baseOf d χ x).1 g = χ.1 g := by
    intro q hq g hg hqS
    apply Multiplicative.toAdd.injective
    rw [hbase, Finset.sum_eq_zero fun s _ => by
      rw [(hsecx s).2.2.2.1 q hqS (fun e => hq ⟨s, e.symm⟩) g hg, mul_zero], sub_zero]
  have hbaseX : ∀ s, ∀ g ∈ inertiaAt D (x s), (baseOf d χ x).1 g = 1 := by
    intro s
    have h0 : Multiplicative.toAdd ((baseOf d χ x).1 (selTau D (x s))) = 0 := by
      rw [hbase, Finset.sum_eq_single s]
      · rw [(hsecx s).2.2.1, mul_one, sub_self]
      · intro s' _ hs'
        rw [(hsecx s').2.2.2.1 (x s) (hxN s).1 (fun e => hs' (hxinj e).symm) _ (hτx s),
          mul_zero]
      · intro h
        exact absurd (Finset.mem_univ s) h
    intro g hg
    have := inertia_hom_vanish hT hζ (fun h => (hxN s).1 ((hS D).2.1 _ h))
      (fun g => Multiplicative.toAdd ((baseOf d χ x).1 g)) ((baseOf d χ x).2.comp _)
      (fun g h => by rw [map_mul, toAdd_mul]) h0 g hg
    exact toAdd_eq_zero.mp this
  have hadm : fr.IsAdmissible x := by
    refine ⟨fun s => ?_, fun s => ?_, ?_, ?_⟩
    · rw [shapeOf_record]
      refine ⟨(hxN s).1, (hxN s).2, (hxs s).2.1.1, rfl, fun i => ?_⟩
      exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩
    · rw [hγ]
      exact fun h0 => hne1 _ (hxs s).1 (toAdd_eq_zero.mp h0)
    · rintro (⟨w, hw⟩ | s) (⟨w', hw'⟩ | s') e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exfalso
        have := (Set.Finite.mem_toFinset hfin).mp hw
        exact this.2 ⟨s', e.symm⟩
      · exfalso
        have := (Set.Finite.mem_toFinset hfin).mp hw'
        exact this.2 ⟨s, e⟩
      · exact congrArg Sum.inr (hxinj e)
    · ext q
      change q ∈ supportSet D.p D.L (enlargedSet D) (baseOf d χ x) ↔ q ∈ (hfin.toFinset : Set _)
      rw [Set.Finite.coe_toFinset]
      constructor
      · rintro ⟨hqS, g, hg, hne⟩
        by_cases hq : q ∈ Set.range x
        · obtain ⟨s, rfl⟩ := hq
          exact absurd (hbaseX s g hg) hne
        · exact ⟨⟨hqS, g, hg, by rwa [← hbaseI q hq g hg hqS]⟩, hq⟩
      · rintro ⟨⟨hqS, g, hg, hne⟩, hq⟩
        exact ⟨hqS, g, hg, by rwa [hbaseI q hq g hg hqS]⟩
  have htw : fr.twistAt x = χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply Multiplicative.toAdd.injective
    rw [fr.twistAt_spec x hsec hxN g]
    change Multiplicative.toAdd ((baseOf d χ x).1 g) + _ = _
    rw [hbase]
    simp only [hγ]
    abel
  exact ⟨fr, x, rfl, rfl, hadm, htw, hx⟩

end B0199.Moment.Cube
