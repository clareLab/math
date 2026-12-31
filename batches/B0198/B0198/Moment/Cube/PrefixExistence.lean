module

public import B0198.Moment.Cube.MixedDifferences
public import B0198.Moment.Cube.FourierSums
public import B0198.Moment.Cube.TableData
public import B0198.Moment.Cube.LabelCount

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

section Division

variable {D : Datum} {T : Set (Space D.n)}

theorem residueMap_comp {j l m : ℕ} (hl : l ≤ j) (hm : m ≤ l) (x : Residue D T j) :
    residueMap D T l m (residueMap D T j l x) = residueMap D T j m x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T l m (residueMap D T j l (toResidue D T j y)) =
    residueMap D T j m (toResidue D T j y)
  rw [residueMap_mk hl, residueMap_mk hm, residueMap_mk (hm.trans hl)]

theorem mem_powerMultiples_of_residueMap {r j : ℕ} (hr : r ≤ j) {x : Residue D T j}
    (h : residueMap D T j r x = 0) : x ∈ powerMultiples (Residue D T j) r := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T j r (toResidue D T j u) = 0 at h
  rw [residueMap_mk hr, mem_scaled_iff] at h
  obtain ⟨w, hw, e⟩ := h
  refine (mem_powerMultiples_iff_mk _).mpr ⟨⟨w, hw⟩, ?_⟩
  change toResidue D T j u = _
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← e]

theorem divideResidue_pow_smul {r j : ℕ} (hr : r < j) (x : Residue D T j) :
    divideResidue r j (2 ^ r • x) = residueMap D T j 1 x := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : 2 ^ r • (QuotientAddGroup.mk u : Residue D T j) = toResidue D T j (2 ^ r • u) := by
    unfold toResidue
    rw [QuotientAddGroup.mk_nsmul]
  rw [e, divideResidue_mk hr]
  exact (residueMap_mk (by omega) u).symm

theorem divideResidue_sum {r j : ℕ} (hr : r < j) {ι : Type} (s : Finset ι)
    (x : ι → Residue D T j) (hx : ∀ i ∈ s, x i ∈ powerMultiples (Residue D T j) r) :
    divideResidue r j (∑ i ∈ s, x i) = ∑ i ∈ s, divideResidue r j (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact divideResidue_zero hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      divideResidue_add hr (hx i (Finset.mem_insert_self i s))
        (sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hx j (Finset.mem_insert_of_mem hj)]

end Division

section Fourier

variable {k : ℕ} {M : Type} [AddCommGroup M]

theorem fourierSum_const_zero (v : M) : fourierSum (k := k) (fun _ => v) 0 = 2 ^ k • v := by
  rw [fourierSum_const, ite_eq_left rfl, ← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]

theorem fourierSum_const_ne (v : M) {e : Fin k → ZMod 2} (he : e ≠ 0) :
    fourierSum (fun _ => v) e = 0 := by
  rw [fourierSum_const, ite_eq_right he, zero_smul]

theorem fourierSum_const_mem (v : M) (e : Fin k → ZMod 2) :
    fourierSum (fun _ => v) e ∈ powerMultiples M k := by
  by_cases he : e = 0
  · subst he
    rw [fourierSum_const_zero]
    exact mem_powerMultiples.mpr ⟨v, rfl⟩
  · rw [fourierSum_const_ne v he]
    exact zero_mem _

theorem two_pow_dvd_prod {ι : Type} [DecidableEq ι] (s : Finset ι) {i : ι} (hi : i ∈ s)
    (f : ι → ℤ) (h : ∀ j ∈ s, j ≠ i → 2 ∣ f j) : 2 ^ (s.card - 1) ∣ ∏ j ∈ s, f j := by
  rw [← Finset.mul_prod_erase s f hi, ← Finset.card_erase_of_mem hi, ← Finset.prod_const]
  exact Dvd.dvd.mul_left (Finset.prod_dvd_prod_of_dvd _ _ fun j hj =>
    h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)) _

theorem fourierSum_single_mem (hk : 1 ≤ k) (i : Fin k) (b : Bool) {x : M}
    (hx : x ∈ powerMultiples M 2) (e : Fin k → ZMod 2) :
    fourierSum (fun δ => if δ i = b then x else 0) e ∈ powerMultiples M (k + 1) := by
  let a : Fin k → Bool → ℤ := fun j β =>
    parity (if β then e j else 0) * if j = i then (if β = b then 1 else 0) else 1
  have e1 : fourierSum (fun δ => if δ i = b then x else 0) e =
      (∑ δ : Fin k → Bool, ∏ j, a j (δ j)) • x := by
    unfold fourierSum characterSign
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [a]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i)]
    split_ifs <;> simp
  have hdiv : (2 : ℤ) ^ (k - 1) ∣ ∏ j, (a j true + a j false) := by
    have h := two_pow_dvd_prod Finset.univ (Finset.mem_univ i) (fun j => a j true + a j false)
      fun j _ hji => by
        simp only [a, hji, ite_false, mul_one, ite_true]
        rcases zmod_two_cases (e j) with h1 | h1 <;> simp [h1, parity]
    rwa [Finset.card_univ, Fintype.card_fin] at h
  obtain ⟨y, rfl⟩ := mem_powerMultiples.mp hx
  obtain ⟨m, hm⟩ := hdiv
  rw [e1, sum_prod_bool a, hm]
  refine mem_powerMultiples.mpr ⟨m • y, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ (2 ^ (k + 1)) (m • y), ← Nat.cast_smul_eq_nsmul ℤ (2 ^ 2) y,
    smul_smul, smul_smul]
  congr 1
  push_cast
  rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
  ring

end Fourier

theorem isLocallyConstant_pi {X ι M : Type} [TopologicalSpace X] [Finite ι] (f : X → ι → M)
    (h : ∀ i, IsLocallyConstant fun x => f x i) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h' : ∀ i, ∀ᶠ y in nhds x, f y i = f x i := fun i =>
    (IsLocallyConstant.iff_eventually_eq _).mp (h i) x
  filter_upwards [Filter.eventually_all.mpr h'] with y hy
  exact funext hy

section Kernel

variable {D : Datum} {T : Set (Space D.n)}

def levelKernel (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T) (m : ℕ) : Subgroup Gal(D.L/D.F) where
  carrier := {g | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T m}
  one_mem' := by
    intro y _
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  mul_mem' := by
    intro g h hg hh y hy
    have h1 := scaled_stable hT g m (hh y hy)
    have h2 := hg y hy
    have e : D.ρ (g * h) y - y = D.ρ g (D.ρ h y - y) + (D.ρ g y - y) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]
      abel
    rw [e]
    exact add_mem h1 h2
  inv_mem' := by
    intro g hg y hy
    have h1 := hg _ (lat_stable hT g⁻¹ y hy)
    have e : D.ρ g⁻¹ y - y = -(D.ρ g (D.ρ g⁻¹ y) - D.ρ g⁻¹ y) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      abel
    rw [e]
    exact neg_mem h1

theorem scaled_eq_image_pow (hT : IsStableLattice D.ρ T) (m : ℕ) :
    (scaled D T m : Set (Space D.n)) = (fun x => ((2 : ℕ) : ℚ_[2]) ^ m • x) '' T := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    refine ⟨w, mem_of_mem_lat hT w hw, ?_⟩
    change ((2 : ℕ) : ℚ_[2]) ^ m • w = 2 ^ m • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  · rintro ⟨w, hw, rfl⟩
    refine AddSubgroup.mem_map.mpr ⟨w, AddSubgroup.subset_closure hw, ?_⟩
    change 2 ^ m • w = ((2 : ℕ) : ℚ_[2]) ^ m • w
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem isOpen_scaled_pow (hT : IsStableLattice D.ρ T) (m : ℕ) :
    IsOpen (scaled D T m : Set (Space D.n)) := by
  obtain ⟨M, hM⟩ := hT.1
  rw [scaled_eq_image_pow hT, hM]
  exact (B0198.RamifiedCharacters.open_lattice 2 D.n M).2.2 m

theorem isClosed_levelKernel (hT : IsStableLattice D.ρ T) (m : ℕ) :
    IsClosed (levelKernel hT.2 m : Set Gal(D.L/D.F)) := by
  have := residue_finite_all hT m
  choose y hy using fun x : Residue D T m => QuotientAddGroup.mk_surjective x
  let U : Set Gal(D.L/D.F) := ⋂ x, {g | D.ρ g (y x) - y x ∈ scaled D T m}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun x => ?_
    have hc : Continuous fun g : Gal(D.L/D.F) => D.ρ g (y x) - y x :=
      (D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    exact (isOpen_scaled_pow hT m).preimage hc
  have h1 : (1 : Gal(D.L/D.F)) ∈ U := by
    refine Set.mem_iInter.mpr fun x => ?_
    change D.ρ 1 (y x) - y x ∈ scaled D T m
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  have hsub : U ⊆ levelKernel hT.2 m := by
    intro g hg z hz
    have hs : -((y (toResidue D T m ⟨z, hz⟩) : Lat D T) : Space D.n) + z ∈ scaled D T m := by
      have h := (QuotientAddGroup.eq (s := (scaled D T m).addSubgroupOf (Lat D T))).mp
        (hy (toResidue D T m ⟨z, hz⟩))
      rw [AddSubgroup.mem_addSubgroupOf] at h
      exact h
    have hU' := Set.mem_iInter.mp hg (toResidue D T m ⟨z, hz⟩)
    set w : Space D.n := ((y (toResidue D T m ⟨z, hz⟩) : Lat D T) : Space D.n) with hw
    have e : D.ρ g z - z = (D.ρ g w - w) + (D.ρ g (-w + z) - (-w + z)) := by
      rw [map_add, map_neg]
      abel
    rw [e]
    exact add_mem hU' (sub_mem (scaled_stable hT.2 g m hs) hs)
  exact Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds h1) hsub))

theorem fixingSubgroup_fixedField_le {X : Set Gal(D.L/D.F)} {K : Subgroup Gal(D.L/D.F)}
    (hK : IsClosed (K : Set Gal(D.L/D.F))) (hX : X ⊆ K) :
    (IntermediateField.fixedField (Subgroup.closure X)).fixingSubgroup ≤ K := by
  have : IsGalois D.F D.L := {}
  have h1 : IntermediateField.fixedField K ≤ IntermediateField.fixedField (Subgroup.closure X) :=
    IntermediateField.fixedField_le ((Subgroup.closure_le K).mpr hX)
  exact (IntermediateField.fixingSubgroup_le h1).trans
    (InfiniteGalois.fixingSubgroup_fixedField ⟨K, hK⟩).le

theorem mem_fixingSubgroup_fixedField_closure {X : Set Gal(D.L/D.F)} {g : Gal(D.L/D.F)}
    (hg : g ∈ X) : g ∈ (IntermediateField.fixedField (Subgroup.closure X)).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).mp hx g (Subgroup.subset_closure hg)

end Kernel

section Values

variable {D : Datum}

theorem column_inertia (hS : IsEnlargedSet D (enlargedSet D)) (d : LowDatum D)
    {p : PrimeIdeal D.F} (hp : p ∉ enlargedSet D) {g : Gal(D.L/D.F)}
    (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) : d.column g = 0 := by
  have hc := column_isLowColumn d
  have h1 : d.column 1 = 0 := by
    have e := hc.2.1 1 1
    rw [one_mul, residueAction_one (lowLattice_stable d)] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have hτ : g ∈ (residualField D d.lattice).fixingSubgroup := by
    rw [fixingSubgroup_residualField (lowLattice_isStable d)]
    show ∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice 1
    intro y _
    obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
    rw [D.unram p (fun h => hp (hS.1 h)) _ hP hl _ hg, one_apply_eq_self, sub_self]
    exact zero_mem _
  have e := hc.2.2 1 _ hτ
  rw [one_mul] at e
  rw [e, h1]

theorem representative_decomposition (d : LowDatum D) (m : ℕ) (a : SquareClass D.F)
    {θ : Gal(D.L/D.F) → Residue D d.lattice m} (hθ : θ ∈ representatives d m a)
    (q : PrimeIdeal D.F) (hqS : q ∉ D.S) {τ : Gal(D.L/D.F)}
    (hτ : τ ∈ (primeAbove D.L q).inertia Gal(D.L/D.F))
    (hτχ : quadraticCharacter D.L a τ = -1) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q))
    (hgk : ∀ y ∈ Lat D d.lattice, D.ρ g y - y ∈ scaled D d.lattice (m + 1)) :
    θ g = if quadraticCharacter D.L a g = 1 then 0 else θ τ := by
  obtain ⟨u, -, hnew, hu, hθu⟩ := hθ.2.2 (.inl q)
  have h0 := hnew hqS
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨x, hx⟩ := h0
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hτd : τ ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hτ
  have hxτ : u.1 ⟨τ, hτd⟩ = _ := hx ⟨τ, hτd⟩
  have hxg : u.1 ⟨g, hg⟩ = _ := hx ⟨g, hg⟩
  have eτ : u.1 ⟨τ, hτd⟩ = -(2 • x) := by
    rw [hxτ]
    simp only [localTwist, twist, MonoidHom.comp_apply, Subgroup.coe_subtype, hτχ,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, LinearMap.smul_apply,
      D.unram q hqS _ hP hl τ hτ, one_apply_eq_self, neg_smul, one_smul, two_nsmul]
    abel
  obtain ⟨z, hz, ez⟩ := AddSubgroup.mem_map.mp (hgk _ (hu ⟨τ, hτd⟩))
  have key : D.ρ g x - x = -(2 ^ m • z) := by
    apply two_nsmul_cancel
    have e1 : (2 : ℕ) • (D.ρ g x - x) = -(D.ρ g (u.1 ⟨τ, hτd⟩) - u.1 ⟨τ, hτd⟩) := by
      rw [eτ, map_neg, map_nsmul, smul_sub]
      abel
    rw [e1, ← ez, nsmulAddMonoidHom_apply, smul_neg, smul_smul, ← pow_succ']
  have eθ : ∀ g' (h' : g' ∈ decomposition D.L (.inl q)),
      θ g' = toResidue D d.lattice m ⟨u.1 ⟨g', h'⟩, hu ⟨g', h'⟩⟩ := fun g' h' => hθu ⟨g', h'⟩
  rcases Int.units_eq_one_or (quadraticCharacter D.L a g) with h1 | h1
  · rw [ite_eq_left h1, eθ g hg, mem_scaled_iff]
    refine ⟨-z, neg_mem hz, ?_⟩
    show 2 ^ m • -z = u.1 ⟨g, hg⟩
    rw [hxg]
    simp only [localTwist, twist, MonoidHom.comp_apply, Subgroup.coe_subtype, h1,
      Units.val_one, Int.cast_one, one_smul]
    rw [key, smul_neg]
  · rw [ite_eq_right (by rw [h1]; decide), eθ g hg, eθ τ hτd, ← sub_eq_zero]
    unfold toResidue
    rw [← QuotientAddGroup.mk_sub]
    refine (mem_scaled_iff m _).mpr ⟨z, hz, ?_⟩
    show 2 ^ m • z = u.1 ⟨g, hg⟩ - u.1 ⟨τ, hτd⟩
    rw [eτ, hxg]
    simp only [localTwist, twist, MonoidHom.comp_apply, Subgroup.coe_subtype, h1,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, LinearMap.smul_apply, neg_smul,
      one_smul]
    rw [show 2 ^ m • z = -(D.ρ g x - x) by rw [key, neg_neg], two_nsmul]
    abel

end Values

section Cube

variable {D : Datum}

namespace CubeFrame

variable (fr : CubeFrame D)

def prefixCorner (t₀ t₁ : Fin fr.k → PrimeIdeal D.F) (A B : PrimeIdeal D.F)
    (δ : Fin fr.k → Bool) : ActiveTuple fr.k D.F :=
  (fun i => if δ i then t₁ i else t₀ i, A, B)

theorem exists_lift_representative {spec : Specification fr} {t : ActiveTuple fr.k D.F}
    (h : fr.Satisfies spec t) (hk : 2 ≤ fr.k) {ℓ : fr.StrictLabel (fr.k + 1)}
    (hℓ : ℓ ∈ spec.lifts) :
    ∃ c ∈ representatives fr.d (fr.k + 1) (fr.twistAt t), fr.strictLabel (fr.k + 1) t c = ℓ ∧
      (∀ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c g) = fr.d.column g) ∧
      ∀ i, residueMap D fr.d.lattice (fr.k + 1) 2 (c (selTau D.L (t.1 i))) =
        spec.column.2.2.1 i := by
  obtain ⟨-, -, c₂, -, hl₂, hcol, -, c₃, -, -, h32, hlift⟩ := h
  obtain ⟨c, hc, hl, h3⟩ := hlift ℓ hℓ
  have e2 : ∀ g, residueMap D fr.d.lattice (fr.k + 1) 2 (c g) = c₂ g := by
    intro g
    rw [← residueMap_comp (j := fr.k + 1) (l := 3) (m := 2) (by omega) (by norm_num), h3, h32]
  refine ⟨c, hc, hl, fun g => ?_, fun i => ?_⟩
  · rw [← residueMap_comp (j := fr.k + 1) (l := 2) (m := 1) (by omega) (by norm_num), e2,
      hcol]
  · rw [e2, ← hl₂]
    rfl

theorem quadraticCharacter_twistAt_inertia (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d)) (t : ActiveTuple fr.k D.F)
    (ht : fr.IsAdmissible t) (q : PrimeIdeal D.F) (hqS : q ∉ enlargedSet D)
    (hqi : q ∉ fr.inactive) (hq0 : ∀ i, q ≠ t.1 i) (hqA : q ≠ t.2.1) (hqB : q ≠ t.2.2)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F)) :
    quadraticCharacter D.L (fr.twistAt t) g = 1 := by
  have hq := odd_of_not_mem_enlargedSet hS hqS
  have zero : ∀ p, p ∉ enlargedSet D → q ≠ p → sectionScalar fr.d p 1 g = 0 :=
    fun p hp hqp => (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp)
      hp).2.2.2 q hqS hqp _ hg
  have hbase : quadraticBit D.L fr.base g = 0 := by
    rw [quadraticBit_eq_zero_iff]
    refine quadraticCharacter_inertia_of_even _ q hq ?_ hg
    by_contra hodd
    apply hqi
    have hmem : q ∈ oddSupport (enlargedSet D) fr.base := ⟨hqS, hodd⟩
    rw [ht.2.2.2.2] at hmem
    exact Finset.mem_coe.mp hmem
  rw [← quadraticBit_eq_zero_iff, fr.twistAt_spec hS hsec t ht, hbase,
    zero _ (not_mem_enlargedSet_of_mem_candidates ht.2.1) hqA,
    zero _ (not_mem_enlargedSet_of_mem_candidates ht.2.2.1) hqB,
    Finset.sum_eq_zero fun i _ =>
      zero _ (not_mem_enlargedSet_of_mem_candidates (ht.1 i)) (hq0 i)]
  simp

variable {fr} {t₀ t₁ : Fin fr.k → PrimeIdeal D.F} {A B : PrimeIdeal D.F}

theorem twistSign_corner (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ)) (δ : Fin fr.k → Bool)
    (g : Gal(D.L/D.F)) :
    ((quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)) g : ℤˣ) : ℤ) =
      ((quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g :
        ℤˣ) : ℤ) * characterSign δ fun i => twistDifference fr.d (t₀ i) (t₁ i) g := by
  have hterm : ∀ i, sectionScalar fr.d (if δ i then t₁ i else t₀ i) 1 g =
      sectionScalar fr.d (t₀ i) 1 g +
        if δ i then twistDifference fr.d (t₀ i) (t₁ i) g else 0 := by
    intro i
    unfold twistDifference
    cases δ i <;> simp
  have hb : quadraticBit D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)) g =
      quadraticBit D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g +
        ∑ i, (if δ i then twistDifference fr.d (t₀ i) (t₁ i) g else 0) := by
    rw [fr.twistAt_spec hS hsec _ (hadm δ), fr.twistAt_spec hS hsec _ (hadm _)]
    simp only [prefixCorner, hterm, Finset.sum_add_distrib, Bool.false_eq_true, ↓reduceIte]
    ring
  rw [quadraticCharacter_coe, quadraticCharacter_coe]
  change parity _ = parity _ * _
  rw [hb, parity_add, parity_sum]
  rfl

theorem position_eq_of_primeAt (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hne : ∀ i, t₀ i ≠ t₁ i) (i : Fin fr.k) (b : Bool) (δ : Fin fr.k → Bool)
    (P : Position fr)
    (hP : fr.primeAt (fr.prefixCorner t₀ t₁ A B δ) P = if b then t₁ i else t₀ i) :
    P = .inr (.inl i) ∧ δ i = b := by
  have h1 : fr.primeAt (fr.prefixCorner t₀ t₁ A B (Function.update δ i b)) (.inr (.inl i)) =
      if b then t₁ i else t₀ i := by
    simp only [primeAt, prefixCorner, Function.update_self]
  have hsame : ∀ P', P' ≠ .inr (.inl i) →
      fr.primeAt (fr.prefixCorner t₀ t₁ A B (Function.update δ i b)) P' =
        fr.primeAt (fr.prefixCorner t₀ t₁ A B δ) P' := by
    rintro (p | j | b') hP'
    · rfl
    · have hji : j ≠ i := fun e => hP' (by rw [e])
      simp only [primeAt, prefixCorner, Function.update_of_ne hji]
    · cases b' <;> rfl
  by_cases hPi : P = .inr (.inl i)
  · subst hPi
    refine ⟨rfl, ?_⟩
    change (if δ i then t₁ i else t₀ i) = if b then t₁ i else t₀ i at hP
    cases hδ : δ i <;> cases b <;> rw [hδ] at hP <;>
      first | exact (hne i hP).elim | exact (hne i hP.symm).elim
  · exact absurd ((hadm (Function.update δ i b)).2.2.2.1 (by rw [hsame P hPi, hP, h1])) hPi

variable {c : (Fin fr.k → Bool) → Gal(D.L/D.F) → Residue D fr.d.lattice (fr.k + 1)}
  {ℓ : fr.StrictLabel (fr.k + 1)}

theorem value_separating
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    {g : Gal(D.L/D.F)} (hg : g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
    (δ : Fin fr.k → Bool) : c δ g = ℓ.1 ⟨g, hg⟩ :=
  congrFun (congrArg Prod.fst (hℓ δ)) ⟨g, hg⟩

theorem value_prefix (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ)) (hne : ∀ i, t₀ i ≠ t₁ i)
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (i : Fin fr.k) (b : Bool) (δ : Fin fr.k → Bool) :
    c δ (selTau D.L (if b then t₁ i else t₀ i)) = if δ i = b then ℓ.2.2.1 i else 0 := by
  by_cases h : δ i = b
  · rw [ite_eq_left h]
    have e : (fr.prefixCorner t₀ t₁ A B δ).1 i = if b then t₁ i else t₀ i := by
      rw [← h]
      rfl
    rw [← e]
    exact congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.1) (hℓ δ)) i
  · rw [ite_eq_right h]
    have hqS : (if b then t₁ i else t₀ i) ∉ enlargedSet D := ((hadm fun _ => b).1 i).1
    have hno : ∀ P, fr.primeAt (fr.prefixCorner t₀ t₁ A B δ) P ≠ if b then t₁ i else t₀ i :=
      fun P hP => h (position_eq_of_primeAt hadm hne i b δ P hP).2
    have hq2 := odd_of_not_mem_enlargedSet hS hqS
    have hbit := fr.quadraticBit_twistAt_of_forall_ne hS hsec (hadm δ) hqS hno
    exact representative_inertia_eq_zero fr.d _ _ (hc δ) _ (fun h' => hqS (hS.1 h'))
      (selTau_spec (L := D.L) _ hq2).1 ((quadraticBit_eq_zero_iff _ _).mp hbit)

theorem value_endpoint (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (b : Bool) {q : PrimeIdeal D.F} (hq : q = if b then B else A) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q))
    (hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1))
    (hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0) (δ : Fin fr.k → Bool) :
    c δ g = if quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g =
      1 then 0 else labelAt fr ℓ (.inr b) := by
  have hP : positionPrime (fr.prefixCorner t₀ t₁ A B δ) (.inr b) = q := by
    rw [hq]
    cases b <;> rfl
  have hqS : q ∉ enlargedSet D := by
    have := fr.primeAt_not_mem (hadm δ) (.inr (.inr b))
    rwa [fr.primeAt_inr, hP] at this
  have hq2 := odd_of_not_mem_enlargedSet hS hqS
  have hbit := fr.quadraticBit_twistAt_primeAt hS hsec (hadm δ) (.inr (.inr b))
  rw [fr.primeAt_inr, hP] at hbit
  have hτχ : quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ))
      (selTau D.L q) = -1 := by
    rcases Int.units_eq_one_or (quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ))
      (selTau D.L q)) with h | h
    · rw [(quadraticBit_eq_zero_iff _ _).mpr h] at hbit
      exact absurd hbit zero_ne_one
    · exact h
  have hsign : quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)) g =
      quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g := by
    apply Units.ext
    rw [twistSign_corner hS hsec hadm δ g]
    have h0 : (fun i => twistDifference fr.d (t₀ i) (t₁ i) g) = fun _ => 0 := funext hη
    rw [h0]
    simp [characterSign, parity]
  rw [representative_decomposition fr.d (fr.k + 1) _ (hc δ) q (fun h => hqS (hS.1 h))
    (selTau_spec (L := D.L) q hq2).1 hτχ hg hgk, hsign, ← hP, fr.strictLabel_position (hℓ δ)]

theorem endpoint_column (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (hcol : ∀ δ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c δ g) = fr.d.column g)
    (b : Bool) {q : PrimeIdeal D.F} (hq : q = if b then B else A) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q))
    (hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1))
    (hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0) :
    residueMap D fr.d.lattice (fr.k + 1) 1 (c (fun _ => false) g) = 0 := by
  rw [value_endpoint hS hsec hadm hc hℓ b hq hg hgk hη]
  split_ifs
  · exact residueMap_zero (by omega)
  · have hP : positionPrime (fr.prefixCorner t₀ t₁ A B fun _ => false) (.inr b) = q := by
      rw [hq]
      cases b <;> rfl
    have hqS : q ∉ enlargedSet D := by
      have := fr.primeAt_not_mem (hadm fun _ => false) (.inr (.inr b))
      rwa [fr.primeAt_inr, hP] at this
    rw [← fr.strictLabel_position (hℓ _) (.inr b), hcol, hP, column_selTau hS fr.d hqS]

theorem value_inertia (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (q : PrimeIdeal D.F) (hqS : q ∉ enlargedSet D) (hq : ∀ i, q ≠ t₀ i ∧ q ≠ t₁ i)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F))
    (δ : Fin fr.k → Bool) : c δ g = c (fun _ => false) g := by
  have hgd : g ∈ decomposition D.L (.inl q) := Ideal.inertia_le_stabilizer _ hg
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  have hρ : D.ρ g = 1 := D.unram q (fun h => hqS (hS.1 h)) _ hP hl g hg
  have hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1) := by
    intro y _
    rw [hρ, one_apply_eq_self, sub_self]
    exact zero_mem _
  have hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0 := by
    intro i
    have h0 : ∀ p, p ∉ enlargedSet D → q ≠ p → sectionScalar fr.d p 1 g = 0 :=
      fun p hp hqp => (sectionScalar_spec fr.d hsec p (odd_of_not_mem_enlargedSet hS hp)
        hp).2.2.2 q hqS hqp g hg
    unfold twistDifference
    rw [h0 (t₁ i) ((hadm fun _ => true).1 i).1 (hq i).2,
      h0 (t₀ i) ((hadm fun _ => false).1 i).1 (hq i).1, sub_self]
  by_cases hqI : q ∈ fr.inactive
  · have key : ∀ δ, c δ g = ℓ.2.1 (.inl q) ⟨g, hgd⟩ := by
      intro δ
      have h := congrFun (congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.1)
        (hℓ δ)) (.inl q)) ⟨g, hgd⟩
      simp only [CubeFrame.strictLabel] at h
      split_ifs at h with hcond
      · exact h
      · exact absurd (Or.inr ⟨q, hqI, rfl⟩) hcond
    rw [key, key]
  by_cases hqA : q = A
  · have h := value_endpoint hS hsec hadm hc hℓ false (q := q) hqA hgd hgk hη
    rw [h δ, h (fun _ => false)]
  by_cases hqB : q = B
  · have h := value_endpoint hS hsec hadm hc hℓ true (q := q) hqB hgd hgk hη
    rw [h δ, h (fun _ => false)]
  have hχ : ∀ δ, quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)) g = 1 :=
    fun δ => fr.quadraticCharacter_twistAt_inertia hS hsec _ (hadm δ) q hqS hqI
      (fun i => by
        show q ≠ if δ i then t₁ i else t₀ i
        split_ifs
        exacts [(hq i).2, (hq i).1]) hqA hqB hg
  rw [representative_inertia_eq_zero fr.d _ _ (hc δ) q (fun h => hqS (hS.1 h)) hg (hχ δ),
    representative_inertia_eq_zero fr.d _ _ (hc _) q (fun h => hqS (hS.1 h)) hg (hχ _)]

theorem fourierSum_mul (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (g h : Gal(D.L/D.F)) (e : Fin fr.k → ZMod 2) :
    fourierSum (fun δ => c δ (g * h)) e = fourierSum (fun δ => c δ g) e +
      ((quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g :
        ℤˣ) : ℤ) • residueHom (lowLattice_stable fr.d) (fr.k + 1) g
          (fourierSum (fun δ => c δ h) (e + fun i => twistDifference fr.d (t₀ i) (t₁ i) g)) := by
  have e1 : (fun δ => c δ (g * h)) = fun δ => c δ g +
      ((quadraticCharacter D.L (fr.twistAt (fr.prefixCorner t₀ t₁ A B fun _ => false)) g :
        ℤˣ) : ℤ) • (characterSign δ (fun i => twistDifference fr.d (t₀ i) (t₁ i) g) •
          residueHom (lowLattice_stable fr.d) (fr.k + 1) g (c δ h)) := by
    funext δ
    rw [(hc δ).2.1 g h, twistedAction, twistSign_corner hS hsec hadm δ g, mul_smul,
      residueHom_apply]
  rw [e1, fourierSum_add, fourierSum_zsmul, fourierSum_sign, fourierSum_map]

theorem divide_crossed (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    {r : ℕ} (hr : r < fr.k + 1)
    (hΦ : ∀ g e, fourierSum (fun δ => c δ g) e ∈
      powerMultiples (Residue D fr.d.lattice (fr.k + 1)) r)
    (g h : Gal(D.L/D.F)) (e : Fin fr.k → ZMod 2) :
    divideResidue r (fr.k + 1) (fourierSum (fun δ => c δ (g * h)) e) =
      divideResidue r (fr.k + 1) (fourierSum (fun δ => c δ g) e) +
        residueAction D fr.d.lattice 1 g (divideResidue r (fr.k + 1)
          (fourierSum (fun δ => c δ h) (e + fun i => twistDifference fr.d (t₀ i) (t₁ i) g))) := by
  have hT := lowLattice_stable fr.d
  have hs : ∀ u : ℤˣ, (u : ℤ) = 1 ∨ (u : ℤ) = -1 := fun u => by
    rcases Int.units_eq_one_or u with h' | h' <;> simp [h']
  rw [fourierSum_mul hS hsec hadm hc g h e, divideResidue_add hr (hΦ g e)
      (zsmul_mem (residueHom_mem_powerMultiples hT g (hΦ h _)) _), residueHom_apply,
    divideResidue_action hT hr _ (hs _) g (hΦ h _)]

theorem divide_fourierSum_of_const {g : Gal(D.L/D.F)}
    (h : ∀ δ, c δ g = c (fun _ => false) g) (e : Fin fr.k → ZMod 2) :
    divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) =
      if e = 0 then residueMap D fr.d.lattice (fr.k + 1) 1 (c (fun _ => false) g) else 0 := by
  rw [show (fun δ => c δ g) = fun _ => c (fun _ => false) g from funext h]
  by_cases he : e = 0
  · subst he
    rw [ite_eq_left rfl, fourierSum_const_zero, divideResidue_pow_smul (by omega)]
  · rw [ite_eq_right he, fourierSum_const_ne _ he, divideResidue_zero (by omega)]

theorem isLocallyConstant_fourierSum
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (e : Fin fr.k → ZMod 2) : IsLocallyConstant fun g => fourierSum (fun δ => c δ g) e := by
  unfold fourierSum
  exact isLocallyConstant_finset_sum _ _ fun δ _ =>
    (hc δ).1.comp (fun x => characterSign δ e • x)

theorem fourierSum_mem (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hne : ∀ i, t₀ i ≠ t₁ i)
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2) :
    ∀ r, r ≤ fr.k → ∀ g e, fourierSum (fun δ => c δ g) e ∈
      powerMultiples (Residue D fr.d.lattice (fr.k + 1)) r := by
  have hT := lowLattice_stable fr.d
  intro r
  induction r with
  | zero => exact fun _ _ _ => mem_powerMultiples_zero _
  | succ r ih =>
    intro hr
    have hΦ := ih (by omega)
    have key := eq_zero_of_crossed (M := Residue D fr.d.lattice 1)
      (fun x => residue_add_self x) (residueHom hT 1)
      (fun g i => twistDifference fr.d (t₀ i) (t₁ i) g)
      (fun g e => divideResidue r (fr.k + 1) (fourierSum (fun δ => c δ g) e))
      (fun g h e => divide_crossed hS hsec hadm hc (by omega) hΦ g h e)
      (fun z => IsLocallyConstant z ∧
        (∀ g ∈ tameGenerators D (fr.inactive : Set (PrimeIdeal D.F)), z g = 0) ∧
        ∀ g ∈ separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)), z g = 0) ?_ ?_
    · intro g e
      exact mem_succ_of_divideResidue (by omega) (hΦ g e) (congrFun (key g) e)
    · intro I
      refine ⟨?_, ?_, ?_⟩
      · unfold monomialCoefficient
        refine isLocallyConstant_finset_sum _ _ fun e _ => ?_
        by_cases hI : ∀ i ∈ I, e i = 1
        · simp only [ite_eq_left hI]
          exact (isLocallyConstant_fourierSum hc e).comp (divideResidue r (fr.k + 1))
        · simp only [ite_eq_right hI]
          exact IsLocallyConstant.const _
      · rintro g ⟨q, hqS, -, hq2, rfl⟩
        have hmem : ∀ e, fourierSum (fun δ => c δ (selTau D.L q)) e ∈
            powerMultiples (Residue D fr.d.lattice (fr.k + 1)) (r + 1) := by
          intro e
          by_cases hpre : ∃ (i : Fin fr.k) (b : Bool), q = if b then t₁ i else t₀ i
          · obtain ⟨i, b, rfl⟩ := hpre
            rw [show (fun δ => c δ (selTau D.L (if b then t₁ i else t₀ i))) =
              fun δ => if δ i = b then ℓ.2.2.1 i else 0 from
                funext (value_prefix hS hsec hadm hne hc hℓ i b)]
            exact powerMultiples_antitone (by omega) (fourierSum_single_mem hk i b (hlab i) e)
          · have hq : ∀ i, q ≠ t₀ i ∧ q ≠ t₁ i := fun i =>
              ⟨fun h => hpre ⟨i, false, h⟩, fun h => hpre ⟨i, true, h⟩⟩
            rw [show (fun δ => c δ (selTau D.L q)) =
              fun _ => c (fun _ => false) (selTau D.L q) from
                funext (value_inertia hS hsec hadm hc hℓ q hqS hq
                  (selTau_spec (L := D.L) q hq2).1)]
            exact powerMultiples_antitone (by omega) (fourierSum_const_mem _ e)
        have hzero : (fun e => divideResidue r (fr.k + 1)
            (fourierSum (fun δ => c δ (selTau D.L q)) e)) = 0 :=
          funext fun e => divideResidue_eq_zero (by omega) (hmem e)
        simp only [hzero]
        exact monomialCoefficient_zero I
      · intro g hg
        have hzero : (fun e => divideResidue r (fr.k + 1)
            (fourierSum (fun δ => c δ g) e)) = 0 := by
          funext e
          refine divideResidue_eq_zero (by omega) ?_
          rw [show (fun δ => c δ g) = fun _ => ℓ.1 ⟨g, hg⟩ from
            funext (value_separating hℓ hg)]
          exact powerMultiples_antitone (by omega) (fourierSum_const_mem _ e)
        simp only [hzero]
        exact monomialCoefficient_zero I
    · rintro z hz ⟨hl, ht, hE⟩ g
      rw [hsep.1 z hl (fun g h => hz g h) ht hE]
      rfl

theorem prefix_solution (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hsep : IsSeparating fr.d (fr.inactive : Set (PrimeIdeal D.F))
      ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))))
    (hk : 1 ≤ fr.k) (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hne : ∀ i, t₀ i ≠ t₁ i)
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (hcol : ∀ δ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c δ g) = fr.d.column g)
    (hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2) :
    PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i))
      (fun g e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e)) := by
  have hΦ := fourierSum_mem hS hsec hsep hk hadm hne hc hℓ hlab fr.k le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isLocallyConstant_pi _ fun e =>
      (isLocallyConstant_fourierSum hc e).comp (divideResidue fr.k (fr.k + 1))
  · intro g h
    funext e
    exact divide_crossed hS hsec hadm hc (by omega) hΦ g h e
  · intro g
    have h1 := divideResidue_sum (by omega : fr.k < fr.k + 1) Finset.univ
      (fourierSum fun δ => c δ g) fun e _ => hΦ g e
    rw [sum_fourierSum, divideResidue_pow_smul (by omega), hcol] at h1
    exact h1.symm
  · intro g hg e he
    show divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) = 0
    rw [show (fun δ => c δ g) = fun _ => ℓ.1 ⟨g, hg⟩ from funext (value_separating hℓ hg),
      fourierSum_const_ne _ he, divideResidue_zero (by omega)]
  · intro q hqS hq g hg
    funext e
    show divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) = 0
    rw [divide_fourierSum_of_const (value_inertia hS hsec hadm hc hℓ q hqS hq hg) e, hcol,
      column_inertia hS fr.d hqS hg, ite_self]
  · intro i
    have hf : ∀ b, (fun δ => c δ (selTau D.L (if b then t₁ i else t₀ i))) =
        fun δ => if δ i = b then ℓ.2.2.1 i else 0 := fun b =>
      funext (value_prefix hS hsec hadm hne hc hℓ i b)
    refine ⟨funext fun e => ?_, funext fun e => ?_⟩
    · show divideResidue fr.k (fr.k + 1)
        (fourierSum (fun δ => c δ (selTau D.L (if false then t₁ i else t₀ i))) e) = 0
      rw [hf false]
      exact divideResidue_eq_zero le_rfl (fourierSum_single_mem hk i false (hlab i) e)
    · show divideResidue fr.k (fr.k + 1)
        (fourierSum (fun δ => c δ (selTau D.L (if true then t₁ i else t₀ i))) e) = 0
      rw [hf true]
      exact divideResidue_eq_zero le_rfl (fourierSum_single_mem hk i true (hlab i) e)

theorem prefix_solution_endpoint (hS : IsEnlargedSet D (enlargedSet D))
    (hsec : IsSectionData fr.d (sectionData fr.d))
    (hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ))
    (hc : ∀ δ, c δ ∈ representatives fr.d (fr.k + 1) (fr.twistAt (fr.prefixCorner t₀ t₁ A B δ)))
    (hℓ : ∀ δ, fr.strictLabel (fr.k + 1) (fr.prefixCorner t₀ t₁ A B δ) (c δ) = ℓ)
    (hcol : ∀ δ g, residueMap D fr.d.lattice (fr.k + 1) 1 (c δ g) = fr.d.column g)
    (b : Bool) {q : PrimeIdeal D.F} (hq : q = if b then B else A) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl q))
    (hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1))
    (hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0) :
    (fun e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e)) = 0 := by
  funext e
  have hall : ∀ δ, c δ g = c (fun _ => false) g := fun δ => by
    rw [value_endpoint hS hsec hadm hc hℓ b hq hg hgk hη δ,
      value_endpoint hS hsec hadm hc hℓ b hq hg hgk hη]
  show divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) = 0
  rw [divide_fourierSum_of_const hall e, endpoint_column hS hsec hadm hc hℓ hcol b hq hg hgk hη,
    ite_self]

end CubeFrame

theorem prefixCocycleOfLifts_of (hTame : B0198.Moment.Local.TameGeneratorVanishing)
    (hbig : ∀ D : Datum, IsEnlargedSet D (enlargedSet D))
    (hsec : ∀ (D : Datum) (d : LowDatum D), IsSectionData d (sectionData d)) :
    PrefixCocycleOfLifts := by
  intro D fr spec t₀ t₁ A B hk hfirst hlifts hne hsat
  have hS := hbig D
  have hsd := hsec D fr.d
  have hsep := isSeparating_separatingSet hTame hS fr.d fr.inactive
  have hT := lowLattice_stable fr.d
  have hadm : ∀ δ, fr.IsAdmissible (fr.prefixCorner t₀ t₁ A B δ) := fun δ => (hsat δ).1
  obtain ⟨ℓ, hmem⟩ := List.exists_mem_of_ne_nil _ hlifts
  choose c hc hℓ hcol hlab2 using fun δ => fr.exists_lift_representative (hsat δ) (by omega) hmem
  have hlab : ∀ i, ℓ.2.2.1 i ∈ powerMultiples (Residue D fr.d.lattice (fr.k + 1)) 2 := by
    intro i
    apply mem_powerMultiples_of_residueMap (by omega)
    have h1 : residueMap D fr.d.lattice (fr.k + 1) 2 (c (fun _ => false) (selTau D.L (t₀ i))) =
        spec.column.2.2.1 i := hlab2 _ i
    have h2 : c (fun _ => false) (selTau D.L (t₀ i)) = ℓ.2.2.1 i :=
      congrFun (congrArg (fun ℓ : fr.StrictLabel (fr.k + 1) => ℓ.2.2.1) (hℓ fun _ => false)) i
    rw [← h2, h1]
    exact (hfirst.1 i).1.2.1
  have hsol := CubeFrame.prefix_solution hS hsd hsep (by omega) hadm hne hc hℓ hcol hlab
  have huniq : ∀ f, PrefixProblem fr.d ↑(separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F)))
      (fun i => (t₀ i, t₁ i)) (fun i => twistDifference fr.d (t₀ i) (t₁ i)) f →
      f = fun g e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e) :=
    fun f hf => prefix_cocycle_uniqueness D fr.d _ _ hsep _ _ f _ hf hsol
  refine ⟨⟨_, hsol, huniq⟩, fun f hf => ?_⟩
  rw [huniq f hf]
  have split : ∀ b : Bool, IsSplitIn (prefixField fr.d
      (fun i => twistDifference fr.d (t₀ i) (t₁ i))
      fun g e => divideResidue fr.k (fr.k + 1) (fourierSum (fun δ => c δ g) e))
      (if b then B else A) := by
    intro b g hg
    have hlev : IsSplitIn (levelField fr.d (fr.k + 1)) (if b then B else A) := by
      have hP : fr.PositionLargeSplit (.inr (.inr b)) := by
        cases b
        · exact hfirst.2.1.1
        · exact hfirst.2.1.2.1
      have h := ((fr.positionLargeSplit_iff (hadm fun _ => false) (.inr (.inr b))).mp hP).2
      cases b <;> exact h
    have hK : g ∈ levelKernel hT (fr.k + 1 + 5) := by
      refine fixingSubgroup_fixedField_le (isClosed_levelKernel (lowLattice_isStable fr.d) _) ?_
        (hlev g hg)
      intro g' hg'
      exact hg'.2.1
    have hη : ∀ i, twistDifference fr.d (t₀ i) (t₁ i) g = 0 := by
      intro i
      have htab : ∀ P Q, fr.lowTable (fr.primeAt (fr.prefixCorner t₀ t₁ A B fun _ => false) P)
          (fr.primeAt (fr.prefixCorner t₀ t₁ A B fun _ => false) Q) =
          fr.lowTable (fr.primeAt (fr.prefixCorner t₀ t₁ A B fun j => decide (j = i)) P)
            (fr.primeAt (fr.prefixCorner t₀ t₁ A B fun j => decide (j = i)) Q) :=
        fun P Q => ((hsat fun _ => false).2.1 P Q).trans
          ((hsat fun j => decide (j = i)).2.1 P Q).symm
      have h := fr.sectionScalar_eq_of_table htab (.inr (.inl i)) (.inr (.inr b))
        (.inl (if b then B else A)) (Or.inr (by cases b <;> rfl)) (Or.inr (by cases b <;> rfl))
        ⟨g, hg⟩
      have e1 : fr.primeAt (fr.prefixCorner t₀ t₁ A B fun j => decide (j = i)) (.inr (.inl i)) =
          t₁ i := by
        simp [CubeFrame.primeAt, CubeFrame.prefixCorner]
      rw [e1] at h
      exact sub_eq_zero.mpr h.symm
    have hgk : ∀ y ∈ Lat D fr.d.lattice, D.ρ g y - y ∈ scaled D fr.d.lattice (fr.k + 1 + 1) :=
      fun y hy => scaled_antitone (by omega) (hK y hy)
    refine mem_fixingSubgroup_fixedField_closure ?_
    refine ⟨?_, hη, CubeFrame.prefix_solution_endpoint hS hsd hadm hc hℓ hcol b rfl hg hgk hη⟩
    rw [fixingSubgroup_residualField (lowLattice_isStable fr.d)]
    exact fun y hy => scaled_antitone (by omega) (hK y hy)
  exact ⟨split false, split true⟩

end Cube

end B0198.Moment.Cube
