module

public import B0199.Moment.Arith.PrefixStructure
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField IntermediateField
open scoped Pointwise

theorem mem_fixingSubgroup_iSup {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
    (K : ι → IntermediateField F L) (g : Gal(L/F)) :
    g ∈ (⨆ i, K i).fixingSubgroup ↔ ∀ i, g ∈ (K i).fixingSubgroup := by
  constructor
  · intro hg i
    exact IntermediateField.fixingSubgroup_le (le_iSup K i) hg
  · intro hg
    have le : Subgroup.zpowers g ≤ (⨆ i, K i).fixingSubgroup := by
      rw [← IntermediateField.le_fixedField_iff_le_fixingSubgroup]
      apply iSup_le
      intro i
      rw [IntermediateField.le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le]
      exact hg i
    exact le (Subgroup.mem_zpowers g)

variable {D : Datum}

theorem stable_lattice (d : LowDatum D) : IsStableLatticeP D.p D.ρ D.Z d.lattice :=
  (lowLattices_spec D).1 _ d.1.1.2

theorem prefixActionP_zero (T : Set (SpaceP D.p D.n)) {t : ℕ}
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (g : Gal(D.L/D.F)) :
    prefixActionP D T η g 0 = 0 := by
  funext J
  simp [prefixActionP]

theorem prefixActionP_trivial (T : Set (SpaceP D.p D.n)) {t : ℕ}
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) {g : Gal(D.L/D.F)} (hg : g ∈ residualSubgroup D T)
    (hη : ∀ i, η i g = 0) (f : PrefixRingP D T t) : prefixActionP D T η g f = f := by
  have : Fact (1 < D.p) := ⟨(Fact.out : D.p.Prime).one_lt⟩
  funext J
  unfold prefixActionP
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset J)]
  · rw [Finset.prod_empty, ZMod.val_one, one_smul, Finset.sdiff_empty]
    exact hg.1 _
  · intro I _ hI
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    rw [Finset.prod_eq_zero hi (hη i), ZMod.val_zero, zero_smul]

theorem compositum_structure (d : LowDatum D) {t : ℕ} {ι : Type} [Fintype ι]
    (η : ι → Fin t → Gal(D.L/D.F) → ZMod D.p) (f : ι → Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hη : ∀ i j, IsLocallyConstant (η i j) ∧ ∀ g h, η i j (g * h) = η i j g + η i j h)
    (hf : ∀ i, IsLocallyConstant (f i) ∧
      ∀ g h, f i (g * h) = f i g + prefixActionP D d.lattice (η i) g (f i h)) :
    ∃ K : IntermediateField D.F D.L, FiniteDimensional D.F K ∧ IsGalois D.F K ∧
      residualField D d.lattice ≤ K ∧
      (∀ g, g ∈ K.fixingSubgroup ↔ g ∈ (residualField D d.lattice).fixingSubgroup ∧
        ∀ i, (∀ j, η i j g = 0) ∧ f i g = 0) ∧
      ∃ s ≤ Fintype.card ι * (t + 2 ^ t * D.n),
        Module.finrank D.F K = D.p ^ s * Module.finrank D.F (residualField D d.lattice) := by
  have hT := stable_lattice d
  have hp1 := (Fact.out : D.p.Prime).one_lt
  set K₀ := residualField D d.lattice with hK₀
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField D _ hT
  have : IsGalois D.F K₀ := isGalois_residualField hT
  have hK₀n : K₀.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K₀).mpr inferInstance
  have hη1 : ∀ i j, η i j 1 = 0 := fun i j => by
    have h := (hη i j).2 1 1
    rw [mul_one] at h
    exact eq_zero_of_eq_add_self h
  have hηinv : ∀ i j a, η i j a + η i j a⁻¹ = 0 := fun i j a => by
    rw [← (hη i j).2, mul_inv_cancel, hη1]
  obtain ⟨K₁, hK₀K₁, hfd₁, hgal₁, hfix₁, r₁, hr₁, hdeg₁⟩ :=
    kernel_field_pGroup D.p K₀ hK₀n (W := ι × Fin t → ZMod D.p)
      (fun w => by
        funext x
        rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply])
      (fun g x => η x.1 x.2 g)
      (isLocallyConstant_pi (fun x : ι × Fin t => η x.1 x.2) fun x => (hη x.1 x.2).1)
      (fun g _ h _ => funext fun x => (hη x.1 x.2).2 g h)
      (fun g _ hg a => funext fun x => by
        have hgi : η x.1 x.2 g = 0 := congrFun hg x
        show η x.1 x.2 (a * g * a⁻¹) = 0
        rw [(hη x.1 x.2).2, (hη x.1 x.2).2, hgi, add_zero, hηinv])
  have hgK₁ : ∀ g ∈ K₁.fixingSubgroup, g ∈ K₀.fixingSubgroup ∧ ∀ i j, η i j g = 0 :=
    fun g hg => ⟨((hfix₁ g).mp hg).1, fun i j => congrFun ((hfix₁ g).mp hg).2 (i, j)⟩
  have htriv : ∀ g ∈ K₁.fixingSubgroup, ∀ i x, prefixActionP D d.lattice (η i) g x = x :=
    fun g hg i x => prefixActionP_trivial _ (η i)
      (by rw [← fixingSubgroup_residualField hT]; exact (hgK₁ g hg).1) ((hgK₁ g hg).2 i) x
  have hnormal : K₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K₁).mpr hgal₁
  obtain ⟨hfinR, hcardR⟩ := residue_card_le hT
  obtain ⟨K₂, hK₁K₂, hfd₂, hgal₂, hfix₂, r₂, hr₂, hdeg₂⟩ :=
    kernel_field_pGroup D.p K₁ hnormal (W := ι → PrefixRingP D d.lattice t)
      (fun w => by
        funext i J
        rw [Pi.smul_apply, Pi.smul_apply]
        exact p_smul_residue D _ _)
      (fun g i => f i g) (isLocallyConstant_pi f fun i => (hf i).1)
      (fun g hg h _ => funext fun i => by
        show f i (g * h) = f i g + f i h
        rw [(hf i).2, htriv g hg])
      (fun g hg hc a => funext fun i => by
        have hfg : f i g = 0 := congrFun hc i
        have hc' : a * g * a⁻¹ ∈ K₁.fixingSubgroup := hnormal.conj_mem g hg a
        have h1 := (hf i).2 a g
        rw [hfg, prefixActionP_zero, add_zero] at h1
        have h2 := (hf i).2 (a * g * a⁻¹) a
        rw [htriv _ hc', show a * g * a⁻¹ * a = a * g by group, h1] at h2
        have h4 : f i a = f i a + f i (a * g * a⁻¹) := by rw [add_comm]; exact h2
        exact eq_zero_of_eq_add_self h4)
  refine ⟨K₂, hfd₂, hgal₂, hK₀K₁.trans hK₁K₂, fun g => ?_, r₁ + r₂, ?_, ?_⟩
  · rw [hfix₂, hfix₁]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun i => ⟨fun j => congrFun h2 (i, j), congrFun h3 i⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, funext fun x => (h2 x.1).1 x.2⟩, funext fun i => (h2 i).2⟩
  · have hc₁ : Nat.card (ι × Fin t → ZMod D.p) = D.p ^ (Fintype.card ι * t) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin]
    rw [hc₁] at hr₁
    have h1 : r₁ ≤ Fintype.card ι * t := (Nat.pow_le_pow_iff_right hp1).mp hr₁
    have hc₂ : Nat.card (ι → PrefixRingP D d.lattice t) ≤
        D.p ^ (Fintype.card ι * (2 ^ t * D.n)) := by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Finset (Fin t)),
        Fintype.card_finset, Fintype.card_fin, Nat.card_eq_fintype_card (α := ι)]
      calc (Nat.card (Residue D d.lattice 1) ^ 2 ^ t) ^ Fintype.card ι
          ≤ ((D.p ^ D.n) ^ 2 ^ t) ^ Fintype.card ι :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_left hcardR _) _
        _ = D.p ^ (Fintype.card ι * (2 ^ t * D.n)) := by
            rw [← pow_mul, ← pow_mul]
            ring_nf
    have h2 : r₂ ≤ Fintype.card ι * (2 ^ t * D.n) :=
      (Nat.pow_le_pow_iff_right hp1).mp (hr₂.trans hc₂)
    rw [Nat.mul_add]
    omega
  · rw [hdeg₂, hdeg₁, pow_add]
    ring

theorem mem_fixingSubgroup_prefixField (d : LowDatum D) {t : ℕ}
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hη : ∀ j, IsLocallyConstant (η j) ∧ ∀ g h, η j (g * h) = η j g + η j h)
    (hf : IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (g : Gal(D.L/D.F)) :
    g ∈ (prefixFieldP d η f).fixingSubgroup ↔
      g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ j, η j g = 0) ∧ f g = 0 := by
  obtain ⟨K, -, -, -, hK, -⟩ := compositum_structure d (ι := Unit) (fun _ => η) (fun _ => f)
    (fun _ => hη) (fun _ => hf)
  have hset : {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ j, η j g = 0) ∧
      f g = 0} = (K.fixingSubgroup : Set Gal(D.L/D.F)) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hK]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (h2 ()).1, (h2 ()).2⟩⟩
  have hKeq : prefixFieldP d η f = K := by
    show IntermediateField.fixedField (Subgroup.closure _) = K
    rw [hset, Subgroup.closure_eq]
    exact InfiniteGalois.fixedField_fixingSubgroup K
  rw [hKeq, hK]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (h2 ()).1, (h2 ()).2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩⟩

theorem iSup_prefixField_structure (d : LowDatum D) {t : ℕ} {ι : Type} [Fintype ι]
    [Nonempty ι] (η : ι → Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : ι → Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hη : ∀ i j, IsLocallyConstant (η i j) ∧ ∀ g h, η i j (g * h) = η i j g + η i j h)
    (hf : ∀ i, IsLocallyConstant (f i) ∧
      ∀ g h, f i (g * h) = f i g + prefixActionP D d.lattice (η i) g (f i h)) :
    let T : IntermediateField D.F D.L := ⨆ i, prefixFieldP d (η i) (f i)
    FiniteDimensional D.F T ∧ IsGalois D.F T ∧ residualField D d.lattice ≤ T ∧
      ∃ s ≤ Fintype.card ι * (t + 2 ^ t * D.n),
        Module.finrank D.F T = D.p ^ s * Module.finrank D.F (residualField D d.lattice) := by
  intro T
  obtain ⟨K, hfd, hgal, hK₀, hK, hdeg⟩ := compositum_structure d η f hη hf
  have hfix : T.fixingSubgroup = K.fixingSubgroup := by
    ext g
    show g ∈ (⨆ i, prefixFieldP d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup ↔ _
    rw [mem_fixingSubgroup_iSup, hK]
    simp only [mem_fixingSubgroup_prefixField d _ _ (hη _) (hf _)]
    constructor
    · intro h
      obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      exact ⟨(h i).1, fun j => ⟨(h j).2.1, (h j).2.2⟩⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨h1, (h2 i).1, (h2 i).2⟩
  have heq : T = K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup T, hfix,
      InfiniteGalois.fixedField_fixingSubgroup K]
  rw [heq]
  exact ⟨hfd, hgal, hK₀, hdeg⟩

theorem prefixField_unramified (d : LowDatum D) {t : ℕ} (E : Set Gal(D.L/D.F))
    (P : Fin t → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hηr : ∀ i (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ j, q ≠ (P j).1 ∧ q ≠ (P j).2) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i g = 0)
    (hf : PrefixProblemP d E P η f) (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D)
    (hqP : ∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) :
    (primeAbove D.L q).inertia Gal(D.L/D.F) ≤ (prefixFieldP d η f).fixingSubgroup := by
  intro g hg
  have hspec := enlargedSetSpec D
  have hqS : q ∉ D.S := fun h => hq (hspec.1 h)
  have hqp : (D.p : 𝓞 D.F) ∉ q.asIdeal := fun h => hq (hspec.2.1 q h)
  refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
    (Subgroup.subset_closure ?_)
  exact ⟨inertia_le_residualField (stable_lattice d) hqS hqp hg, fun i => hηr i q hq hqP g hg,
    hf.2.2.2.2.1 q hq hqP g hg⟩

open scoped Classical in
theorem inertia_le_iSup_prefixField (d : LowDatum D) {t : ℕ} {ι : Type}
    (E : ι → Set Gal(D.L/D.F)) (P : ι → Fin t → PrimeIdeal D.F × PrimeIdeal D.F)
    (η : ι → Fin t → Gal(D.L/D.F) → ZMod D.p) (f : ι → Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (R : Finset (PrimeIdeal D.F))
    (hηr : ∀ i j (q : PrimeIdeal D.F), q ∉ enlargedSet D → (∀ l, q ≠ (P i l).1 ∧ q ≠ (P i l).2) →
      ∀ g ∈ (primeAbove D.L q).inertia Gal(D.L/D.F), η i j g = 0)
    (hf : ∀ i, PrefixProblemP d (E i) (P i) (η i) (f i))
    (hR : ∀ i j, (P i j).1 ∈ R ∧ (P i j).2 ∈ R)
    (hT : (⨆ i, prefixFieldP d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup.Normal)
    (q : PrimeIdeal D.F) (hq : q ∉ enlargedSet D ∪ R) (Q : Ideal (𝓞 D.L)) (hQ : Q.IsPrime)
    (hl : Q.LiesOver q.asIdeal) :
    Q.inertia Gal(D.L/D.F) ≤ (⨆ i, prefixFieldP d (η i) (f i)).fixingSubgroup := by
  have hqS : q ∉ enlargedSet D := fun h => hq (Finset.mem_union_left _ h)
  have hqR : q ∉ R := fun h => hq (Finset.mem_union_right _ h)
  obtain ⟨hP, hPl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) q
  obtain ⟨a, ha⟩ := B0198.RamifiedCharacters.absolute_prime_conjugacy D.F D.L q
    (primeAbove D.L q) Q hP hPl hQ hl
  have hbase : (primeAbove D.L q).inertia Gal(D.L/D.F) ≤
      (⨆ i, prefixFieldP d (η i) (f i)).fixingSubgroup := by
    intro g hg
    rw [mem_fixingSubgroup_iSup]
    intro i
    exact prefixField_unramified d (E i) (P i) (η i) (f i) (hηr i) (hf i) q hqS
      (fun l => ⟨fun h => hqR (h ▸ (hR i l).1), fun h => hqR (h ▸ (hR i l).2)⟩) hg
  rw [← ha, Ideal.inertia_smul]
  rintro _ ⟨t, ht, rfl⟩
  exact hT.conj_mem t (hbase ht) a

end B0199.Moment.Arith
