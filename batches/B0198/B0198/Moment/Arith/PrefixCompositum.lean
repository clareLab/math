module

public import B0198.Moment.Arith.PrefixFieldStructure

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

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

theorem compositum_structure (d : LowDatum D) {k : ℕ} {ι : Type} [Fintype ι]
    (η : ι → Fin k → Gal(D.L/D.F) → ZMod 2) (f : ι → Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hη : ∀ i j, IsLocallyConstant (η i j) ∧ ∀ g h, η i j (g * h) = η i j g + η i j h)
    (hf : ∀ i, IsLocallyConstant (f i) ∧
      ∀ g h, f i (g * h) = f i g + prefixAction D d.lattice (η i) g (f i h)) :
    ∃ K : IntermediateField D.F D.L, FiniteDimensional D.F K ∧ IsGalois D.F K ∧
      residualField D d.lattice ≤ K ∧
      (∀ g, g ∈ K.fixingSubgroup ↔ g ∈ (residualField D d.lattice).fixingSubgroup ∧
        ∀ i, (∀ j, η i j g = 0) ∧ f i g = 0) ∧
      ∃ s ≤ Fintype.card ι * (k + 2 ^ k * D.n),
        Module.finrank D.F K = 2 ^ s * Module.finrank D.F (residualField D d.lattice) := by
  have hT := isStableLattice_of_mem_lowLattices D d.1.2
  set K₀ := residualField D d.lattice with hK₀
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField D hT
  have : IsGalois D.F K₀ := isGalois_residualField hT
  have : NumberField K₀ := NumberField.of_module_finite D.F K₀
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hη1 : ∀ i j, η i j 1 = 0 := fun i j => by
    have h := (hη i j).2 1 1
    rw [mul_one] at h
    exact eq_zero_of_eq_add_self h
  have hηinv : ∀ i j a, η i j a + η i j a⁻¹ = 0 := fun i j a => by
    rw [← (hη i j).2, mul_inv_cancel, hη1]
  obtain ⟨K₁, hK₀K₁, hfd₁, hgal₁, hfix₁, r₁, hr₁, hdeg₁⟩ :=
    binary_kernel_field D.F D.L K₀ (B := ι × Fin k) (fun g x => η x.1 x.2 g)
      (continuous_pi fun x => (hη x.1 x.2).1.continuous)
      (fun g _ h _ => funext fun x => (hη x.1 x.2).2 g h)
      (fun g _ hg a => funext fun x => by
        have hgi : η x.1 x.2 g = 0 := congrFun hg x
        show η x.1 x.2 (a * g * a⁻¹) = 0
        rw [(hη x.1 x.2).2, (hη x.1 x.2).2, hgi, add_zero, hηinv])
  have : NumberField K₁ := NumberField.of_module_finite D.F K₁
  have hgK₁ : ∀ g ∈ K₁.fixingSubgroup, g ∈ K₀.fixingSubgroup ∧ ∀ i j, η i j g = 0 :=
    fun g hg => ⟨((hfix₁ g).mp hg).1, fun i j => congrFun ((hfix₁ g).mp hg).2 (i, j)⟩
  have htriv : ∀ g ∈ K₁.fixingSubgroup, ∀ i t, prefixAction D d.lattice (η i) g t = t :=
    fun g hg i t => prefixAction_trivial d (η i) (hgK₁ g hg).1 ((hgK₁ g hg).2 i) t
  have hnormal : K₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K₁).mpr hgal₁
  obtain ⟨φ, hφ⟩ := exists_injective_residue_coordinates hT
  let e : PrefixRing D d.lattice k →+ ((Fin k → ZMod 2) × Fin D.n → ZMod 2) :=
    AddMonoidHom.mk' (fun t x => φ (t x.1) x.2) fun t t' => by
      funext x
      simp only [Pi.add_apply, map_add]
  have he : Function.Injective e := by
    intro t t' h
    funext x
    apply hφ
    funext j
    exact congrFun h (x, j)
  have he0 : ∀ t, e t = 0 ↔ t = 0 := fun t =>
    ⟨fun h => he (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩
  have hfi : ∀ g i, (fun x : ι × ((Fin k → ZMod 2) × Fin D.n) => e (f x.1 g) x.2) = 0 →
      f i g = 0 := fun g i hc => (he0 _).mp (funext fun y => congrFun hc (i, y))
  obtain ⟨K₂, hK₁K₂, hfd₂, hgal₂, hfix₂, r₂, hr₂, hdeg₂⟩ :=
    binary_kernel_field D.F D.L K₁ (B := ι × ((Fin k → ZMod 2) × Fin D.n))
      (fun g x => e (f x.1 g) x.2)
      (continuous_pi fun x => ((hf x.1).1.comp fun t => e t x.2).continuous)
      (fun g hg h _ => funext fun x => by
        show e (f x.1 (g * h)) x.2 = e (f x.1 g) x.2 + e (f x.1 h) x.2
        rw [(hf x.1).2, htriv g hg, map_add]
        rfl)
      (fun g hg hc a => funext fun x => by
        have hfg : f x.1 g = 0 := hfi g x.1 hc
        have hc' : a * g * a⁻¹ ∈ K₁.fixingSubgroup := hnormal.conj_mem g hg a
        have h1 := (hf x.1).2 a g
        rw [hfg, prefixAction_zero, add_zero] at h1
        have h2 := (hf x.1).2 (a * g * a⁻¹) a
        rw [htriv _ hc', show a * g * a⁻¹ * a = a * g by group, h1] at h2
        have h3 : f x.1 (a * g * a⁻¹) = 0 := by
          have h4 : f x.1 a = f x.1 a + f x.1 (a * g * a⁻¹) := by rw [add_comm]; exact h2
          exact eq_zero_of_eq_add_self h4
        show e (f x.1 (a * g * a⁻¹)) x.2 = 0
        rw [h3, map_zero]
        rfl)
  refine ⟨K₂, hfd₂, hgal₂, hK₀K₁.trans hK₁K₂, fun g => ?_, r₁ + r₂, ?_, ?_⟩
  · rw [hfix₂, hfix₁]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun i => ⟨fun j => congrFun h2 (i, j), hfi g i h3⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, funext fun x => (h2 x.1).1 x.2⟩, funext fun x => ?_⟩
      show e (f x.1 g) x.2 = 0
      rw [(h2 x.1).2, map_zero]
      rfl
  · have hc₁ : Nat.card (ι × Fin k) = Fintype.card ι * k := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    have hc₂ : Nat.card (ι × ((Fin k → ZMod 2) × Fin D.n)) = Fintype.card ι * (2 ^ k * D.n) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    rw [hc₁] at hr₁
    rw [hc₂] at hr₂
    rw [Nat.mul_add]
    omega
  · rw [hdeg₂, hdeg₁, pow_add]
    ring

theorem mem_fixingSubgroup_prefixField (d : LowDatum D) {k : ℕ}
    (η : Fin k → Gal(D.L/D.F) → ZMod 2) (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hη : ∀ j, IsLocallyConstant (η j) ∧ ∀ g h, η j (g * h) = η j g + η j h)
    (hf : IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + prefixAction D d.lattice η g (f h))
    (g : Gal(D.L/D.F)) :
    g ∈ (prefixField d η f).fixingSubgroup ↔
      g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ j, η j g = 0) ∧ f g = 0 := by
  obtain ⟨K, -, -, -, hK, -⟩ := compositum_structure d (ι := Unit) (fun _ => η) (fun _ => f)
    (fun _ => hη) (fun _ => hf)
  have hset : {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ j, η j g = 0) ∧
      f g = 0} = (K.fixingSubgroup : Set Gal(D.L/D.F)) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hK]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (h2 ()).1, (h2 ()).2⟩⟩
  have hKeq : prefixField d η f = K := by
    show IntermediateField.fixedField (Subgroup.closure _) = K
    rw [hset, Subgroup.closure_eq]
    exact InfiniteGalois.fixedField_fixingSubgroup K
  rw [hKeq, hK]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (h2 ()).1, (h2 ()).2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, fun _ => ⟨h2, h3⟩⟩⟩

theorem iSup_prefixField_structure (d : LowDatum D) {k : ℕ} {ι : Type} [Fintype ι]
    [Nonempty ι] (η : ι → Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : ι → Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hη : ∀ i j, IsLocallyConstant (η i j) ∧ ∀ g h, η i j (g * h) = η i j g + η i j h)
    (hf : ∀ i, IsLocallyConstant (f i) ∧
      ∀ g h, f i (g * h) = f i g + prefixAction D d.lattice (η i) g (f i h)) :
    let T : IntermediateField D.F D.L := ⨆ i, prefixField d (η i) (f i)
    FiniteDimensional D.F T ∧ IsGalois D.F T ∧ residualField D d.lattice ≤ T ∧
      (∀ g, g ∈ T.fixingSubgroup ↔ g ∈ (residualField D d.lattice).fixingSubgroup ∧
        ∀ i, (∀ j, η i j g = 0) ∧ f i g = 0) ∧
      ∃ s ≤ Fintype.card ι * (k + 2 ^ k * D.n),
        Module.finrank D.F T = 2 ^ s * Module.finrank D.F (residualField D d.lattice) := by
  intro T
  obtain ⟨K, hfd, hgal, hK₀, hK, hdeg⟩ := compositum_structure d η f hη hf
  have hfix : T.fixingSubgroup = K.fixingSubgroup := by
    ext g
    show g ∈ (⨆ i, prefixField d (η i) (f i) : IntermediateField D.F D.L).fixingSubgroup ↔ _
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
  exact ⟨hfd, hgal, hK₀, hK, hdeg⟩

end B0198.Moment.Arith
