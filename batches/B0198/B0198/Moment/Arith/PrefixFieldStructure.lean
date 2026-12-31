module

public import B0198.Moment.Arith.PrefixFieldDegrees

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment B0198.RamifiedCharacters

theorem eq_zero_of_eq_add_self {A : Type*} [AddCommGroup A] {x y : A} (h : x = x + y) :
    y = 0 := by
  calc y = (x + y) - x := by abel
    _ = x - x := by rw [← h]
    _ = 0 := sub_self x

variable {D : Datum}

theorem prefixAction_zero (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (g : Gal(D.L/D.F)) : prefixAction D d.lattice η g 0 = 0 := by
  have hT := isStableLattice_of_mem_lowLattices D d.1.2
  funext e
  show residueAction D d.lattice 1 g 0 = 0
  have h := residueAction_add hT 1 g 0 0
  rw [add_zero] at h
  exact eq_zero_of_eq_add_self h

theorem prefixAction_trivial (d : LowDatum D) {k : ℕ} (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D d.lattice).fixingSubgroup)
    (hgη : ∀ i, η i g = 0) (t : PrefixRing D d.lattice k) :
    prefixAction D d.lattice η g t = t := by
  have hT := isStableLattice_of_mem_lowLattices D d.1.2
  funext e
  show residueAction D d.lattice 1 g (t (e + fun i => η i g)) = t e
  rw [show (fun i => η i g) = 0 from funext hgη, add_zero,
    residueAction_eq_self_of_mem_residualField hT hg]

theorem prefixField_structure (d : LowDatum D) {k : ℕ} (E : Set Gal(D.L/D.F))
    (P : Fin k → PrimeIdeal D.F × PrimeIdeal D.F) (η : Fin k → Gal(D.L/D.F) → ZMod 2)
    (f : Gal(D.L/D.F) → PrefixRing D d.lattice k)
    (hη : ∀ i, IsLocallyConstant (η i) ∧ ∀ g h, η i (g * h) = η i g + η i h)
    (hf : PrefixProblem d E P η f) :
    FiniteDimensional D.F (prefixField d η f) ∧ IsGalois D.F (prefixField d η f) ∧
      residualField D d.lattice ≤ prefixField d η f ∧
      ∃ m ≤ k + 2 ^ k * D.n, Module.finrank D.F (prefixField d η f) =
        2 ^ m * Module.finrank D.F (residualField D d.lattice) := by
  have hT := isStableLattice_of_mem_lowLattices D d.1.2
  set K₀ := residualField D d.lattice with hK₀
  have : FiniteDimensional D.F K₀ := finiteDimensional_residualField D hT
  have : IsGalois D.F K₀ := isGalois_residualField hT
  have : NumberField K₀ := NumberField.of_module_finite D.F K₀
  let : TopologicalSpace (ZMod 2) := ⊥
  have : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have hη1 : ∀ i, η i 1 = 0 := fun i => by
    have h := (hη i).2 1 1
    rw [mul_one] at h
    exact eq_zero_of_eq_add_self h
  have hηinv : ∀ i a, η i a + η i a⁻¹ = 0 := fun i a => by
    rw [← (hη i).2, mul_inv_cancel, hη1]
  obtain ⟨K₁, hK₀K₁, hfd₁, hgal₁, hfix₁, r₁, hr₁, hdeg₁⟩ :=
    binary_kernel_field D.F D.L K₀ (B := Fin k) (fun g i => η i g)
      (continuous_pi fun i => (hη i).1.continuous)
      (fun g _ h _ => funext fun i => (hη i).2 g h)
      (fun g _ hg a => funext fun i => by
        have hgi : η i g = 0 := congrFun hg i
        show η i (a * g * a⁻¹) = 0
        rw [(hη i).2, (hη i).2, hgi, add_zero, hηinv])
  have : NumberField K₁ := NumberField.of_module_finite D.F K₁
  have hgK₁ : ∀ g ∈ K₁.fixingSubgroup, g ∈ K₀.fixingSubgroup ∧ ∀ i, η i g = 0 := fun g hg =>
    ⟨((hfix₁ g).mp hg).1, fun i => congrFun ((hfix₁ g).mp hg).2 i⟩
  have htriv : ∀ g ∈ K₁.fixingSubgroup, ∀ t, prefixAction D d.lattice η g t = t :=
    fun g hg t => prefixAction_trivial d η (hgK₁ g hg).1 (hgK₁ g hg).2 t
  have hnormal : K₁.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois K₁).mpr hgal₁
  obtain ⟨φ, hφ⟩ := exists_injective_residue_coordinates hT
  let ι : PrefixRing D d.lattice k →+ ((Fin k → ZMod 2) × Fin D.n → ZMod 2) :=
    AddMonoidHom.mk' (fun t x => φ (t x.1) x.2) fun t t' => by
      funext x
      simp only [Pi.add_apply, map_add]
  have hι : Function.Injective ι := by
    intro t t' h
    funext e
    apply hφ
    funext j
    exact congrFun h (e, j)
  have hι0 : ∀ t, ι t = 0 ↔ t = 0 := fun t =>
    ⟨fun h => hι (h.trans (map_zero ι).symm), fun h => by rw [h, map_zero]⟩
  obtain ⟨K₂, hK₁K₂, hfd₂, hgal₂, hfix₂, r₂, hr₂, hdeg₂⟩ :=
    binary_kernel_field D.F D.L K₁ (fun g => ι (f g)) (hf.1.comp ι).continuous
      (fun g hg h _ => by
        show ι (f (g * h)) = ι (f g) + ι (f h)
        rw [hf.2.1, htriv g hg, map_add])
      (fun g hg hc a => by
        have hfg : f g = 0 := (hι0 _).mp hc
        show ι (f (a * g * a⁻¹)) = 0
        have hc' : a * g * a⁻¹ ∈ K₁.fixingSubgroup := hnormal.conj_mem g hg a
        have h1 := hf.2.1 a g
        rw [hfg, prefixAction_zero, add_zero] at h1
        have h2 := hf.2.1 (a * g * a⁻¹) a
        rw [htriv _ hc', show a * g * a⁻¹ * a = a * g by group, h1] at h2
        have h3 : f (a * g * a⁻¹) = 0 := by
          have h4 : f a = f a + f (a * g * a⁻¹) := by rw [add_comm]; exact h2
          exact eq_zero_of_eq_add_self h4
        rw [h3, map_zero])
  have hset : {g : Gal(D.L/D.F) | g ∈ K₀.fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0} =
      (K₂.fixingSubgroup : Set Gal(D.L/D.F)) := by
    ext g
    rw [SetLike.mem_coe, hfix₂, hfix₁, hι0]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, funext h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun i => congrFun h2 i, h3⟩
  have hK : prefixField d η f = K₂ := by
    show IntermediateField.fixedField (Subgroup.closure
      {g : Gal(D.L/D.F) | g ∈ K₀.fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0}) = K₂
    rw [hset, Subgroup.closure_eq]
    exact InfiniteGalois.fixedField_fixingSubgroup K₂
  rw [hK]
  refine ⟨hfd₂, hgal₂, hK₀K₁.trans hK₁K₂, r₁ + r₂, ?_, ?_⟩
  · have h1 : r₁ ≤ k := by simpa using hr₁
    have h2 : r₂ ≤ 2 ^ k * D.n := by
      have hc : Nat.card ((Fin k → ZMod 2) × Fin D.n) = 2 ^ k * D.n := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
      rw [hc] at hr₂
      exact hr₂
    omega
  · rw [hdeg₂, hdeg₁, pow_add]
    ring

theorem prefixFieldStructure : PrefixFieldStructure := by
  intro D d k E P η f hη hηr hf
  obtain ⟨h1, h2, h3, h4⟩ := prefixField_structure d E P η f hη hf
  exact ⟨h1, h2, h3, h4, fun q hq hqP => prefixField_unramified d E P η f hηr hf q hq hqP⟩

end B0198.Moment.Arith
