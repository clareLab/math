module

public import B0198.Moment.Cube.ResidueAction
public import B0198.Moment.Cube.Defs

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum} {T : Set (Space D.n)}

theorem two_nsmul_cancel {v w : Space D.n} (h : 2 • v = 2 • w) : v = w := by
  have h' : (2 : ℚ_[2]) • v = (2 : ℚ_[2]) • w := by
    rw [two_smul, two_smul, ← two_nsmul, ← two_nsmul, h]
  exact smul_right_injective _ (two_ne_zero) h'

theorem doubling_le (k : ℕ) : (scaled D T k).addSubgroupOf (Lat D T) ≤
    ((scaled D T (k + 1)).addSubgroupOf (Lat D T)).comap (nsmulAddMonoidHom 2) := by
  intro y hy
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨w, hw, hwy⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨w, hw, ?_⟩
  simp only [nsmulAddMonoidHom_apply, AddSubgroup.coe_nsmul] at hwy ⊢
  rw [pow_succ', mul_smul, hwy]

def doubling (k : ℕ) : Residue D T k →+ Residue D T (k + 1) :=
  QuotientAddGroup.map _ _ (nsmulAddMonoidHom 2) (doubling_le k)

theorem doubling_mk (k : ℕ) (y : Lat D T) :
    doubling k (toResidue D T k y) = toResidue D T (k + 1) (2 • y) := rfl

theorem mem_scaled_iff (k : ℕ) (y : Lat D T) :
    toResidue D T k y = 0 ↔ ∃ w ∈ Lat D T, 2 ^ k • w = (y : Space D.n) := by
  unfold toResidue
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := AddSubgroup.mem_map.mp h
    exact ⟨w, hw, e⟩
  · rintro ⟨w, hw, e⟩
    exact AddSubgroup.mem_map.mpr ⟨w, hw, e⟩

theorem doubling_injective (k : ℕ) : Function.Injective (doubling (D := D) (T := T) k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change doubling k (toResidue D T k y) = 0 at hx
  rw [doubling_mk, mem_scaled_iff] at hx
  obtain ⟨w, hw, e⟩ := hx
  change toResidue D T k y = 0
  rw [mem_scaled_iff]
  refine ⟨w, hw, two_nsmul_cancel ?_⟩
  rw [AddSubgroup.coe_nsmul] at e
  rw [← e, ← mul_smul, ← pow_succ']

theorem reduction_le (k : ℕ) : (scaled D T (k + 1)).addSubgroupOf (Lat D T) ≤
    ((scaled D T 1).addSubgroupOf (Lat D T)).comap (AddMonoidHom.id _) := by
  intro y hy
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
  rw [AddSubgroup.mem_addSubgroupOf] at hy
  obtain ⟨w, hw, hwy⟩ := AddSubgroup.mem_map.mp hy
  refine AddSubgroup.mem_map.mpr ⟨2 ^ k • w, AddSubgroup.nsmul_mem _ hw _, ?_⟩
  simp only [nsmulAddMonoidHom_apply, AddMonoidHom.id_apply] at hwy ⊢
  rw [← hwy, pow_one, ← mul_smul, ← pow_succ']

def reduction (k : ℕ) : Residue D T (k + 1) →+ Residue D T 1 :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (reduction_le k)

theorem reduction_mk (k : ℕ) (y : Lat D T) :
    reduction k (toResidue D T (k + 1) y) = toResidue D T 1 y := rfl

theorem exists_doubling_of_reduction (k : ℕ) (x : Residue D T (k + 1))
    (hx : reduction k x = 0) : ∃ y, doubling k y = x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change reduction k (toResidue D T (k + 1) z) = 0 at hx
  rw [reduction_mk, mem_scaled_iff] at hx
  obtain ⟨w, hw, e⟩ := hx
  refine ⟨toResidue D T k ⟨w, hw⟩, ?_⟩
  rw [doubling_mk]
  change _ = toResidue D T (k + 1) z
  congr 1
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul, ← e, pow_one]

theorem neg_eq_self_one (x : Residue D T 1) : -x = x :=
  neg_eq_of_add_eq_zero_left (residue_add_self x)

theorem units_smul_one (u : ℤˣ) (x : Residue D T 1) : ((u : ℤ)) • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [neg_eq_self_one]

variable (hT : ∀ g, ∀ x ∈ T, D.ρ g x ∈ T)
include hT

theorem doubling_residueAction (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    doubling k (residueAction D T k g x) = residueAction D T (k + 1) g (doubling k x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change doubling k (residueAction D T k g (toResidue D T k y)) =
    residueAction D T (k + 1) g (doubling k (toResidue D T k y))
  rw [residueAction_mk hT, doubling_mk, doubling_mk, residueAction_mk hT, map_nsmul]

theorem doubling_twistedAction (k : ℕ) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x : Residue D T k) :
    doubling k (twistedAction D T k a g x) = twistedAction D T (k + 1) a g (doubling k x) := by
  unfold twistedAction
  rw [map_zsmul, doubling_residueAction hT]

theorem reduction_residueAction (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D T (k + 1)) :
    reduction k (residueAction D T (k + 1) g x) = residueAction D T 1 g (reduction k x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change reduction k (residueAction D T (k + 1) g (toResidue D T (k + 1) y)) =
    residueAction D T 1 g (reduction k (toResidue D T (k + 1) y))
  rw [residueAction_mk hT, reduction_mk, reduction_mk, residueAction_mk hT]

theorem reduction_twistedAction (k : ℕ) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x : Residue D T (k + 1)) :
    reduction k (twistedAction D T (k + 1) a g x) = residueAction D T 1 g (reduction k x) := by
  unfold twistedAction
  rw [map_zsmul, reduction_residueAction hT, units_smul_one]

omit hT in
theorem twistedAction_one (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T 1) :
    twistedAction D T 1 a g x = residueAction D T 1 g x := by
  unfold twistedAction
  rw [units_smul_one]

theorem twistedAction_sub (k : ℕ) (a : SquareClass D.F) (g : Gal(D.L/D.F))
    (x y : Residue D T k) :
    twistedAction D T k a g (x - y) = twistedAction D T k a g x - twistedAction D T k a g y := by
  unfold twistedAction
  rw [← residueHom_apply hT k g (x - y), map_sub, residueHom_apply, residueHom_apply, zsmul_sub]

omit hT in
theorem isLocallyConstant_of_injective {X A B : Type} [TopologicalSpace X] [Nonempty A]
    {f : X → B} {g : X → A} (hf : IsLocallyConstant f) (e : A → B) (he : Function.Injective e)
    (hfg : ∀ x, e (g x) = f x) : IsLocallyConstant g := by
  have : g = Function.invFun e ∘ f := by
    funext x
    rw [Function.comp_apply, ← hfg x, Function.leftInverse_invFun he (g x)]
  rw [this]
  exact hf.comp _

end B0198.Moment.Cube

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

variable {D : Datum}

theorem eq_zero_of_isSeparating_one {d : LowDatum D} {Z : Set (PrimeIdeal D.F)}
    {E : Set Gal(D.L/D.F)} (hE : IsSeparating d Z E) (a : SquareClass D.F)
    (δ : Gal(D.L/D.F) → Residue D d.lattice 1) (hδ : IsLocallyConstant δ)
    (hc : ∀ g h, δ (g * h) = δ g + twistedAction D d.lattice 1 a g (δ h))
    (ht : ∀ g ∈ tameGenerators D Z, δ g = 0) (he : ∀ g ∈ E, δ g = 0) : δ = 0 :=
  hE.1 δ hδ (fun g h => by rw [hc, twistedAction_one]) ht he

theorem eq_zero_of_isSeparating {d : LowDatum D} {Z : Set (PrimeIdeal D.F)}
    {E : Set Gal(D.L/D.F)} (hE : IsSeparating d Z E) (a : SquareClass D.F) :
    ∀ (k : ℕ) (δ : Gal(D.L/D.F) → Residue D d.lattice (k + 1)), IsLocallyConstant δ →
      (∀ g h, δ (g * h) = δ g + twistedAction D d.lattice (k + 1) a g (δ h)) →
      (∀ g ∈ tameGenerators D Z, δ g = 0) → (∀ g ∈ E, δ g = 0) → δ = 0 := by
  have hT := lowLattice_stable d
  intro k
  induction k with
  | zero => exact eq_zero_of_isSeparating_one hE a
  | succ k ih =>
    intro δ hδ hc ht he
    have hr : (fun g => reduction (k + 1) (δ g)) = 0 := by
      refine eq_zero_of_isSeparating_one hE a _ (hδ.comp fun x => reduction (k + 1) x) ?_ ?_ ?_
      · intro g h
        rw [hc, map_add, reduction_twistedAction hT, twistedAction_one]
      · intro g hg
        simp [ht g hg]
      · intro g hg
        simp [he g hg]
    choose δ' hδ' using fun g => exists_doubling_of_reduction (k + 1) (δ g) (congrFun hr g)
    have h0 : δ' = 0 := by
      apply ih δ' (isLocallyConstant_of_injective hδ _ (doubling_injective (k + 1)) hδ')
      · intro g h
        apply doubling_injective (k + 1)
        rw [hδ', map_add, doubling_twistedAction hT, hδ', hδ', hc]
      · intro g hg
        apply doubling_injective (k + 1)
        rw [hδ', ht g hg, map_zero]
      · intro g hg
        apply doubling_injective (k + 1)
        rw [hδ', he g hg, map_zero]
    funext g
    rw [← hδ' g, h0]
    simp

end B0198.Moment.Cube
