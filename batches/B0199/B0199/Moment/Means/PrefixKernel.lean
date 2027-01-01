module

public import B0199.Moment.Means.LevelFields
public import B0199.Moment.Means.EndpointCocycle
public import B0199.Moment.Means.RootLevels
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.Galois.Profinite

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube Topology

variable {D : Datum} {d : LowDatum D} {t : ℕ}

theorem additive_one {G : Type} [Group G] {p : ℕ} {u : G → ZMod p}
    (hu : ∀ g h, u (g * h) = u g + u h) : u 1 = 0 := by
  have h := hu 1 1
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem additive_inv {G : Type} [Group G] {p : ℕ} {u : G → ZMod p}
    (hu : ∀ g h, u (g * h) = u g + u h) (g : G) : u g⁻¹ = -u g := by
  have h := hu g⁻¹ g
  rw [inv_mul_cancel, additive_one hu] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def prefixKernel (d : LowDatum D) (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (f : Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h)) :
    Subgroup Gal(D.L/D.F) where
  carrier := {g | g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0}
  one_mem' := ⟨Subgroup.one_mem _, fun i => additive_one (hη i),
    cocycle_one (prefixAction_distrib hη) hf⟩
  mul_mem' := fun {a b} ha hb => ⟨Subgroup.mul_mem _ ha.1 hb.1,
    fun i => by rw [hη i, ha.2.1 i, hb.2.1 i, add_zero],
    by rw [hf, ha.2.2, hb.2.2, act_zero (prefixAction_distrib hη), add_zero]⟩
  inv_mem' := fun {a} ha => ⟨Subgroup.inv_mem _ ha.1,
    fun i => by rw [additive_inv (hη i), ha.2.1 i, neg_zero],
    by
      have h := hf a⁻¹ a
      rw [inv_mul_cancel, cocycle_one (prefixAction_distrib hη) hf, ha.2.2,
        act_zero (prefixAction_distrib hη), add_zero] at h
      exact h.symm⟩

variable {η : Fin t → Gal(D.L/D.F) → ZMod D.p} {f : Gal(D.L/D.F) → PrefixRingP D d.lattice t}

theorem prefixKernel_isOpen (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) :
    IsOpen (prefixKernel d η f hη hf : Set Gal(D.L/D.F)) := by
  obtain ⟨-, hfd, -⟩ := residualField_spec hlat hζ d.1.1.2
  have h₀ := (residualField D d.lattice).fixingSubgroup_isOpen
  have h₁ : IsOpen (⋂ i, η i ⁻¹' {0}) :=
    isOpen_iInter_of_finite fun i => (hηc i).isOpen_fiber 0
  have h₂ : IsOpen (f ⁻¹' {0}) := hfc.isOpen_fiber 0
  have e : (prefixKernel d η f hη hf : Set Gal(D.L/D.F)) =
      ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)) ∩
        (⋂ i, η i ⁻¹' {0}) ∩ f ⁻¹' {0} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      SetLike.mem_coe]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact (h₀.inter h₁).inter h₂

theorem prefixFieldP_eq (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h)) :
    prefixFieldP d η f = IntermediateField.fixedField (prefixKernel d η f hη hf) := by
  show IntermediateField.fixedField
    (Subgroup.closure (prefixKernel d η f hη hf : Set Gal(D.L/D.F))) = _
  rw [Subgroup.closure_eq]

theorem prefixField_fixingSubgroup (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) :
    (prefixFieldP d η f).fixingSubgroup = prefixKernel d η f hη hf := by
  have : IsGalois D.F D.L := {}
  rw [prefixFieldP_eq hη hf]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _
    (prefixKernel_isOpen hlat hζ hη hf hηc hfc)⟩

theorem mem_prefixKernel_of_fixing (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) {g : Gal(D.L/D.F)}
    (hg : g ∈ (prefixFieldP d η f).fixingSubgroup) :
    g ∈ (residualField D d.lattice).fixingSubgroup ∧ (∀ i, η i g = 0) ∧ f g = 0 := by
  rw [prefixField_fixingSubgroup hlat hζ hη hf hηc hfc] at hg
  exact hg

theorem prefixField_fixingSubgroup_isOpen (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) :
    IsOpen ((prefixFieldP d η f).fixingSubgroup : Set Gal(D.L/D.F)) := by
  rw [prefixField_fixingSubgroup hlat hζ hη hf hηc hfc]
  exact prefixKernel_isOpen hlat hζ hη hf hηc hfc

theorem prefixField_quotient_finite (hlat : Main.LowLatticesSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) :
    Finite (Gal(D.L/D.F) ⧸ (prefixFieldP d η f).fixingSubgroup) :=
  have : IsGalois D.F D.L := {}
  Subgroup.quotient_finite_of_isOpen _ (prefixField_fixingSubgroup_isOpen hlat hζ hη hf hηc hfc)

theorem prefixField_normal (hG : IsGalois D.F (prefixFieldP d η f)) :
    (prefixFieldP d η f).fixingSubgroup.Normal := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.normal_iff_isGalois _).mpr hG

theorem xiAct_prefixField_trivial (hfs : Main.FormScaleSpec) (hlat : Main.LowLatticesSpec)
    (hls : Main.LevelSignSpec) (hζ : Main.ZetaSpec)
    (hη : ∀ i g h, η i (g * h) = η i g + η i h)
    (hf : ∀ g h, f (g * h) = f g + prefixActionP D d.lattice η g (f h))
    (hηc : ∀ i, IsLocallyConstant (η i)) (hfc : IsLocallyConstant f) {g : Gal(D.L/D.F)}
    (hg : g ∈ (prefixFieldP d η f).fixingSubgroup) (X : Xi D d.lattice t) :
    xiAct η f g X = X := by
  obtain ⟨h₀, h₁, h₂⟩ := mem_prefixKernel_of_fixing hlat hζ hη hf hηc hfc hg
  exact xiAct_trivial hfs hlat hls d.1.1.2 (cyclotomicModP_residual D (hζ D) _ g h₀) h₁
    (residueAct_of_mem_fixing hlat _ d.1.1.2 g h₀) h₂ X

end B0199.Moment.Means
