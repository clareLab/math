module

public import B0198.Moment.Local.AdmissiblePhaseMain

public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment

variable {D : Datum} {T : Set (Space D.n)}

noncomputable def reductionHom {k l : ℕ} (hkl : l ≤ k) : Residue D T k →+ Residue D T l :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) fun y hy => by
    rw [AddSubgroup.mem_addSubgroupOf] at hy
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    exact scaled_mono hkl hy

theorem residueMap_eq {k l : ℕ} (hkl : l ≤ k) : residueMap D T k l = reductionHom hkl := by
  funext x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact residueMap_mk hkl y

theorem residueMap_add {k l : ℕ} (hkl : l ≤ k) (x y : Residue D T k) :
    residueMap D T k l (x + y) = residueMap D T k l x + residueMap D T k l y := by
  rw [residueMap_eq hkl, map_add]

theorem residueMap_neg {k l : ℕ} (hkl : l ≤ k) (x : Residue D T k) :
    residueMap D T k l (-x) = -residueMap D T k l x := by
  rw [residueMap_eq hkl, map_neg]

theorem residueMap_sub {k l : ℕ} (hkl : l ≤ k) (x y : Residue D T k) :
    residueMap D T k l (x - y) = residueMap D T k l x - residueMap D T k l y := by
  rw [residueMap_eq hkl, map_sub]

theorem residueMap_zero {k l : ℕ} (hkl : l ≤ k) : residueMap D T k l 0 = 0 := by
  rw [residueMap_eq hkl, map_zero]

theorem residueMap_comp {k m l : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) (x : Residue D T k) :
    residueMap D T m l (residueMap D T k m x) = residueMap D T k l x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T m l (residueMap D T k m (toResidue D T k y)) =
    residueMap D T k l (toResidue D T k y)
  rw [residueMap_mk hmk, residueMap_mk hlm, residueMap_mk (hlm.trans hmk)]

theorem residueMap_twisted (hT : IsStableLattice D.ρ T) {k l : ℕ} (hkl : l ≤ k)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueMap D T k l (twistedAction D T k a g x) =
      twistedAction D T l a g (residueMap D T k l x) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change residueMap D T k l (twistedAction D T k a g (toResidue D T k y)) =
    twistedAction D T l a g (residueMap D T k l (toResidue D T k y))
  rw [twistedAction_mk hT, residueMap_mk hkl, residueMap_mk hkl, twistedAction_mk hT]

theorem residue_pow_smul (k : ℕ) (x : Residue D T k) : (2 ^ k : ℕ) • x = 0 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  exact AddSubgroup.mem_map.mpr ⟨y, y.2, rfl⟩

theorem twistedAction_of_trivial (hT : IsStableLattice D.ρ T) {K k : ℕ} (hk : k ≤ K)
    {g : Gal(D.L/D.F)} (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T K)
    (a : SquareClass D.F) (x : Residue D T k) :
    twistedAction D T k a g x = ((quadraticCharacter D.L a g : ℤˣ) : ℤ) • x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have e : toResidue D T k ⟨D.ρ g y, lat_stable hT.2 g y.2⟩ = toResidue D T k y := by
    apply (toResidue_eq_iff _ _).mpr
    have e := scaled_mono hk (neg_mem (hg y y.2))
    rwa [neg_sub] at e
  change twistedAction D T k a g (toResidue D T k y) = _
  rw [twistedAction_mk hT]
  exact (QuotientAddGroup.mk_zsmul _ _ _).trans
    (congrArg (((quadraticCharacter D.L a g : ℤˣ) : ℤ) • ·) e)

theorem localTwist_mul (a : SquareClass D.F) (v : Place D.F) (g h : decomposition D.L v)
    (z : Space D.n) :
    localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)
        (g * h) z =
      localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype) g
        (localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)
          h z) := by
  simp only [localTwist_eq, Subgroup.coe_mul, map_mul, Units.val_mul, mul_smul,
    mul_apply_eq_comp, map_zsmul]
  exact smul_comm _ _ _

theorem coboundary_allowed (d : LowDatum D) (k : ℕ) (a : SquareClass D.F) (v : Place D.F)
    (w : Lat D d.lattice) :
    (fun g : decomposition D.L v => twistedAction D d.lattice k a g.1
      (toResidue D d.lattice k w) - toResidue D d.lattice k w) ∈ localAllowed d k a v := by
  have hT := lowDatum_stable d
  have hc1 : Continuous fun g : decomposition D.L v => D.ρ g.1 w :=
    D.cont.comp (continuous_subtype_val.prodMk continuous_const)
  have hc2 : Continuous fun g : decomposition D.L v =>
      (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) : ℚ_[2]) :=
    (((quadraticCharacter_locallyConstant (D := D) a).comp
      fun u : ℤˣ => ((u : ℤ) : ℚ_[2])).continuous).comp continuous_subtype_val
  let u : cocycles (localTwist D.L D.ρ v
      ((quadraticCharacter D.L a).comp (decomposition D.L v).subtype)) :=
    ⟨fun g => localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp
        (decomposition D.L v).subtype) g w - w, by
      have e : (fun g : decomposition D.L v => localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp
          (decomposition D.L v).subtype) g w - (w : Space D.n)) = fun g =>
          (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) : ℚ_[2]) • D.ρ g.1 w - w := rfl
      rw [e]
      exact (hc2.smul hc1).sub continuous_const, fun g h => by
      dsimp only
      rw [localTwist_mul, map_sub]
      abel⟩
  have hu0 : (Submodule.Quotient.mk u : H1 _) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, fun g => rfl⟩
  have hl : ∀ g, u.1 g ∈ Lat D d.lattice := fun g => by
    change localTwist D.L D.ρ v ((quadraticCharacter D.L a).comp
      (decomposition D.L v).subtype) g w - w ∈ Lat D d.lattice
    rw [localTwist_eq]
    exact sub_mem (zsmul_mem (lat_stable hT.2 g.1 w.2) _) w.2
  refine ⟨u, fun _ => by rw [hu0]; exact zero_mem _, fun _ => hu0, hl, fun g => ?_⟩
  dsimp only
  rw [twistedAction_mk hT]
  rw [show toResidue D d.lattice k (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) •
      ⟨D.ρ g.1 w, lat_stable hT.2 g.1 w.2⟩) - toResidue D d.lattice k w =
      toResidue D d.lattice k (((quadraticCharacter D.L a g.1 : ℤˣ) : ℤ) •
      ⟨D.ρ g.1 w, lat_stable hT.2 g.1 w.2⟩ - w) from (QuotientAddGroup.mk_sub _ _ _).symm]
  congr 1

end B0198.Moment.Local
