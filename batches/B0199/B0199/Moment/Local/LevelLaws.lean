module

public import B0199.Moment.Local.LevelForm
public import B0199.Moment.Local.AdmissibleReduction

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField B0199.Moment Topology Filter

variable {D : Datum} (d : LowDatum D) (χ : PChar D.p D.F D.L) (m : ℕ)

theorem twistedAct_mk (k : ℕ) (g : Gal(D.L/D.F)) (x : Lat D d.lattice) :
    twistedAct D d.lattice k χ g (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨twistP D.p D.ρ D.Z χ.1 g x, lat_twist D d.lattice χ.1 g x x.2⟩ :=
  rfl

theorem twistedAct_one (k : ℕ) (x : Residue D d.lattice k) :
    twistedAct D d.lattice k χ 1 x = x := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (B0199.Moment.twist_one D χ x₁))

theorem twistedAct_mul (k : ℕ) (g h : Gal(D.L/D.F)) (x : Residue D d.lattice k) :
    twistedAct D d.lattice k χ (g * h) x =
      twistedAct D d.lattice k χ g (twistedAct D d.lattice k χ h x) := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk, twistedAct_mk, twistedAct_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (B0199.Moment.twist_mul D χ g h x₁))

theorem twistedAct_locallyConstant (k : ℕ) (x : Residue D d.lattice k) :
    IsLocallyConstant fun g : Gal(D.L/D.F) => twistedAct D d.lattice k χ g x := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g0
  have hT := B0199.Moment.lattice_stable d
  have ho := B0199.Moment.isOpen_latPow D d.lattice hT k
  have hc : Continuous fun g : Gal(D.L/D.F) =>
      twistP D.p D.ρ D.Z χ.1 g x₁ - twistP D.p D.ρ D.Z χ.1 g0 x₁ :=
    (B0199.Moment.continuous_twist_apply D χ x₁).sub continuous_const
  have h0 : (fun g : Gal(D.L/D.F) =>
      twistP D.p D.ρ D.Z χ.1 g x₁ - twistP D.p D.ρ D.Z χ.1 g0 x₁) g0 ∈ latPow D d.lattice k := by
    simp only [sub_self]
    exact zero_mem _
  filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)] with g hg
  rw [twistedAct_mk, twistedAct_mk, B0199.Moment.mk_eq_mk_iff]
  exact hg

theorem residueLam_twistedAct (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D d.lattice k) :
    residueLam D d.lattice k (twistedAct D d.lattice k χ g x) =
      twistedAct D d.lattice k χ g (residueLam D d.lattice k x) := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [twistedAct_mk, residueLam_mk, residueLam_mk, twistedAct_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change lam D (twistP D.p D.ρ D.Z χ.1 g x₁) = twistP D.p D.ρ D.Z χ.1 g (lam D x₁)
  rw [← mul_apply_eq_comp, ← (twist_commute_lam D χ.1 g).eq, mul_apply_eq_comp]

theorem levelPairing_add_right (T : Set (SpaceP D.p D.n)) (j : ℕ) (x y z : SpaceP D.p D.n) :
    Algebra.levelPairing (scaledForm D T) D.Z j x (y + z) =
      Algebra.levelPairing (scaledForm D T) D.Z j x y +
        Algebra.levelPairing (scaledForm D T) D.Z j x z := by
  rw [levelPairing_eq, levelPairing_eq, levelPairing_eq, map_add, ← QuotientAddGroup.mk_add]

theorem levelPairing_add_left (T : Set (SpaceP D.p D.n)) (j : ℕ) (x y z : SpaceP D.p D.n) :
    Algebra.levelPairing (scaledForm D T) D.Z j (x + y) z =
      Algebra.levelPairing (scaledForm D T) D.Z j x z +
        Algebra.levelPairing (scaledForm D T) D.Z j y z := by
  rw [levelPairing_eq, levelPairing_eq, levelPairing_eq, map_add, map_add, map_add,
    LinearMap.add_apply,
    ← QuotientAddGroup.mk_add]

theorem levelFormP_add_right (x y z : Residue D d.lattice (m + 1)) :
    levelFormP d m x (y + z) = levelFormP d m x y + levelFormP d m x z := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_add, levelFormP_mk, levelFormP_mk, levelFormP_mk,
    Submodule.coe_add, levelPairing_add_right, rootOfUnityValue_add]

theorem levelFormP_add_left (x y z : Residue D d.lattice (m + 1)) :
    levelFormP d m (x + y) z = levelFormP d m x z + levelFormP d m y z := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨z₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_add, levelFormP_mk, levelFormP_mk, levelFormP_mk,
    Submodule.coe_add, levelPairing_add_left, rootOfUnityValue_add]

theorem rootOfUnityValue_cyclotomic (g : Gal(D.L/D.F)) (t : ℚ_[D.p]) :
    rootOfUnityValue D (QuotientAddGroup.mk ((cyclotomicP D.p D.L g : ℚ_[D.p]) * t)) =
      Additive.ofMul (g • Additive.toMul (rootOfUnityValue D (QuotientAddGroup.mk t))) := by
  obtain ⟨N, hN⟩ := exists_pow_mul_integral D t
  obtain ⟨z, hz⟩ : ∃ z : ℤ_[D.p], (z : ℚ_[D.p]) = (D.p : ℚ_[D.p]) ^ N * t := ⟨⟨_, hN⟩, rfl⟩
  rw [rootOfUnityValue_mk D t N z hz.symm, rootValue_smul,
    rootOfUnityValue_mk D _ N (cyclotomicP D.p D.L g * z)]
  rw [PadicInt.coe_mul, hz]
  ring

theorem levelPairing_twist (g : Gal(D.L/D.F)) (j : ℕ) (x y : SpaceP D.p D.n) :
    Algebra.levelPairing (scaledForm D d.lattice) D.Z j (twistP D.p D.ρ D.Z χ.1 g x)
        (twistP D.p D.ρ D.Z χ.1 g y) =
      QuotientAddGroup.mk ((cyclotomicP D.p D.L g : ℚ_[D.p]) *
        D.β (formScale D d.lattice ((lamInvP D ^ j) x)) y) := by
  have hT := B0199.Moment.lattice_stable d
  set a := (Multiplicative.toAdd (χ.1 g)).val
  have hA : Commute (formScale D d.lattice * lamInvP D ^ j) (D.Z ^ a * D.ρ g) := by
    refine Commute.mul_left ?_ ?_
    · exact ((formScale_commute_Z hT).pow_right a).mul_right (formScale_commute_rho hT g)
    · exact (((lamInvP_commute_Z D).pow_right a).mul_right (lamInvP_commute_rho D g)).pow_left j
  rw [levelPairing_eq]
  congr 1
  change D.β (formScale D d.lattice ((lamInvP D ^ j) ((D.Z ^ a * D.ρ g) x)))
    ((D.Z ^ a * D.ρ g) y) = _
  have key := congrArg (fun f : EndP D => f x) hA.eq
  simp only [mul_apply_eq_comp] at key ⊢
  rw [key, beta_Z_pow, D.cyc]

theorem levelFormP_twist (g : Gal(D.L/D.F)) (x y : Residue D d.lattice (m + 1)) :
    levelFormP d m (twistedAct D d.lattice (m + 1) χ g x) (twistedAct D d.lattice (m + 1) χ g y) =
      Additive.ofMul (g • (levelFormP d m x y).toMul) := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [twistedAct_mk, twistedAct_mk, levelFormP_mk, levelFormP_mk]
  change rootOfUnityValue D (Algebra.levelPairing (scaledForm D d.lattice) D.Z (m + 1)
    (twistP D.p D.ρ D.Z χ.1 g x₁) (twistP D.p D.ρ D.Z χ.1 g y₁)) = _
  rw [levelPairing_twist, rootOfUnityValue_cyclotomic, levelPairing_eq]

theorem pairingLawsP : PairingLawsP d χ m :=
  ⟨twistedAct_one d χ (m + 1), twistedAct_mul d χ (m + 1), twistedAct_locallyConstant d χ (m + 1),
    levelFormP_add_right d m, levelFormP_add_left d m, levelFormP_twist d χ m,
    residueLam_twistedAct d χ (m + 1)⟩

section Adjoint

variable {d}

theorem adjLam_lat (T : Set (SpaceP D.p D.n)) : ∀ y ∈ Lat D T, adjLam D y ∈ Lat D T := by
  intro y hy
  rw [adjLam, LinearMap.sub_apply, one_apply_eq_self]
  exact sub_mem (lat_Z_pow D T _ y hy) hy

theorem adjLam_commute_lam : Commute (adjLam D) (lam D) :=
  (((Commute.refl D.Z).sub_left (Commute.one_left D.Z)).pow_right (D.p - 1)).symm.sub_left
    (Commute.one_left _)

variable (d) in
@[expose] noncomputable def residueAdj : Module.End ℤ_[D.p] (Residue D d.lattice (m + 1)) :=
  residueEnd D d.lattice (m + 1) (latEnd D d.lattice (adjLam D) (adjLam_lat d.lattice))
    (latEnd_commute D d.lattice _ _ adjLam_commute_lam)

theorem residueAdj_mk (x : Lat D d.lattice) :
    residueAdj d m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨adjLam D x, adjLam_lat d.lattice x x.2⟩ :=
  rfl

theorem scaled_commute (T : Set (SpaceP D.p D.n)) (hT : IsStableLatticeP D.p D.ρ D.Z T) (j : ℕ) :
    Commute (formScale D T * lamInvP D ^ j) D.Z :=
  (formScale_commute_Z hT).mul_left ((lamInvP_commute_Z D).pow_left j)

theorem levelFormP_lam_left (x y : Residue D d.lattice (m + 1)) :
    levelFormP d m (residueLam D d.lattice (m + 1) x) y = levelFormP d m x (residueAdj d m y) := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hT := B0199.Moment.lattice_stable d
  rw [residueLam_mk, residueAdj_mk, levelFormP_mk, levelFormP_mk]
  congr 1
  rw [levelPairing_eq, levelPairing_eq]
  congr 1
  have hc : Commute (formScale D d.lattice * lamInvP D ^ (m + 1)) (lam D) :=
    (scaled_commute d.lattice hT (m + 1)).sub_right (Commute.one_right _)
  have key := congrArg (fun f : EndP D => f (x₁ : SpaceP D.p D.n)) hc.eq
  simp only [mul_apply_eq_comp] at key
  change D.β (formScale D d.lattice ((lamInvP D ^ (m + 1)) (lam D x₁))) y₁ = _
  rw [key, beta_lam_left]

theorem levelFormP_lam_right (x y : Residue D d.lattice (m + 1)) :
    levelFormP d m x (residueLam D d.lattice (m + 1) y) = levelFormP d m (residueAdj d m x) y := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hT := B0199.Moment.lattice_stable d
  rw [residueLam_mk, residueAdj_mk, levelFormP_mk, levelFormP_mk]
  congr 1
  rw [levelPairing_eq, levelPairing_eq]
  congr 1
  have hc : Commute (formScale D d.lattice * lamInvP D ^ (m + 1)) (adjLam D) :=
    ((scaled_commute d.lattice hT (m + 1)).pow_right (D.p - 1)).sub_right (Commute.one_right _)
  have key := congrArg (fun f : EndP D => f (x₁ : SpaceP D.p D.n)) hc.eq
  simp only [mul_apply_eq_comp] at key
  change D.β (formScale D d.lattice ((lamInvP D ^ (m + 1)) x₁)) (lam D y₁) =
    D.β (formScale D d.lattice ((lamInvP D ^ (m + 1)) (adjLam D x₁))) y₁
  rw [key, beta_lam_right]

theorem residueAdj_sq_eq_zero (x : Residue D d.lattice (m + 1))
    (hx : (residueLam D d.lattice (m + 1))^[2] x = 0) : (residueAdj d m)^[2] x = 0 := by
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueLam_iterate_mk, B0199.Moment.mk_eq_zero_iff, B0199.Moment.latLam_pow_coe] at hx
  rw [Function.iterate_succ_apply, Function.iterate_one, residueAdj_mk, residueAdj_mk,
    B0199.Moment.mk_eq_zero_iff]
  have h1 : Commute (-(D.Z ^ (D.p - 1))) (lam D) :=
    (((Commute.refl D.Z).sub_left (Commute.one_left D.Z)).pow_right (D.p - 1)).symm.neg_left
  have e : adjLam D (adjLam D x₁) = ((-(D.Z ^ (D.p - 1))) ^ 2) ((lam D ^ 2) x₁) := by
    rw [← mul_apply_eq_comp, ← sq, adjLam_eq, h1.mul_pow, mul_apply_eq_comp]
  change adjLam D (adjLam D x₁) ∈ _
  rw [e]
  exact B0199.Moment.latPow_map D d.lattice (fun y hy => lat_neg_Z_pow 2 hy) (h1.pow_left 2) (m + 1)
    _ hx

end Adjoint

end B0199.Moment.Local
