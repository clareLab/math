module

public import B0199.Moment.Arith.Ramification
public import B0198.RamifiedCharacters.Algebra.OpenLattice
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

noncomputable section

namespace B0199.Moment.Arith

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Topology Filter
open Polynomial

variable (D : Datum)

theorem Z_pow_p : D.Z ^ D.p = 1 := by
  have h := congrArg (aeval D.Z) (cyclotomic_prime_mul_X_sub_one ℚ_[D.p] D.p)
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, D.cyclotomic, zero_mul] at h
  exact (sub_eq_zero.mp h.symm)

theorem Z_pow_mod (i : ℕ) : D.Z ^ (i % D.p) = D.Z ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i D.p, pow_add, pow_mul, Z_pow_p, one_pow, mul_one]

theorem lam_inverse :
    ∃ μ : Module.End ℚ_[D.p] (SpaceP D.p D.n), lam D * μ = 1 ∧ μ * lam D = 1 := by
  have hroot : (cyclotomic D.p ℚ_[D.p] - C (D.p : ℚ_[D.p])).IsRoot 1 := by
    simp [eval_one_cyclotomic_prime]
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hroot
  have hp : (D.p : ℚ_[D.p]) ≠ 0 := by exact_mod_cast (Fact.out : D.p.Prime).ne_zero
  have hlam : aeval D.Z (X - C (1 : ℚ_[D.p])) = lam D := by
    simp [lam]
  have h1 : lam D * aeval D.Z g = -algebraMap ℚ_[D.p] _ (D.p : ℚ_[D.p]) := by
    have h := congrArg (aeval D.Z) hg
    rw [map_sub, D.cyclotomic, aeval_C, zero_sub, map_mul, hlam] at h
    exact h.symm
  have h2 : aeval D.Z g * lam D = lam D * aeval D.Z g := by
    rw [← hlam, ← map_mul, ← map_mul, mul_comm]
  refine ⟨(-(D.p : ℚ_[D.p])⁻¹) • aeval D.Z g, ?_, ?_⟩
  · rw [mul_smul_comm, h1, smul_neg, neg_smul, neg_neg, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hp, map_one]
  · rw [smul_mul_assoc, h2, h1, smul_neg, neg_smul, neg_neg, Algebra.smul_def, ← map_mul,
      inv_mul_cancel₀ hp, map_one]

def lamUnit : (Module.End ℚ_[D.p] (SpaceP D.p D.n))ˣ :=
  ⟨lam D, (lam_inverse D).choose, (lam_inverse D).choose_spec.1, (lam_inverse D).choose_spec.2⟩

theorem lamUnit_val : (lamUnit D : Module.End ℚ_[D.p] (SpaceP D.p D.n)) = lam D := rfl

def lamEquiv (k : ℕ) : SpaceP D.p D.n ≃L[ℚ_[D.p]] SpaceP D.p D.n :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (lamUnit D ^ k)).toContinuousLinearEquiv

theorem lamEquiv_apply (k : ℕ) (x : SpaceP D.p D.n) : lamEquiv D k x = (lam D ^ k) x := by
  simp [lamEquiv, lamUnit_val]

variable (T : Set (SpaceP D.p D.n))

def latPow (k : ℕ) : Submodule ℤ_[D.p] (SpaceP D.p D.n) :=
  (Lat D T).map ((lam D ^ k).restrictScalars ℤ_[D.p])

theorem latLam_pow_coe (k : ℕ) (z : Lat D T) :
    (((latLam D T ^ k) z : Lat D T) : SpaceP D.p D.n) = (lam D ^ k) (z : SpaceP D.p D.n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
    rfl

theorem mem_lamLat_iff (k : ℕ) (y : Lat D T) :
    y ∈ lamLat D T k ↔ (y : SpaceP D.p D.n) ∈ latPow D T k := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.2, (latLam_pow_coe D T k z).symm⟩
  · rintro ⟨z, hz, e⟩
    exact ⟨⟨z, hz⟩, Subtype.ext ((latLam_pow_coe D T k ⟨z, hz⟩).trans e)⟩

theorem mk_eq_mk_iff (k : ℕ) (y y' : Lat D T) :
    (Submodule.Quotient.mk y : Residue D T k) = Submodule.Quotient.mk y' ↔
      (y : SpaceP D.p D.n) - y' ∈ latPow D T k := by
  rw [Submodule.Quotient.eq, mem_lamLat_iff]
  rfl

theorem mem_lat_of_mem {x : SpaceP D.p D.n} (hx : x ∈ T) : x ∈ Lat D T :=
  Submodule.subset_span ⟨0, 1, x, hx, by simp⟩

theorem isOpen_lat (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (Lat D T : Set (SpaceP D.p D.n)) := by
  obtain ⟨⟨M, rfl⟩, -, -⟩ := hT
  have ho : IsOpen (M '' {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1}) := by
    have h := (B0198.RamifiedCharacters.open_lattice D.p D.n M).2.2 0
    simpa using h
  have h0 : (0 : SpaceP D.p D.n) ∈ M '' {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} :=
    ⟨0, fun i => by simp, map_zero M⟩
  apply AddSubgroup.isOpen_of_mem_nhds (Lat D _).toAddSubgroup
  exact Filter.mem_of_superset (ho.mem_nhds h0) fun x hx => mem_lat_of_mem D _ hx

theorem isOpen_latPow (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    IsOpen (latPow D T k : Set (SpaceP D.p D.n)) := by
  have e : (latPow D T k : Set (SpaceP D.p D.n)) = lamEquiv D k '' (Lat D T : Set _) := by
    ext x
    simp only [latPow, Submodule.map_coe, Set.mem_image, SetLike.mem_coe, lamEquiv_apply]
    rfl
  rw [e]
  exact (lamEquiv D k).isOpenMap _ (isOpen_lat D T hT)

theorem Z_pow_mem_of_stable {U : Set (SpaceP D.p D.n)} (hZ : ∀ x ∈ U, D.Z x ∈ U) (i : ℕ) :
    ∀ x ∈ U, (D.Z ^ i) x ∈ U := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    intro x hx
    rw [pow_succ', mul_apply_eq_comp]
    exact hZ _ (ih x hx)

theorem mem_of_mem_lat (hT : IsStableLatticeP D.p D.ρ D.Z T) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D T) : y ∈ T := by
  obtain ⟨⟨M, hM⟩, hρ, hZ⟩ := hT
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, g, x, hx, rfl⟩ := hy
    exact Z_pow_mem_of_stable D hZ i _ (hρ g x hx)
  | zero =>
    rw [hM]
    exact ⟨0, fun i => by simp, map_zero M⟩
  | add y z _ _ hy hz =>
    rw [hM] at hy hz ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    obtain ⟨b, hb, rfl⟩ := hz
    refine ⟨a + b, fun i => ?_, map_add M a b⟩
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  | smul c y _ hy =>
    rw [hM] at hy ⊢
    obtain ⟨a, ha, rfl⟩ := hy
    refine ⟨(c : ℚ_[D.p]) • a, fun i => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact (mul_le_mul (PadicInt.norm_le_one c) (ha i) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    · rw [map_smul]
      rfl

theorem isCompact_of_stable (hT : IsStableLatticeP D.p D.ρ D.Z T) : IsCompact T := by
  obtain ⟨⟨M, rfl⟩, -, -⟩ := hT
  have hc : IsCompact {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} := by
    have h := isCompact_univ_pi fun _ : Fin D.n => isCompact_closedBall (0 : ℚ_[D.p]) 1
    convert h using 1
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]
  exact hc.image M.toContinuousLinearEquiv.continuous

theorem eventually_rho_sub_mem (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)), ∀ y ∈ T, D.ρ g y - y ∈ latPow D T 1 := by
  refine (isCompact_of_stable D T hT).eventually_forall_of_forall_eventually fun y _ => ?_
  have hcont : Continuous fun z : Gal(D.L/D.F) × SpaceP D.p D.n => D.ρ z.1 z.2 - z.2 :=
    D.cont.sub continuous_snd
  have h0 : D.ρ (1 : Gal(D.L/D.F)) y - y ∈ latPow D T 1 := by
    simp only [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  exact hcont.continuousAt.preimage_mem_nhds ((isOpen_latPow D T hT 1).mem_nhds h0)

theorem isOpen_closure_residual (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen (Subgroup.closure {g : Gal(D.L/D.F) |
      (∀ x : Residue D T 1, residueAct D T 1 g x = x) ∧ g (zetaL D : D.L) = zetaL D}
        : Set Gal(D.L/D.F)) := by
  set ζ : D.L := (zetaL D : D.L)
  have hint : IsIntegral D.F ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have : FiniteDimensional D.F (IntermediateField.adjoin D.F {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfix : ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)),
      g ∈ (IntermediateField.adjoin D.F {ζ}).fixingSubgroup :=
    (IntermediateField.adjoin D.F {ζ}).fixingSubgroup_isOpen.mem_nhds (one_mem _)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [eventually_rho_sub_mem D T hT, hfix] with g hg hz
  refine Subgroup.subset_closure ⟨fun x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (latEnd D T (D.ρ g) (lat_rho D T g) y) =
      Submodule.Quotient.mk y
    rw [mk_eq_mk_iff]
    exact hg y (mem_of_mem_lat D T hT y.2)
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hz ζ
      (IntermediateField.mem_adjoin_simple_self D.F ζ)

theorem finiteDimensional_residualField (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    FiniteDimensional D.F (residualField D T) :=
  finiteDimensional_fixedField_of_isOpen _ (isOpen_closure_residual D T hT)

end B0199.Moment.Arith
