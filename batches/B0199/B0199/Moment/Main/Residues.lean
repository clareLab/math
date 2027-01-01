module

public import B0199.Moment.Columns
public import B0198.RamifiedCharacters.Algebra.OpenLattice
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter Polynomial

variable (D : Datum)

theorem Z_pow_p : D.Z ^ D.p = 1 := by
  have h := congrArg (aeval D.Z) (cyclotomic_prime_mul_X_sub_one ℚ_[D.p] D.p)
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, D.cyclotomic, zero_mul] at h
  exact (sub_eq_zero.mp h.symm)

theorem Z_pow_mod (i : ℕ) : D.Z ^ (i % D.p) = D.Z ^ i := by
  conv_rhs => rw [← Nat.mod_add_div i D.p, pow_add, pow_mul, Z_pow_p, one_pow, mul_one]

theorem lam_inverse : ∃ μ : Module.End ℚ_[D.p] (SpaceP D.p D.n), lam D * μ = 1 ∧ μ * lam D = 1 := by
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

theorem lam_commute_rho (g : Gal(D.L/D.F)) : Commute (lam D) (D.ρ g) :=
  (rho_commute_lam D g).symm

theorem lam_commute_Z : Commute (lam D) D.Z :=
  ((Commute.refl D.Z).sub_left (Commute.one_left D.Z))

theorem lamInv_commute_rho (g : Gal(D.L/D.F)) :
    Commute ((lamUnit D)⁻¹ : (Module.End ℚ_[D.p] (SpaceP D.p D.n))ˣ).1 (D.ρ g) :=
  (lam_commute_rho D g).units_inv_left

theorem lamInv_commute_Z :
    Commute ((lamUnit D)⁻¹ : (Module.End ℚ_[D.p] (SpaceP D.p D.n))ˣ).1 D.Z :=
  (lam_commute_Z D).units_inv_left

def lamEquiv (k : ℕ) : SpaceP D.p D.n ≃L[ℚ_[D.p]] SpaceP D.p D.n :=
  (LinearMap.GeneralLinearGroup.toLinearEquiv (lamUnit D ^ k)).toContinuousLinearEquiv

theorem lamEquiv_apply (k : ℕ) (x : SpaceP D.p D.n) : lamEquiv D k x = (lam D ^ k) x := by
  simp [lamEquiv, lamUnit_val]

theorem lam_pow_injective (k : ℕ) : Function.Injective (lam D ^ k) := by
  intro x y h
  rw [← lamEquiv_apply, ← lamEquiv_apply] at h
  exact (lamEquiv D k).injective h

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

theorem mk_eq_zero_iff (k : ℕ) (y : Lat D T) :
    (Submodule.Quotient.mk y : Residue D T k) = 0 ↔ (y : SpaceP D.p D.n) ∈ latPow D T k := by
  rw [Submodule.Quotient.mk_eq_zero, mem_lamLat_iff]

theorem lat_lam_pow (k : ℕ) : ∀ y ∈ Lat D T, (lam D ^ k) y ∈ Lat D T := by
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih =>
    intro y hy
    rw [pow_succ', mul_apply_eq_comp]
    exact lat_lam D T _ (ih y hy)

theorem latPow_le_lat (k : ℕ) : latPow D T k ≤ Lat D T := by
  rintro _ ⟨z, hz, rfl⟩
  exact lat_lam_pow D T k z hz

theorem latPow_mono {l k : ℕ} (h : l ≤ k) : latPow D T k ≤ latPow D T l := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(lam D ^ c) z, lat_lam_pow D T c z hz, by
    change (lam D ^ l) ((lam D ^ c) z) = (lam D ^ (l + c)) z
    rw [pow_add, mul_apply_eq_comp]⟩

theorem latPow_map {e : Module.End ℚ_[D.p] (SpaceP D.p D.n)}
    (he : ∀ y ∈ Lat D T, e y ∈ Lat D T) (hc : Commute e (lam D)) (k : ℕ) :
    ∀ y ∈ latPow D T k, e y ∈ latPow D T k := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨e z, he z hz, ?_⟩
  change (lam D ^ k) (e z) = e ((lam D ^ k) z)
  rw [← mul_apply_eq_comp, ← (hc.pow_right k).eq, mul_apply_eq_comp]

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

end B0199.Moment
