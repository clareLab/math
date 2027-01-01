module

public import B0199.Moment.Means.InactiveLabels
public import B0199.Moment.Arith.Conditions
public import Mathlib.GroupTheory.PGroup

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Moment B0199.Cyclic Finset Topology Filter

variable (D : Datum) (T : Set (SpaceP D.p D.n))

theorem p_smul_mem_lamLat {j : ℕ} {y : Lat D T} (hy : y ∈ lamLat D T j) :
    D.p • y ∈ lamLat D T (j + 1) := by
  obtain ⟨z, rfl⟩ := hy
  set N : SpaceP D.p D.n := ∑ i ∈ range D.p, ∑ l ∈ range i, (D.Z ^ l) (z : SpaceP D.p D.n)
  have hN : -N ∈ Lat D T :=
    neg_mem (sum_mem fun i _ => sum_mem fun l _ => lat_Z_pow D T l _ z.2)
  have hz : D.p • z = latLam D T ⟨-N, hN⟩ := by
    apply Subtype.ext
    change D.p • (z : SpaceP D.p D.n) = lam D (-N)
    rw [p_smul_eq_lam, map_neg]
  refine ⟨⟨-N, hN⟩, ?_⟩
  rw [← map_nsmul, hz, pow_succ, mul_apply_eq_comp]

theorem pow_smul_mem_lamLat (k : ℕ) (y : Lat D T) : D.p ^ k • y ∈ lamLat D T k := by
  induction k with
  | zero =>
    rw [lamLat_zero]
    exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact p_smul_mem_lamLat D T ih

theorem residue_pow_smul (k : ℕ) (x : Residue D T k) : D.p ^ k • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact pow_smul_mem_lamLat D T k y

theorem card_residue_eq_pow (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    ∃ e : ℕ, Nat.card (Residue D T k) = D.p ^ e := by
  have := D.prime
  have := residue_finite_of D T hT k
  exact IsAddPGroup.iff_card.mp fun x => ⟨k, residue_pow_smul D T k x⟩

theorem residueAct_locallyConstant_of (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ)
    (x : Residue D T k) : IsLocallyConstant fun g => residueAct D T k g x := by
  obtain ⟨M, hM⟩ := hT.1
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hp : (0 : ℝ) < D.p := by exact_mod_cast (Fact.out : D.p.Prime).pos
  let N : Set (SpaceP D.p D.n) := {v | ∀ i, ‖M.symm v i‖ < (D.p : ℝ) ^ (-(k : ℤ) + 1)}
  have hcont : Continuous fun v : SpaceP D.p D.n => M.symm v :=
    LinearMap.continuous_of_finiteDimensional M.symm.toLinearMap
  have hN : IsOpen N := by
    have e : N = ⋂ i, {v | ‖M.symm v i‖ < (D.p : ℝ) ^ (-(k : ℤ) + 1)} := by
      ext v
      simp [N]
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_norm.comp ((continuous_apply i).comp hcont)) continuous_const
  have hN0 : (0 : SpaceP D.p D.n) ∈ N := fun i => by simp [zpow_pos hp]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g₀
  have hρ : Continuous fun g : Gal(D.L/D.F) => D.ρ g y :=
    D.cont.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun g => D.ρ g y - D.ρ g₀ y) (𝓝 g₀) (𝓝 0) := by
    have hc : Continuous fun _ : Gal(D.L/D.F) => D.ρ g₀ y := continuous_const
    have h : Tendsto (fun g => D.ρ g y - D.ρ g₀ y) (𝓝 g₀) (𝓝 (D.ρ g₀ y - D.ρ g₀ y)) :=
      (hρ.sub hc).tendsto g₀
    rwa [sub_self] at h
  filter_upwards [ht (hN.mem_nhds hN0)] with g hg
  rw [residueAct_mk, residueAct_mk]
  have hp0 : (D.p : ℚ_[D.p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : D.p.Prime).ne_zero
  let W : SpaceP D.p D.n := fun i => M.symm (D.ρ g y - D.ρ g₀ y) i / (D.p : ℚ_[D.p]) ^ k
  have hW : ∀ i, ‖W i‖ ≤ 1 := by
    intro i
    have h1 : ‖M.symm (D.ρ g y - D.ρ g₀ y) i‖ ≤ (D.p : ℝ) ^ (-(k : ℤ)) :=
      (Padic.norm_le_pow_iff_norm_lt_pow_add_one _ (-(k : ℤ))).mpr (hg i)
    simp only [W, norm_div, norm_pow, Padic.norm_p]
    rw [div_le_one (pow_pos (inv_pos.mpr hp) k)]
    simpa [zpow_neg, inv_pow] using h1
  have hWT : M W ∈ Lat D T := mem_lat_of_mem D T (mem_of_symm_norm_le D T M hM fun i => by
    rw [M.symm_apply_apply]
    exact hW i)
  have e : D.p ^ k • W = M.symm (D.ρ g y - D.ρ g₀ y) := by
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, W]
    push_cast
    field_simp
  rw [Submodule.Quotient.eq]
  have hd : (⟨D.ρ g y, lat_rho D T g y y.2⟩ : Lat D T) - ⟨D.ρ g₀ y, lat_rho D T g₀ y y.2⟩ =
      D.p ^ k • (⟨M W, hWT⟩ : Lat D T) := by
    apply Subtype.ext
    change D.ρ g y - D.ρ g₀ y = D.p ^ k • M W
    rw [← map_nsmul, e, M.apply_symm_apply]
  rw [hd]
  exact pow_smul_mem_lamLat D T k _

def residueZ (k : ℕ) : Module.End ℤ_[D.p] (Residue D T k) :=
  residueEnd D T k (latEnd D T D.Z (lat_Z D T))
    (latEnd_commute D T _ _ ((Commute.refl D.Z).sub_right (Commute.one_right D.Z)))

theorem residueZ_mk (k : ℕ) (y : Lat D T) :
    residueZ D T k (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨D.Z y, lat_Z D T y y.2⟩ :=
  rfl

theorem residueZ_pow_mk (k a : ℕ) (y : Lat D T) :
    (residueZ D T k ^ a) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨(D.Z ^ a) y, lat_Z_pow D T a y y.2⟩ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, residueZ_mk]
    congr 1
    apply Subtype.ext
    change D.Z ((D.Z ^ a) (y : SpaceP D.p D.n)) = (D.Z ^ (a + 1)) y
    rw [pow_succ', mul_apply_eq_comp]

theorem twistedAct_eq (k : ℕ) (χ : PChar D.p D.F D.L) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    twistedAct D T k χ g x =
      (residueZ D T k ^ (Multiplicative.toAdd (χ.1 g)).val) (residueAct D T k g x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk, residueZ_pow_mk]
  rfl

theorem residueZ_pow_p (k : ℕ) : residueZ D T k ^ D.p = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueZ_pow_mk, one_apply_eq_self]
  congr 1
  apply Subtype.ext
  change (D.Z ^ D.p) (y : SpaceP D.p D.n) = y
  rw [Z_pow_p, one_apply_eq_self]

theorem residueZ_commute (k : ℕ) (g : Gal(D.L/D.F)) (x : Residue D T k) :
    residueZ D T k (residueAct D T k g x) = residueAct D T k g (residueZ D T k x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [residueAct_mk, residueZ_mk, residueZ_mk, residueAct_mk]
  congr 1
  apply Subtype.ext
  change D.Z (D.ρ g y) = D.ρ g (D.Z y)
  have e := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (y : SpaceP D.p D.n))
    (D.commute g)
  simpa only [mul_apply_eq_comp] using e

def localRho (k : ℕ) (v : Place D.F) :
    decomposition D.L v →* AddMonoid.End (Residue D T k) where
  toFun g := (residueAct D T k g.1).toAddMonoidHom
  map_one' := by
    ext x
    exact (residueAct_distrib D T k).1 x
  map_mul' g h := by
    ext x
    exact (residueAct_distrib D T k).2.1 g.1 h.1 x

def localZ (k : ℕ) : AddMonoid.End (Residue D T k) := (residueZ D T k).toAddMonoidHom

theorem localZ_pow_apply (k a : ℕ) (x : Residue D T k) :
    (localZ D T k ^ a) x = (residueZ D T k ^ a) x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, pow_succ]
    show (localZ D T k ^ a) (localZ D T k x) = (residueZ D T k ^ a) (residueZ D T k x)
    rw [ih]
    rfl

theorem local_cocycles_finite (hLF : Arith.LocalCocycleFiniteness)
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) (v : Place D.F) :
    ∃ N : ℕ, ∀ ψ : decomposition D.L v →* Multiplicative (ZMod D.p), IsLocallyConstant ψ →
      {z : decomposition D.L v → Residue D T k | IsLocallyConstant z ∧
        ∀ g h, z (g * h) = z g + (residueZ D T k ^ (Multiplicative.toAdd (ψ g)).val)
          (residueAct D T k g.1 (z h))}.encard ≤ N := by
  have := residue_finite_of D T hT k
  have hcomm : ∀ g, localZ D T k * localRho D T k v g = localRho D T k v g * localZ D T k := by
    intro g
    ext x
    exact residueZ_commute D T k g.1 x
  have hpow : localZ D T k ^ D.p = 1 := by
    ext x
    rw [localZ_pow_apply, residueZ_pow_p]
    rfl
  have hlc : ∀ x : Residue D T k, IsLocallyConstant fun g => localRho D T k v g x := fun x =>
    (residueAct_locallyConstant_of D T hT k x).comp_continuous continuous_subtype_val
  obtain ⟨N, hN⟩ := hLF D v (Residue D T k) (localRho D T k v) (localZ D T k)
    (card_residue_eq_pow D T hT k) hlc hcomm hpow
  refine ⟨N, fun ψ hψ => le_trans (Set.encard_le_encard ?_) (hN ψ hψ)⟩
  rintro z ⟨hz1, hz2⟩
  refine ⟨hz1, fun g h => ?_⟩
  rw [hz2 g h]
  congr 1
  show _ = (localZ D T k ^ (Multiplicative.toAdd (ψ g)).val) (localRho D T k v g (z h))
  rw [localZ_pow_apply]
  rfl

end B0199.Moment.Means
