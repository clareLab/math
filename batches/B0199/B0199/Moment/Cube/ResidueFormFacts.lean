module

public import B0199.Moment.Cube.EligibleExists
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum}

theorem toZModP_ne_zero {z : ℚ_[D.p]} (hz : ‖z‖ = 1) : toZModP D.p z ≠ 0 := by
  unfold toZModP
  rw [dite_eq_left hz.le]
  apply IsUnit.ne_zero
  apply IsUnit.map
  exact PadicInt.isUnit_iff.mpr hz

theorem norm_eq_one_of_bounds {z : ℚ_[D.p]} (h1 : 1 < ‖z‖) (h2 : ‖(D.p : ℚ_[D.p]) * z‖ ≤ 1) :
    ‖(D.p : ℚ_[D.p]) * z‖ = 1 := by
  have hp : (1 : ℝ) < D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt
  have hz : z ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  rw [norm_mul, Padic.norm_p] at h2 ⊢
  rw [Padic.norm_eq_zpow_neg_valuation hz] at h1 h2 ⊢
  set k := -z.valuation
  have hk1 : 1 ≤ k := by
    by_contra hk
    have : (D.p : ℝ) ^ k ≤ (D.p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp.le (by omega)
    rw [zpow_zero] at this
    linarith
  have hk2 : k ≤ 1 := by
    by_contra hk
    have : (D.p : ℝ) ^ (2 : ℤ) ≤ (D.p : ℝ) ^ k := zpow_le_zpow_right₀ hp.le (by omega)
    have e : (D.p : ℝ)⁻¹ * (D.p : ℝ) ^ (2 : ℤ) = D.p := by
      rw [zpow_two]
      field_simp
    have h3 : (D.p : ℝ)⁻¹ * (D.p : ℝ) ^ (2 : ℤ) ≤ (D.p : ℝ)⁻¹ * (D.p : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have : k = 1 := le_antisymm hk2 hk1
  rw [this, zpow_one]
  field_simp

theorem exists_residueForm_ne_zero (hF : Main.FormScaleSpec) (hL : Main.LowLatticesSpec)
    (d : LowDatum D) : ∃ a b : Residue D d.lattice 1, residueForm D d.lattice a b ≠ 0 := by
  have hT : d.lattice ∈ lowLattices D := d.1.1.2
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ hT
  have hLat : ∀ y, y ∈ Lat D d.lattice ↔ y ∈ d.lattice := fun y => by
    rw [← SetLike.mem_coe, lat_eq_of_stable D d.lattice hstab]
  obtain ⟨hadj, -, hint, ⟨x0, y0, hx0, hy0, hbig⟩, -⟩ := hF D d.lattice hT
  set c := formScale D d.lattice
  have hint' : ∀ x ∈ Lat D d.lattice, ∀ y ∈ Lat D d.lattice, ‖D.β (c x) y‖ ≤ 1 :=
    fun x hx y hy => hint x ((hLat x).mp hx) y ((hLat y).mp hy)
  have hx0L : lam D x0 ∈ Lat D d.lattice := (hLat _).mpr hx0
  have hy0L : y0 ∈ Lat D d.lattice := (hLat _).mpr hy0
  refine ⟨Submodule.Quotient.mk ⟨lam D x0, hx0L⟩, Submodule.Quotient.mk ⟨y0, hy0L⟩, ?_⟩
  have hlift : ∀ a : Lat D d.lattice, ∃ u ∈ Lat D d.lattice,
      residueLift D d.lattice (Submodule.Quotient.mk a : Residue D d.lattice 1) = a + lam D u := by
    intro a
    have e : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk a :
        Residue D d.lattice 1)) : Residue D d.lattice 1) = Submodule.Quotient.mk a :=
      Quotient.out_eq _
    rw [Submodule.Quotient.eq, mem_lamLat_iff] at e
    obtain ⟨w, hw⟩ := e
    refine ⟨w, w.2, ?_⟩
    unfold residueLift
    have e2 : ((Quotient.out (Submodule.Quotient.mk a : Residue D d.lattice 1) :
        Lat D d.lattice) : SpaceP D.p D.n) - a = lam D w := by
      rw [← Submodule.coe_sub, hw, pow_one]
    rw [← e2]
    abel
  obtain ⟨u, hu, hue⟩ := hlift ⟨lam D x0, hx0L⟩
  obtain ⟨v, hv, hve⟩ := hlift ⟨y0, hy0L⟩
  have hcZ : Commute c D.Z :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hadj (Commute.refl D.Z)).symm
  have hZp := Z_pow_p D
  have hp1 : 1 ≤ D.p := (Fact.out : D.p.Prime).one_lt.le
  unfold residueForm scaledForm
  rw [hue, hve]
  change toZModP D.p ((D.p : ℚ_[D.p]) * D.β (c (Ring.inverse (lam D) (lam D x0 + lam D u)))
    (y0 + lam D v)) ≠ 0
  have hinvl : Ring.inverse (lam D) (lam D (x0 + u)) = x0 + u := by
    have h : Ring.inverse (lam D) * lam D = 1 := Ring.inverse_mul_cancel _ isUnit_lam
    exact congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f (x0 + u)) h
  rw [← map_add, hinvl]
  have e1 : D.Z (c ((D.Z ^ (D.p - 1)) x0)) = c x0 := by
    have h1 : D.Z (c ((D.Z ^ (D.p - 1)) x0)) = c (D.Z ((D.Z ^ (D.p - 1)) x0)) := by
      show (D.Z * c) _ = (c * D.Z) _
      rw [hcZ.eq]
    have e0 : D.Z ((D.Z ^ (D.p - 1)) x0) = x0 := by
      rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel hp1, hZp, one_apply_eq_self]
    rw [h1, e0]
  have hinv : D.β (c x0) (D.Z v) = D.β (c ((D.Z ^ (D.p - 1)) x0)) v := by
    rw [← e1, D.invariant]
  have h2 : D.β (c x0) (lam D v) = D.β (c ((D.Z ^ (D.p - 1) - 1) x0)) v := by
    rw [lam, LinearMap.sub_apply, one_apply_eq_self, map_sub (D.β (c x0)), hinv,
      LinearMap.sub_apply, one_apply_eq_self, map_sub c, map_sub D.β, LinearMap.sub_apply]
  have hsplit : D.β (c (x0 + u)) (y0 + lam D v) = D.β (c x0) y0 +
      (D.β (c ((D.Z ^ (D.p - 1) - 1) x0)) v + D.β (c u) (y0 + lam D v)) := by
    rw [map_add c, map_add D.β, LinearMap.add_apply, map_add (D.β (c x0)), h2]
    abel
  have hW : D.p • x0 = -(lamComplement D (lam D x0)) := by
    have e := congrArg (fun f : Module.End ℚ_[D.p] (SpaceP D.p D.n) => f x0)
      (nsmul_one_eq_neg_lam_mul D)
    simp only [LinearMap.smul_apply, one_apply_eq_self, LinearMap.neg_apply] at e
    rw [e, (lam_commute_lamComplement D).eq, mul_apply_eq_comp]
  have hpx0 : D.p • x0 ∈ Lat D d.lattice := by
    rw [hW]
    exact neg_mem (lamComplement_mem D d.lattice _ hx0L)
  have hmain : ‖(D.p : ℚ_[D.p]) * D.β (c x0) y0‖ = 1 := by
    refine norm_eq_one_of_bounds hbig ?_
    have e : (D.p : ℚ_[D.p]) * D.β (c x0) y0 = D.β (c (D.p • x0)) y0 := by
      rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    rw [e]
    exact hint' _ hpx0 _ hy0L
  have hm1 : (D.Z ^ (D.p - 1) - 1) x0 ∈ Lat D d.lattice := by
    rw [Z_pow_sub_one_eq, mul_apply_eq_comp]
    exact sum_Z_pow_mem D d.lattice _ _ hx0L
  have hr : ‖D.β (c ((D.Z ^ (D.p - 1) - 1) x0)) v + D.β (c u) (y0 + lam D v)‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le (hint' _ hm1 _ hv)
      (hint' _ hu _ (add_mem hy0L (lat_lam D d.lattice v hv))))
  have hp : (1 : ℝ) < D.p := by exact_mod_cast (Fact.out : D.p.Prime).one_lt
  have hw : ‖(D.p : ℚ_[D.p]) *
      (D.β (c ((D.Z ^ (D.p - 1) - 1) x0)) v + D.β (c u) (y0 + lam D v))‖ < 1 := by
    rw [norm_mul, Padic.norm_p]
    have : (D.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ D.p), norm_nonneg
      (D.β (c ((D.Z ^ (D.p - 1) - 1) x0)) v + D.β (c u) (y0 + lam D v))]
  rw [hsplit, mul_add]
  apply toZModP_ne_zero
  rw [Padic.add_eq_max_of_ne (by rw [hmain]; exact (ne_of_gt hw)), hmain]
  exact max_eq_left hw.le

end B0199.Moment.Cube
