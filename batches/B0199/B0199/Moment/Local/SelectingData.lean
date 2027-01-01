module

public import B0199.Moment.Local.Candidates

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

@[expose] def εstar {m : ℕ} (s : Cube.Position m) (ν : Bool) : Algebra.Cube (Cube.Position m) :=
  fun t => if t = s then ν else false

theorem εstar_self {m : ℕ} (s : Cube.Position m) (ν : Bool) : εstar s ν s = ν := by
  simp [εstar]

section Selecting

variable (Q : Cube.CubeData D d m) (s : Cube.Position m) (ν : Bool)

theorem chi_sel_eq {ε : Algebra.Cube (Cube.Position m)} (hε : ε s = ν) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl (Q.cand s ν))) :
    (Q.χ ε).1 g = (Q.χ (εstar s ν)).1 g := by
  apply Multiplicative.toAdd.injective
  rw [chi_cand Q s ν ε hg, chi_cand Q s ν (εstar s ν) hg, hε, εstar_self]

theorem twist_sel_eq {ε : Algebra.Cube (Cube.Position m)} (hε : ε s = ν) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl (Q.cand s ν))) :
    twistP D.p D.ρ D.Z (Q.χ ε).1 g = twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g := by
  unfold twistP
  rw [chi_sel_eq Q s ν hε hg]

theorem gamma_ne_zero : (Q.γ s) ≠ 0 := Q.γ_ne s

theorem Z_pow_sub_one_dvd {a γ : ℕ} (hγ : (γ : ZMod D.p) ≠ 0) :
    ∃ P : Module.End ℚ_[D.p] (SpaceP D.p D.n), Commute P (lam D) ∧
      (∀ y ∈ Lat D d.lattice, P y ∈ Lat D d.lattice) ∧
      D.Z ^ a - 1 = P * (D.Z ^ γ - 1) := by
  have : Fact D.p.Prime := inferInstance
  set k := ((a : ZMod D.p) * (γ : ZMod D.p)⁻¹).val with hk
  refine ⟨∑ j ∈ range k, D.Z ^ (γ * j), ?_, ?_, ?_⟩
  · refine Commute.sum_left _ _ _ fun j _ => ?_
    exact ((Commute.refl D.Z).sub_right (Commute.one_right D.Z)).pow_left _
  · intro y hy
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => lat_Z_pow D d.lattice _ y hy
  · have hgk : D.Z ^ (γ * k) = D.Z ^ a := by
      apply Z_pow_congr
      push_cast
      rw [hk, ZMod.natCast_zmod_val, mul_comm, mul_assoc, inv_mul_cancel₀ hγ, mul_one]
    have e : (∑ j ∈ range k, D.Z ^ (γ * j)) * (D.Z ^ γ - 1) = D.Z ^ (γ * k) - 1 := by
      rw [show (∑ j ∈ range k, D.Z ^ (γ * j)) = ∑ j ∈ range k, (D.Z ^ γ) ^ j from
        sum_congr rfl fun j _ => pow_mul _ _ _, pow_mul]
      exact geom_sum_mul (D.Z ^ γ) k
    rw [e, hgk]

theorem coboundary_unique {δ : SpaceP D.p D.n} (hδ : lam D δ ∈ Lat D d.lattice)
    (hτ : twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 (selTau D (Q.cand s ν)) δ - δ ∈
      latPow D d.lattice (m - 1))
    {g : Gal(D.L/D.F)} (hg : g ∈ decomposition D.L (.inl (Q.cand s ν))) :
    twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g δ - δ ∈ latPow D d.lattice (m - 1) := by
  have hm := Q.three_le
  have split : ∀ h ∈ decomposition D.L (.inl (Q.cand s ν)),
      twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 h δ - δ -
        (D.Z ^ (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 h)).val - 1) δ ∈
        latPow D d.lattice (m - 1) := by
    intro h hh
    have e : twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 h δ - δ -
        (D.Z ^ (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 h)).val - 1) δ =
        (D.Z ^ (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 h)).val) (D.ρ h δ - δ) := by
      rw [twistP, mul_apply_eq_comp, LinearMap.sub_apply, map_sub, one_apply_eq_self]
      abel
    rw [e]
    exact latPow_map D d.lattice (lat_Z_pow D d.lattice _) ((Commute.refl D.Z).sub_right
      (Commute.one_right D.Z) |>.pow_left _) _ _
      (latPow_mono D d.lattice (by omega) (kprime_rho_frac (cand_decomposition Q s ν hh) hδ))
  have hγτ := split _ (cand_tau_mem Q s ν)
  have hZγ : (D.Z ^ (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 (selTau D (Q.cand s ν)))).val - 1)
      δ ∈ latPow D d.lattice (m - 1) := by
    have h := sub_mem hτ hγτ
    rwa [sub_sub_cancel] at h
  have hγne : (((Multiplicative.toAdd ((Q.χ (εstar s ν)).1 (selTau D (Q.cand s ν)))).val : ℕ) :
      ZMod D.p) ≠ 0 := by
    rw [ZMod.natCast_zmod_val, chi_tau, εstar_self]
    simp only [↓reduceIte]
    exact Q.γ_ne s
  obtain ⟨P, hPc, hPL, hPe⟩ := Z_pow_sub_one_dvd (d := d)
    (a := (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 g)).val) hγne
  have hZa : (D.Z ^ (Multiplicative.toAdd ((Q.χ (εstar s ν)).1 g)).val - 1) δ ∈
      latPow D d.lattice (m - 1) := by
    rw [hPe, mul_apply_eq_comp]
    exact latPow_map D d.lattice hPL hPc _ _ hZγ
  have h := add_mem (split g hg) hZa
  rwa [sub_add_cancel] at h

end Selecting

end B0199.Moment.Local
