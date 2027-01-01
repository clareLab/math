module

public import B0199.Moment.Local.SelectingData

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Faces

variable (Q : Cube.CubeData D d m) (s : Cube.Position m) (ν : Bool)

theorem sel_ramified {ε : Algebra.Cube (Cube.Position m)} (hε : ε s = ν) :
    ramifiedAt D.p D.L (Q.χ ε) (Q.cand s ν) := by
  refine ⟨selTau D (Q.cand s ν), (cand_tau Q s ν).1, fun h => ?_⟩
  have e := chi_tau Q s ν ε
  rw [h, toAdd_one, hε] at e
  simp only [↓reduceIte] at e
  exact Q.γ_ne s e.symm

theorem sel_data (hAC : Main.LevelColumnsP) :
    ∃ w : SpaceP D.p D.n, lam D w ∈ Lat D d.lattice ∧
      ∃ hw : ∀ g : decomposition D.L (.inl (Q.cand s ν)),
        twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w - w ∈ Lat D d.lattice,
      ∀ ε, ε s = ν → ∀ g : decomposition D.L (.inl (Q.cand s ν)),
        Q.c ε g.1 = Submodule.Quotient.mk ⟨_, hw g⟩ := by
  have hm := Q.three_le
  have hdesc : ∀ ε, ε s = ν → ∃ w : SpaceP D.p D.n, lam D w ∈ Lat D d.lattice ∧
      ∃ hw : ∀ g : decomposition D.L (.inl (Q.cand s ν)),
        twistP D.p D.ρ D.Z (Q.χ ε).1 g w - w ∈ Lat D d.lattice,
      ∀ g, Q.c ε g.1 = Submodule.Quotient.mk (p := lamLat D d.lattice (m - 1)) ⟨_, hw g⟩ :=
    fun ε hε => ((hAC D d (m - 1) (by omega) (Q.χ ε)).2.2.2.2 (Q.cand s ν)
      (Q.cand_not_bad s ν) (sel_ramified Q s ν hε) _).mp ((Q.c_mem ε).2.2 _)
  obtain ⟨w, hwL, hw, hwc⟩ := hdesc (εstar s ν) (εstar_self s ν)
  refine ⟨w, hwL, hw, fun ε hε g => ?_⟩
  obtain ⟨w', hw'L, hw', hw'c⟩ := hdesc ε hε
  have htw : ∀ h : decomposition D.L (.inl (Q.cand s ν)),
      twistP D.p D.ρ D.Z (Q.χ ε).1 h.1 = twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 h.1 :=
    fun h => twist_sel_eq Q s ν hε h.2
  set τ : decomposition D.L (.inl (Q.cand s ν)) := ⟨_, cand_tau_mem Q s ν⟩
  have hct : Q.c ε τ.1 = Q.c (εstar s ν) τ.1 := by
    have h := Q.c_tame s ε (εstar s ν)
    rw [hε, εstar_self] at h
    exact h
  have hδL : lam D (w' - w) ∈ Lat D d.lattice := by
    rw [map_sub]
    exact sub_mem hw'L hwL
  have hδτ : twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 τ.1 (w' - w) - (w' - w) ∈
      latPow D d.lattice (m - 1) := by
    have h := hct
    rw [hw'c τ, hwc τ, mk_eq_mk_iff] at h
    rw [map_sub]
    have e : twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 τ.1 w' -
        twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 τ.1 w - (w' - w) =
        (twistP D.p D.ρ D.Z (Q.χ ε).1 τ.1 w' - w') -
          (twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 τ.1 w - w) := by
      rw [htw τ]
      abel
    rw [e]
    exact h
  have hδg := coboundary_unique Q s ν hδL hδτ g.2
  rw [hw'c g, mk_eq_mk_iff]
  change twistP D.p D.ρ D.Z (Q.χ ε).1 g.1 w' - w' -
    (twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w - w) ∈ latPow D d.lattice (m - 1)
  rw [htw g]
  rw [map_sub] at hδg
  have e : twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w' - w' -
      (twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w - w) =
      twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w' -
        twistP D.p D.ρ D.Z (Q.χ (εstar s ν)).1 g.1 w - (w' - w) := by abel
  rw [e]
  exact hδg

theorem opp_unramified {ε : Algebra.Cube (Cube.Position m)} (hε : ε s ≠ ν) :
    ∀ k ∈ Cube.inertiaAt D (Q.cand s ν), (Q.χ ε).1 k = 1 := by
  let _ : DistribMulAction Gal(D.L/D.F) (ZMod D.p) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have hpg : IsAddPGroup D.p (ZMod D.p) := fun x => ⟨1, by
    rw [pow_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have hst : ∀ x : ZMod D.p, IsOpen (MulAction.stabilizer Gal(D.L/D.F) x :
      Set Gal(D.L/D.F)) := fun x => by
    have : (MulAction.stabilizer Gal(D.L/D.F) x : Set Gal(D.L/D.F)) = Set.univ := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_univ, iff_true]
      rfl
    rw [this]
    exact isOpen_univ
  obtain ⟨-, -, -, hlem⟩ := tameGeneratorP D (Q.cand s ν) (Q.cand_coprime s ν)
  have h := (hlem (ZMod D.p) hpg hst (fun _ _ => ⟨0, fun _ => rfl⟩)
    (fun g => Multiplicative.toAdd ((Q.χ ε).1 g)) ((Q.χ ε).2.comp _)
    (fun g h => by
      change Multiplicative.toAdd ((Q.χ ε).1 (g * h)) = _ + _
      rw [map_mul, toAdd_mul]
      rfl)
    (by rw [chi_tau Q s ν ε]; simp [hε])).1
  intro k hk
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  exact h k hk

end Faces

end B0199.Moment.Local
