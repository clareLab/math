module

public import B0199.Moment.Local.DeltaEntries

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

section Kprime

@[expose] def residueFixers (T : Set (SpaceP D.p D.n)) (k : ℕ) : Subgroup Gal(D.L/D.F) where
  carrier := {g | ∀ x : Residue D T k, residueAct D T k g x = x}
  mul_mem' := fun {g h} hg hh x => by rw [residueAct_mul_apply, hh, hg]
  one_mem' := fun x => residueAct_one_apply T k x
  inv_mem' := fun {g} hg x => by
    have e := hg (residueAct D T k g⁻¹ x)
    rw [residueAct_inv_apply] at e
    exact e.symm

theorem residueFixers_isOpen {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (k : ℕ) : IsOpen (residueFixers T k : Set Gal(D.L/D.F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [eventually_residueAct_eq hT k] with g hg
  exact hg

theorem kprime_residue {g : Gal(D.L/D.F)} (hg : g ∈ (Kprime d m).fixingSubgroup)
    (x : Residue D d.lattice (m + 3)) : residueAct D d.lattice (m + 3) g x = x := by
  have hT := lattice_stable d
  set G := residueFixers d.lattice (m + 3)
  have hle : IntermediateField.fixedField G ≤ Kprime d m := by
    intro y hy
    rw [Kprime, IntermediateField.mem_fixedField_iff]
    intro h hh
    have hhG : h ∈ G := by
      refine (Subgroup.closure_le G).mpr ?_ hh
      intro k hk
      exact hk.2.1
    exact (IntermediateField.mem_fixedField_iff _ _).mp hy h hhG
  have hgG : g ∈ (IntermediateField.fixedField G).fixingSubgroup := fun y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg y (hle y.2)
  rw [fixingSubgroup_fixedField_of_isOpen (residueFixers_isOpen hT (m + 3))] at hgG
  exact hgG x

theorem kprime_rho {g : Gal(D.L/D.F)} (hg : g ∈ (Kprime d m).fixingSubgroup) {y : SpaceP D.p D.n}
    (hy : y ∈ Lat D d.lattice) : D.ρ g y - y ∈ latPow D d.lattice (m + 3) := by
  have h := kprime_residue hg (Submodule.Quotient.mk ⟨y, hy⟩)
  change (Submodule.Quotient.mk ⟨D.ρ g y, lat_rho D d.lattice g y hy⟩ :
    Residue D d.lattice (m + 3)) = Submodule.Quotient.mk ⟨y, hy⟩ at h
  rw [mk_eq_mk_iff] at h
  exact h

theorem lam_cancel {k : ℕ} {x : SpaceP D.p D.n} (hx : lam D x ∈ latPow D d.lattice (k + 1)) :
    x ∈ latPow D d.lattice k := by
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨y, hy, lam_injective ?_⟩
  change lam D ((lam D ^ k) y) = lam D x
  rw [← e]
  change lam D ((lam D ^ k) y) = (lam D ^ (k + 1)) y
  rw [pow_succ', mul_apply_eq_comp]

theorem kprime_rho_frac {g : Gal(D.L/D.F)} (hg : g ∈ (Kprime d m).fixingSubgroup)
    {w : SpaceP D.p D.n} (hw : lam D w ∈ Lat D d.lattice) :
    D.ρ g w - w ∈ latPow D d.lattice (m + 2) := by
  apply lam_cancel
  have h := kprime_rho hg hw
  rw [map_sub, ← mul_apply_eq_comp (lam D), (rho_commute_lam D g).symm.eq, mul_apply_eq_comp]
  exact h

end Kprime

section Cand

variable (Q : Cube.CubeData D d m) (s : Cube.Position m) (ν : Bool)

theorem cand_decomposition {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl (Q.cand s ν))) : g ∈ (Kprime d m).fixingSubgroup :=
  Q.cand_split s ν g hg

theorem cand_tau : IsNormalisedTame D.p D.F D.L (zetaL D) (Q.cand s ν) (selTau D (Q.cand s ν)) :=
  selTau_spec D _ (Q.cand_coprime s ν)

theorem cand_tau_mem : selTau D (Q.cand s ν) ∈ decomposition D.L (.inl (Q.cand s ν)) :=
  Ideal.inertia_le_stabilizer _ (cand_tau Q s ν).1

theorem chi_cand (ε : Algebra.Cube (Cube.Position m)) {g : Gal(D.L/D.F)}
    (hg : g ∈ decomposition D.L (.inl (Q.cand s ν))) :
    Multiplicative.toAdd ((Q.χ ε).1 g) =
      Multiplicative.toAdd ((Q.χ fun _ => false).1 g) + if ε s then Q.η s g else 0 := by
  classical
  rw [Q.char_eq ε g]
  congr 1
  by_cases hs : ε s = true
  · have hmem : s ∈ Algebra.cornerSet ε := by simpa [Algebra.cornerSet] using hs
    rw [sum_eq_single_of_mem s hmem (fun t _ hts => Q.η_other s t ν (Ne.symm hts) g hg)]
    simp only [hs, ↓reduceIte]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    refine sum_eq_zero fun t ht => ?_
    have hts : s ≠ t := by
      rintro rfl
      exact hs (by simpa [Algebra.cornerSet] using ht)
    exact Q.η_other s t ν hts g hg

theorem chi_tau (ε : Algebra.Cube (Cube.Position m)) :
    Multiplicative.toAdd ((Q.χ ε).1 (selTau D (Q.cand s ν))) =
      if ε s = ν then Q.γ s else 0 := by
  rw [chi_cand Q s ν ε (cand_tau_mem Q s ν), Q.base_inertia s ν]
  have hη := Q.η_inertia s ν
  cases hε : ε s <;> cases ν <;> simp [hη]

end Cand

end B0199.Moment.Local
