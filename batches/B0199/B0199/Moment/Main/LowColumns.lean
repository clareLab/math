module

public import B0199.Moment.Main.LevelColumns
public import B0198.RamifiedCharacters.Arithmetic.GaloisCompletion
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

theorem stable_Z_pow {T : Set (SpaceP D.p D.n)} (hZ : ∀ x ∈ T, D.Z x ∈ T) (i : ℕ) :
    ∀ x ∈ T, (D.Z ^ i) x ∈ T := by
  induction i with
  | zero => intro x hx; simpa using hx
  | succ i ih =>
    intro x hx
    rw [pow_succ', mul_apply_eq_comp]
    exact hZ _ (ih x hx)

theorem lat_subset {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (Lat D T : Set (SpaceP D.p D.n)) ⊆ T := by
  obtain ⟨⟨M, rfl⟩, hρ, hZ⟩ := hT
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, g, x, hx, rfl⟩ := hy
    exact stable_Z_pow hZ i _ (hρ g x hx)
  | zero => exact ⟨0, fun i => by simp, map_zero M⟩
  | add y z _ _ hy hz => exact B0198.RamifiedCharacters.lattice_add_mem M hy hz
  | smul a y _ hy =>
    rw [← algebraMap_smul ℚ_[D.p] a y]
    exact B0198.RamifiedCharacters.lattice_smul_mem M a.norm_le_one hy

theorem lat_eq {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    (Lat D T : Set (SpaceP D.p D.n)) = T :=
  Set.Subset.antisymm (lat_subset hT) fun _ hx => mem_lat_of_mem D T hx

theorem isCompact_lat {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsCompact (Lat D T : Set (SpaceP D.p D.n)) := by
  rw [lat_eq hT]
  obtain ⟨⟨M, rfl⟩, -, -⟩ := hT
  have hb : {x : SpaceP D.p D.n | ∀ i, ‖x i‖ ≤ 1} =
      Set.univ.pi fun _ => Metric.closedBall (0 : ℚ_[D.p]) 1 := by
    ext x
    simp [Set.mem_pi]
  rw [hb]
  refine IsCompact.image (isCompact_univ_pi fun _ => isCompact_closedBall 0 1) ?_
  exact M.toLinearMap.continuous_of_finiteDimensional

theorem residue_finite {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (k : ℕ) : Finite (Residue D T k) := by
  classical
  obtain ⟨t, ht⟩ := (isCompact_lat hT).elim_finite_subcover
    (fun y : Lat D T => {x : SpaceP D.p D.n | x - y ∈ latPow D T k})
    (fun y => (isOpen_latPow D T hT k).preimage (continuous_id.sub continuous_const))
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, by simp⟩)
  have hrep : ∀ r : Residue D T k, ∃ y : t, ((Classical.choose (exists_toResidue T k r) :
      Lat D T) : SpaceP D.p D.n) - ((y : Lat D T) : SpaceP D.p D.n) ∈ latPow D T k := by
    intro r
    have h := ht (Classical.choose (exists_toResidue T k r)).2
    simp only [Set.mem_iUnion] at h
    obtain ⟨y, hy, hm⟩ := h
    exact ⟨⟨y, hy⟩, hm⟩
  refine Finite.of_injective (fun r => Classical.choose (hrep r)) fun r r' e => ?_
  have h1 := Classical.choose_spec (hrep r)
  have h2 := Classical.choose_spec (hrep r')
  simp only at e
  rw [e] at h1
  rw [← Classical.choose_spec (exists_toResidue T k r),
    ← Classical.choose_spec (exists_toResidue T k r'), toResidue_eq_iff]
  have h := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at h

theorem residueAct_toResidue (T : Set (SpaceP D.p D.n)) (k : ℕ) (g : Gal(D.L/D.F))
    (y : Lat D T) :
    residueAct D T k g (toResidue T k y) = toResidue T k ⟨D.ρ g y, lat_rho D T g y y.2⟩ := rfl

theorem eventually_residueAct_eq {T : Set (SpaceP D.p D.n)}
    (hT : IsStableLatticeP D.p D.ρ D.Z T) (k : ℕ) :
    ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)), ∀ x : Residue D T k, residueAct D T k g x = x := by
  have := residue_finite hT k
  rw [Filter.eventually_all]
  intro x
  obtain ⟨y, rfl⟩ := exists_toResidue T k x
  have hc : Continuous fun g : Gal(D.L/D.F) => D.ρ g (y : SpaceP D.p D.n) - y :=
    (D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  have hmem : D.ρ 1 (y : SpaceP D.p D.n) - y ∈ latPow D T k := by simp
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    ((isOpen_latPow D T hT k).mem_nhds hmem)] with g hg
  rw [residueAct_toResidue, toResidue_eq_iff]
  exact hg

theorem eventually_fixes_zeta :
    ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)), g (zetaL D : D.L) = (zetaL D : D.L) := by
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := D.F) (zetaL D : D.L)).mem_nhds
    (Subgroup.one_mem _)] with g hg
  exact MulAction.mem_stabilizer_iff.mp hg

theorem isOpen_fixingSubgroup_residualField {T : Set (SpaceP D.p D.n)}
    (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    IsOpen ((residualField D T).fixingSubgroup : Set Gal(D.L/D.F)) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  filter_upwards [eventually_residueAct_eq hT 1, eventually_fixes_zeta] with g hg hgz
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ x).1 hx g (Subgroup.subset_closure ⟨hg, hgz⟩)

theorem lowColumn_finite {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T) :
    {v | IsLowColumn D T v}.Finite := by
  have : IsGalois D.F D.L := {}
  have : Finite (Residue D T 1) := residue_finite hT 1
  have : Finite (Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_fixingSubgroup_residualField hT)
  obtain ⟨R, -, hR⟩ := B0198.RamifiedCharacters.finite_transversal
    (residualField D T).fixingSubgroup
  refine Set.Finite.of_finite_image (f := fun v (r : R) => v r) (Set.toFinite _) ?_
  intro v hv v' hv' h
  funext g
  obtain ⟨r, hr, k, rfl⟩ := hR g
  rw [hv.2.2 r k k.2, hv'.2.2 r k k.2]
  exact congrFun h ⟨r, hr⟩

theorem lowColumns_spec {T : Set (SpaceP D.p D.n)} (hT : IsStableLatticeP D.p D.ρ D.Z T)
    (v : Gal(D.L/D.F) → Residue D T 1) : v ∈ lowColumns D T ↔ IsLowColumn D T v :=
  Classical.epsilon_spec (p := fun s : Finset (Gal(D.L/D.F) → Residue D T 1) =>
    ∀ v, v ∈ s ↔ IsLowColumn D T v)
    ⟨(lowColumn_finite hT).toFinset, fun _ => (lowColumn_finite hT).mem_toFinset⟩ v

theorem column_isLowColumn (d : LowDatum D) : IsLowColumn D d.lattice d.column :=
  (lowColumns_spec (lattice_stable d) _).1 d.1.2.2

end B0199.Moment
