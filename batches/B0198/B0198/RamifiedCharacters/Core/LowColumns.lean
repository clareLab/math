module

public import B0198.RamifiedCharacters.Core.RepresentativeFiniteness
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology

variable {D : Datum}

theorem residue_finite {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    Finite (Residue D T 1) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  exact Finite.of_injective _ (residueCoordinates_injective hT hM)

theorem mem_fixingSubgroup_of_reduction (T : Set (Space D.n)) {g : Gal(D.L/D.F)}
    (hg : ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1) :
    g ∈ (residualField D T).fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ g).2 fun x hx =>
    (IntermediateField.mem_fixedField_iff _ x).1 hx g (Subgroup.subset_closure hg)

theorem isOpen_fixingSubgroup_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    IsOpen ((residualField D T).fixingSubgroup : Set Gal(D.L/D.F)) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hopen : ∀ i : Fin D.n, ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)),
      D.ρ g (M (Pi.single i 1)) - M (Pi.single i 1) ∈ scaled D T 1 := by
    intro i
    have hc : Continuous fun g : Gal(D.L/D.F) =>
        D.ρ g (M (Pi.single i 1)) - M (Pi.single i 1) :=
      (D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    refine hc.continuousAt.preimage_mem_nhds ((isOpen_scaled hT 1).mem_nhds ?_)
    show D.ρ 1 (M (Pi.single i 1)) - M (Pi.single i 1) ∈ scaled D T 1
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  filter_upwards [Filter.eventually_all.2 hopen] with g hg
  refine mem_fixingSubgroup_of_reduction T fun y hy => ?_
  rw [mem_lat_iff hT, hM] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  rw [← Finset.univ_sum_single w, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have e : Pi.single i (w i) = w i • Pi.single i (1 : ℚ_[2]) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [e, map_smul, map_smul, ← smul_sub]
  obtain ⟨t, ht, et⟩ := (mem_scaled_iff 1 _).1 (hg i)
  rw [et, smul_comm]
  exact (mem_scaled_iff 1 _).2 ⟨w i • t, lat_smul hT (hw i) ht, rfl⟩

theorem lowColumn_finite {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    {v | IsLowColumn D T v}.Finite := by
  have : IsGalois D.F D.L := {}
  have : Finite (Residue D T 1) := residue_finite hT
  have : Finite (Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (isOpen_fixingSubgroup_residualField hT)
  obtain ⟨R, -, hR⟩ := finite_transversal (residualField D T).fixingSubgroup
  refine Set.Finite.of_finite_image (f := fun v (r : R) => v r) (Set.toFinite _) ?_
  intro v hv v' hv' h
  funext g
  obtain ⟨r, hr, k, rfl⟩ := hR g
  rw [hv.2.2 r k k.2, hv'.2.2 r k k.2]
  exact congrFun h ⟨r, hr⟩

theorem lowColumns_spec {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (v : Gal(D.L/D.F) → Residue D T 1) : v ∈ lowColumns D T ↔ IsLowColumn D T v :=
  Classical.epsilon_spec (p := fun s : Finset (Gal(D.L/D.F) → Residue D T 1) =>
    ∀ v, v ∈ s ↔ IsLowColumn D T v)
    ⟨(lowColumn_finite hT).toFinset, fun _ => (lowColumn_finite hT).mem_toFinset⟩ v

theorem column_isLowColumn (d : LowDatum D) : IsLowColumn D d.lattice d.column :=
  (lowColumns_spec (lattice_stable d) _).1 d.2.2

theorem residueAction_one (d : LowDatum D) (k : ℕ) (x : Residue D d.lattice k) :
    residueAction D d.lattice k 1 x = x := by
  obtain ⟨y, rfl⟩ := exists_toResidue k x
  rw [residueAction_toResidue (lattice_stable d)]
  congr 1
  apply Subtype.ext
  show D.ρ 1 (y : Space D.n) = y
  rw [map_one, one_apply_eq_self]

theorem column_one (d : LowDatum D) : d.column 1 = 0 := by
  have h := (column_isLowColumn d).2.1 1 1
  rw [mul_one, residueAction_one] at h
  exact add_left_cancel (a := d.column 1) (by rw [add_zero]; exact h.symm)

theorem selTau_mem_inertia (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hodd : ¬ Even (ord p (Quotient.out a))) :
    selTau D.L p ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) := by
  have over := primeAbove_spec (L := D.L) p
  obtain ⟨τ, hτ, hneg⟩ := (ramified_local_condition D.F D.L D.n D.ρ D.S a p D.unram hpS odd
    (fun h => hodd (even_iff_two_dvd.2 h))).1
  have hmove : τ (squareRoot D.L a) ≠ squareRoot D.L a := by
    intro hfix
    have i₀ : Fin D.n := ⟨0, space_dimension_pos D⟩
    have h1 := hneg (Pi.single i₀ 1)
    rw [quadraticCharacter_smul, ite_eq_left_of_eq_true _ _ (eq_true hfix), one_smul,
      D.unram p hpS _ over.1 over.2 τ hτ] at h1
    have h2 : (Pi.single i₀ (1 : ℚ_[2]) : Space D.n) = -Pi.single i₀ 1 := h1
    have h3 := congrFun h2 i₀
    rw [Pi.neg_apply, Pi.single_eq_same] at h3
    norm_num at h3
  exact (Classical.epsilon_spec (p := fun τ : Gal(D.L/D.F) =>
    τ ∈ (primeAbove D.L p).inertia Gal(D.L/D.F) ∧
      ∃ a : D.F, ∃ y : D.L, y ^ 2 = algebraMap D.F D.L a ∧ τ y ≠ y)
    ⟨τ, hτ, (Quotient.out a).val, squareRoot D.L a, squareRoot_sq D.L a, hmove⟩).1

theorem column_selTau (d : LowDatum D) (a : SquareClass D.F) {p : PrimeIdeal D.F}
    (hpS : p ∉ D.S) (odd : (2 : 𝓞 D.F) ∉ p.asIdeal) (hodd : ¬ Even (ord p (Quotient.out a))) :
    d.column (selTau D.L p) = 0 := by
  have hτ := selTau_mem_inertia a hpS odd hodd
  have over := primeAbove_spec (L := D.L) p
  have hker : selTau D.L p ∈ (residualField D d.lattice).fixingSubgroup := by
    refine mem_fixingSubgroup_of_reduction _ fun y _ => ?_
    rw [D.unram p hpS _ over.1 over.2 _ hτ]
    show y - y ∈ scaled D d.lattice 1
    rw [sub_self]
    exact zero_mem _
  have h := (column_isLowColumn d).2.2 1 _ hker
  rw [one_mul] at h
  rw [h, column_one]

end B0198.Moment
