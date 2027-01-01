module

public import B0198.Moment.Local.ResidueTopology
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCoboundary
public import B0198.RamifiedCharacters.Arithmetic.DecompositionByFrobenius
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment Topology
open scoped Pointwise

variable {D : Datum} {T : Set (Space D.n)}

theorem exists_two_mul_of_near (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n)
    (hM : T = M '' integralPoints D.n) (g : Gal(D.L/D.F))
    (hg : ∀ i j, ‖(M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 : Space D.n) j‖ ≤ 2⁻¹)
    {y : Space D.n} (hy : y ∈ T) : ∃ t ∈ T, D.ρ g y - y = t + t := by
  classical
  subst hM
  obtain ⟨x, hx, rfl⟩ := hy
  set A : Space D.n →ₗ[ℚ_[2]] Space D.n :=
    M.symm.toLinearMap ∘ₗ D.ρ g ∘ₗ M.toLinearMap - LinearMap.id with hA
  set w := A x with hw
  have hwj : ∀ j, ‖w j‖ ≤ 2⁻¹ := by
    intro j
    rw [hw, LinearMap.pi_apply_eq_sum_univ A x, Finset.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num) fun i _ => ?_
    have hsingle : (fun k => if i = k then (1 : ℚ_[2]) else 0) = Pi.single i 1 := by
      ext k
      by_cases h : i = k
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hsingle, Pi.smul_apply, smul_eq_mul, norm_mul]
    have hA' : A (Pi.single i 1) = M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 := by
      simp [hA]
    rw [hA']
    calc ‖x i‖ * ‖(M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 : Space D.n) j‖
          ≤ 1 * 2⁻¹ := mul_le_mul (hx i) (hg i j) (norm_nonneg _) zero_le_one
      _ = 2⁻¹ := one_mul _
  refine ⟨M ((2 : ℚ_[2])⁻¹ • w), ⟨(2 : ℚ_[2])⁻¹ • w, fun j => ?_, rfl⟩, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [h2]
    have := hwj j
    linarith
  · have h : (2 : ℚ_[2])⁻¹ + 2⁻¹ = 1 := by norm_num
    rw [← map_add, ← add_smul, h, one_smul, hw]
    simp [hA]

theorem isOpen_closure_residual (hT : IsStableLattice D.ρ T) :
    IsOpen (Subgroup.closure {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1}
      : Set Gal(D.L/D.F)) := by
  classical
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  set O : Set Gal(D.L/D.F) := ⋂ i, ⋂ j, (fun g : Gal(D.L/D.F) =>
    (M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 : Space D.n) j) ⁻¹'
      Metric.closedBall 0 2⁻¹ with hO
  have hcont : ∀ i j, Continuous fun g : Gal(D.L/D.F) =>
      (M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 : Space D.n) j := by
    intro i j
    have h1 : Continuous fun g : Gal(D.L/D.F) => D.ρ g (M (Pi.single i 1)) :=
      D.cont.comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous (M.symm : Space D.n → Space D.n) :=
      LinearMap.continuous_of_finiteDimensional (M.symm : Space D.n →ₗ[ℚ_[2]] Space D.n)
    exact (continuous_apply j).comp ((h2.comp h1).sub continuous_const)
  have hOopen : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (IsUltrametricDist.isOpen_closedBall (0 : ℚ_[2]) (by norm_num)).preimage (hcont i j)
  have h1O : (1 : Gal(D.L/D.F)) ∈ O := by
    simp only [hO, Set.mem_iInter, Set.mem_preimage]
    intro i j
    simp
  have hsub : O ⊆ Subgroup.closure
      {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1} := by
    intro g hg
    refine Subgroup.subset_closure ?_
    show ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1
    intro y hy
    have hg' : ∀ i j,
        ‖(M.symm (D.ρ g (M (Pi.single i 1))) - Pi.single i 1 : Space D.n) j‖ ≤ 2⁻¹ := by
      intro i j
      have := Set.mem_iInter.mp (Set.mem_iInter.mp hg i) j
      simpa [Metric.mem_closedBall, dist_zero_right] using this
    obtain ⟨t, ht, he⟩ := exists_two_mul_of_near M hM g hg' ((mem_lat_iff hT).mp hy)
    refine AddSubgroup.mem_map.mpr ⟨t, AddSubgroup.subset_closure ht, ?_⟩
    rw [he]
    show (2 ^ 1 : ℕ) • t = t + t
    rw [pow_one, two_nsmul]
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hOopen.mem_nhds h1O) hsub)

theorem finiteDimensional_of_isOpen {H : Subgroup Gal(D.L/D.F)}
    (hH : IsOpen (H : Set Gal(D.L/D.F))) :
    FiniteDimensional D.F (IntermediateField.fixedField H) := by
  have : IsGalois D.F D.L := {}
  exact (InfiniteGalois.isOpen_iff_finite _).mp
    (Subgroup.isOpen_mono (fun g hg x => x.2 ⟨g, hg⟩) hH)

theorem finiteDimensional_residualField (hT : IsStableLattice D.ρ T) :
    FiniteDimensional D.F (residualField D T) :=
  finiteDimensional_of_isOpen (isOpen_closure_residual hT)

theorem fixingSubgroup_fixedField_of_isOpen {H : Subgroup Gal(D.L/D.F)}
    (hH : IsOpen (H : Set Gal(D.L/D.F))) : (IntermediateField.fixedField H).fixingSubgroup = H := by
  have : IsGalois D.F D.L := {}
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, Subgroup.isClosed_of_isOpen _ hH⟩

theorem residueAction_eq_self_of_mem (hT : IsStableLattice D.ρ T) {g : Gal(D.L/D.F)}
    (hg : g ∈ (residualField D T).fixingSubgroup) (x : Residue D T 1) :
    residueAction D T 1 g x = x := by
  have e := fixingSubgroup_fixedField_of_isOpen (isOpen_closure_residual hT)
  have hg' : g ∈ Subgroup.closure
      {g : Gal(D.L/D.F) | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1} := by
    rw [← e]
    exact hg
  clear hg e
  rw [residueAction_eq hT.2 1]
  induction hg' using Subgroup.closure_induction generalizing x with
  | mem h hh =>
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change toResidue D T 1 ⟨D.ρ h y, _⟩ = toResidue D T 1 y
    rw [toResidue_eq_iff]
    have := neg_mem (hh y y.2)
    rwa [neg_sub] at this
  | one => exact residueHom_one hT.2 1 x
  | mul a b _ _ iha ihb => rw [residueHom_mul, ihb, iha]
  | inv a _ iha =>
    calc residueHom hT.2 1 a⁻¹ x
        = residueHom hT.2 1 a (residueHom hT.2 1 a⁻¹ x) := (iha _).symm
      _ = x := by rw [← residueHom_mul, mul_inv_cancel, residueHom_one]

theorem inertia_le_residualField {q : PrimeIdeal D.F} (hq : q ∉ D.S) (T : Set (Space D.n))
    (Q : Ideal (𝓞 D.L)) (pr : Q.IsPrime) (lies : Q.LiesOver q.asIdeal) :
    Q.inertia Gal(D.L/D.F) ≤ (residualField D T).fixingSubgroup := by
  intro g hg
  have hρ : D.ρ g = 1 := D.unram q hq Q pr lies g hg
  refine (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
    (Subgroup.subset_closure ?_)
  intro y _
  simp [hρ]

theorem residue_finite (hT : IsStableLattice D.ρ T) : Finite (Residue D T 1) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  have hc : IsCompact T := by
    rw [hM]
    have h1 : IsCompact (integralPoints D.n) := by
      have e : integralPoints D.n = Set.pi Set.univ fun _ => Metric.closedBall (0 : ℚ_[2]) 1 := by
        ext x
        simp [integralPoints]
      rw [e]
      exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    exact h1.image (LinearMap.continuous_of_finiteDimensional (M : Space D.n →ₗ[ℚ_[2]] Space D.n))
  have e : (Lat D T : Set (Space D.n)) = T := Set.ext fun y => mem_lat_iff hT
  have : CompactSpace (Lat D T) := isCompact_iff_compactSpace.mp (by rw [e]; exact hc)
  have ho : IsOpen ((scaled D T 1).addSubgroupOf (Lat D T) : Set (Lat D T)) :=
    (AddSubgroup.isOpen_of_mem_nhds _ (scaled_mem_nhds hT 1)).preimage continuous_subtype_val
  exact AddSubgroup.quotient_finite_of_isOpen _ ho

theorem lowColumn_finite (hT : IsStableLattice D.ρ T) : {v | IsLowColumn D T v}.Finite := by
  have : Finite (Residue D T 1) := residue_finite hT
  have : FiniteDimensional D.F (residualField D T) := finiteDimensional_residualField hT
  have : Finite (Gal(D.L/D.F) ⧸ (residualField D T).fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ (residualField D T).fixingSubgroup_isOpen
  refine Set.Finite.of_finite_image (f := fun v (c : Gal(D.L/D.F) ⧸
    (residualField D T).fixingSubgroup) => v c.out) (Set.toFinite _) ?_
  intro v hv v' hv' h
  replace hv : IsLowColumn D T v := hv
  replace hv' : IsLowColumn D T v' := hv'
  funext g
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (residualField D T).fixingSubgroup g
  have h1 := congrFun h (QuotientGroup.mk g)
  simp only [hk] at h1
  rwa [hv.2.2 g k k.2, hv'.2.2 g k k.2] at h1

theorem lowColumns_spec (hT : IsStableLattice D.ρ T) (v : Gal(D.L/D.F) → Residue D T 1) :
    v ∈ lowColumns D T ↔ IsLowColumn D T v :=
  Classical.epsilon_spec (p := fun s : Finset (Gal(D.L/D.F) → Residue D T 1) =>
    ∀ v, v ∈ s ↔ IsLowColumn D T v)
    ⟨(lowColumn_finite hT).toFinset, fun _ => (lowColumn_finite hT).mem_toFinset⟩ v

theorem column_isLowColumn (d : LowDatum D) : IsLowColumn D d.lattice d.column :=
  (lowColumns_spec (lowDatum_stable d) _).1 d.2.2

theorem residueAction_one (hT : IsStableLattice D.ρ T) (x : Residue D T 1) :
    residueAction D T 1 1 x = x := by
  rw [residueAction_eq hT.2 1]
  exact residueHom_one hT.2 1 x

theorem column_one (d : LowDatum D) : d.column 1 = 0 := by
  have h := (column_isLowColumn d).2.1 1 1
  rw [mul_one, residueAction_one (lowDatum_stable d)] at h
  exact add_left_cancel (a := d.column 1) (by rw [add_zero]; exact h.symm)

theorem column_eq_zero_of_mem (d : LowDatum D) {h : Gal(D.L/D.F)}
    (hh : h ∈ (residualField D d.lattice).fixingSubgroup) : d.column h = 0 := by
  have e := (column_isLowColumn d).2.2 1 h hh
  rw [one_mul, column_one] at e
  exact e

theorem selPhi_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) :
    IsFrobenius L p (primeAbove L p) (selPhi L p) ∧ selPhi L p ∈ decomposition L (.inl p) := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨φ, hφ⟩ := B0198.RamifiedCharacters.absolute_frobenius F L p (primeAbove L p)
    over.1 over.2
  exact Classical.epsilon_spec (p := fun φ : Gal(L/F) => IsFrobenius L p (primeAbove L p) φ ∧
    φ ∈ decomposition L (.inl p))
    ⟨φ, hφ, B0198.RamifiedCharacters.frobenius_mem_stabilizer p _ over.1 over.2 φ hφ⟩

theorem selTau_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) (odd : (2 : 𝓞 F) ∉ p.asIdeal) :
    selTau L p ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ b : F, ∃ y : L, y ^ 2 = algebraMap F L b ∧ selTau L p y ≠ y := by
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨τ, b, y, hy, hm⟩ :=
    (B0198.RamifiedCharacters.inertia_generator F L p (primeAbove L p) odd over.1 over.2).1
  exact Classical.epsilon_spec (p := fun τ : Gal(L/F) =>
    τ ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) ⟨τ.val, τ.2, b, y, hy, hm⟩

theorem stabilizer_le_classField (T : Set (Space D.n)) {p : PrimeIdeal D.F} (hp : p ∉ D.S) :
    MulAction.stabilizer Gal(D.L/D.F) (primeAbove D.L p) ≤
      (IntermediateField.fixedField (Subgroup.closure (insert (selPhi D.L p)
        ((residualField D T).fixingSubgroup : Set Gal(D.L/D.F))))).fixingSubgroup := by
  have : IsGalois D.F D.L := {}
  set H := Subgroup.closure (insert (selPhi D.L p)
    ((residualField D T).fixingSubgroup : Set Gal(D.L/D.F)))
  have hle : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl
  have over := B0198.RamifiedCharacters.primeAbove_spec (L := D.L) p
  intro g hg
  obtain ⟨s, hs, t, ht, rfl⟩ := (B0198.RamifiedCharacters.decomposition_by_frobenius D.F D.L p
    _ over.1 over.2 (selPhi D.L p) (selPhi_spec p).1 g).mp hg
  refine mul_mem (hle (Subgroup.subset_closure (Set.mem_insert_of_mem _
    (inertia_le_residualField hp T _ over.1 over.2 hs)))) ?_
  refine Subgroup.topologicalClosure_minimal _ ?_
    (InfiniteGalois.fixingSubgroup_isClosed _) ht
  exact Subgroup.zpowers_le.mpr (hle (Subgroup.subset_closure (Set.mem_insert _ _)))

end B0198.Moment.Local
