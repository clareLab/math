module

public import B0198.Moment.Arith.Conditions
public import B0198.Moment.Arith.Supports
public import B0198.RamifiedCharacters.Algebra.StableLatticeFiniteness
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField B0198.Moment
open scoped nonZeroDivisors

theorem exists_primes_principal (F K : Type*) [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra F K] :
    ∃ S : Finset (PrimeIdeal F), ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S, ∀ x ∈ p.asIdeal,
        ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap F K (algebraMap (𝓞 F) F x)) ∧
      (I * J).IsPrincipal := by
  classical
  choose J hJ using ClassGroup.mk0_surjective (R := 𝓞 K)
  have hJ0 : ∀ c, (J c : Ideal (𝓞 K)) ≠ ⊥ := fun c => nonZeroDivisors.coe_ne_zero (J c)
  have hne : ∀ c, (J c : Ideal (𝓞 K)).under (𝓞 F) ≠ ⊥ := fun c h =>
    hJ0 c (Ideal.eq_bot_of_under_eq_bot h)
  have hfin : ∀ c, {v : PrimeIdeal F | v.asIdeal ∣ (J c : Ideal (𝓞 K)).under (𝓞 F)}.Finite :=
    fun c => Ideal.finite_factors (hne c)
  refine ⟨Finset.univ.biUnion fun c => (hfin c).toFinset, fun I hI => ?_⟩
  have hI0 : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI
  set c := (ClassGroup.mk0 ⟨I, hI0⟩)⁻¹ with hc
  refine ⟨J c, hJ0 c, fun Q hQ hJQ => ?_, ?_⟩
  · have hQ0 : Q ≠ ⊥ := fun h => hJ0 c (le_bot_iff.mp (h ▸ hJQ))
    let v : PrimeIdeal F := ⟨Q.under (𝓞 F), inferInstance,
      fun h => hQ0 (Ideal.eq_bot_of_under_eq_bot h)⟩
    refine ⟨v, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, (hfin c).mem_toFinset.mpr ?_⟩,
      fun x hx => ⟨algebraMap (𝓞 F) (𝓞 K) x, hx, ?_⟩⟩
    · exact Ideal.dvd_iff_le.mpr (Ideal.comap_mono hJQ)
    · rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F K]
  · have hmem : I * (J c : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ := mul_mem hI0 (J c).2
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have e : (⟨I * (J c : Ideal (𝓞 K)), hmem⟩ : (Ideal (𝓞 K))⁰) = ⟨I, hI0⟩ * J c := rfl
    rw [e, map_mul, hJ, hc, mul_inv_cancel]

theorem finiteDimensional_fixedField_of_isOpen {F L : Type*} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] (H : Subgroup Gal(L/F)) (hH : IsOpen (H : Set Gal(L/F))) :
    FiniteDimensional F (IntermediateField.fixedField H) :=
  (InfiniteGalois.isOpen_iff_finite _).mp
    (Subgroup.isOpen_mono (fun g hg x => x.2 ⟨g, hg⟩) hH)

variable (D : Datum)

theorem isStableLattice_of_mem_lowLattices {T : Set (Space D.n)} (hT : T ∈ lowLattices D) :
    IsStableLattice D.ρ T := by
  have hex : ∃ s : Finset (Set (Space D.n)), (∀ T ∈ s, IsStableLattice D.ρ T) ∧
      ∀ T, IsStableLattice D.ρ T → ∃ T₀ ∈ s, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
        (∀ g x, e (D.ρ g x) = D.ρ g (e x)) ∧ T = e '' T₀ := by
    obtain ⟨s, hs, h1, h2⟩ :=
      B0198.RamifiedCharacters.stable_lattice_finiteness 2 D.n D.ρ D.semisimple
    refine ⟨hs.toFinset, fun T hT => h1 T (hs.mem_toFinset.mp hT), ?_⟩
    rintro T ⟨⟨M, rfl⟩, hst⟩
    obtain ⟨T₀, h₀, e, he, heq⟩ := h2 M hst
    exact ⟨T₀, hs.mem_toFinset.mpr h₀, e, he, heq⟩
  exact (Classical.epsilon_spec hex).1 T hT

theorem mem_integralPoints {n : ℕ} {x : Space n} : x ∈ integralPoints n ↔ ∀ i, ‖x i‖ ≤ 1 :=
  Iff.rfl

theorem mem_of_mem_lat {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) {y : Space D.n}
    (hy : y ∈ Lat D T) : y ∈ T := by
  obtain ⟨⟨M, rfl⟩, -⟩ := hT
  have hy' : y ∈ AddSubgroup.closure (M '' integralPoints D.n) := hy
  refine AddSubgroup.closure_induction (p := fun y _ => y ∈ M '' integralPoints D.n)
    (fun x hx => hx) ⟨0, mem_integralPoints.mpr fun i => by simp, map_zero M⟩ ?_ ?_ hy'
  · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, mem_integralPoints.mpr fun i => ?_, map_add M a b⟩
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans
      (max_le (mem_integralPoints.mp ha i) (mem_integralPoints.mp hb i))
  · rintro _ _ ⟨a, ha, rfl⟩
    exact ⟨-a, mem_integralPoints.mpr fun i => by simpa using mem_integralPoints.mp ha i,
      map_neg M a⟩

theorem exists_two_mul_of_near {T : Set (Space D.n)} (M : Space D.n ≃ₗ[ℚ_[2]] Space D.n)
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
          ≤ 1 * 2⁻¹ :=
          mul_le_mul (mem_integralPoints.mp hx i) (hg i j) (norm_nonneg _) zero_le_one
      _ = 2⁻¹ := one_mul _
  refine ⟨M ((2 : ℚ_[2])⁻¹ • w), ⟨(2 : ℚ_[2])⁻¹ • w, mem_integralPoints.mpr fun j => ?_, rfl⟩,
    ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by
      simpa using Padic.norm_p (p := 2)
    rw [h2]
    have := hwj j
    linarith
  · have h : (2 : ℚ_[2])⁻¹ + 2⁻¹ = 1 := by norm_num
    rw [← map_add, ← add_smul, h, one_smul, hw]
    simp [hA]

theorem isOpen_closure_residual {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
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
    obtain ⟨t, ht, he⟩ := exists_two_mul_of_near D M hM g hg' (mem_of_mem_lat D hT hy)
    refine AddSubgroup.mem_map.mpr ⟨t, AddSubgroup.subset_closure ht, ?_⟩
    rw [he]
    show (2 ^ 1 : ℕ) • t = t + t
    rw [pow_one, two_nsmul]
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hOopen.mem_nhds h1O) hsub)

theorem finiteDimensional_residualField {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) :
    FiniteDimensional D.F (residualField D T) :=
  finiteDimensional_fixedField_of_isOpen _ (isOpen_closure_residual D hT)

theorem finiteDimensional_of_mem_classFields {K : IntermediateField D.F D.L}
    (hK : K ∈ classFields D) : FiniteDimensional D.F K := by
  rcases hK with rfl | ⟨d, γ, rfl⟩
  · infer_instance
  · have := finiteDimensional_residualField D (isStableLattice_of_mem_lowLattices D d.1.2)
    refine finiteDimensional_fixedField_of_isOpen _
      (Subgroup.isOpen_mono ?_ (residualField D d.lattice).fixingSubgroup_isOpen)
    intro h hh
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ hh)

theorem closure_insert_mul {G : Type*} [Group G] (H : Subgroup G) (γ : G) (h : H) :
    Subgroup.closure (insert (γ * h) (H : Set G)) = Subgroup.closure (insert γ (H : Set G)) := by
  apply le_antisymm
  · rw [Subgroup.closure_le, Set.insert_subset_iff]
    refine ⟨mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ h.2)), fun x hx =>
        Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)⟩
  · rw [Subgroup.closure_le, Set.insert_subset_iff]
    refine ⟨?_, fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)⟩
    have hm : γ * h * (h : G)⁻¹ ∈ Subgroup.closure (insert (γ * h) (H : Set G)) :=
      mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        (inv_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ h.2)))
    simpa using hm

theorem classFields_finite : (classFields D).Finite := by
  classical
  have hopen : ∀ d : LowDatum D,
      IsOpen ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F)) := fun d =>
    haveI := finiteDimensional_residualField D (isStableLattice_of_mem_lowLattices D d.1.2)
    (residualField D d.lattice).fixingSubgroup_isOpen
  have hsub : classFields D ⊆ {⊥} ∪ ⋃ d : LowDatum D, Set.range
      (fun c : Gal(D.L/D.F) ⧸ (residualField D d.lattice).fixingSubgroup =>
        IntermediateField.fixedField (Subgroup.closure (insert c.out
          ((residualField D d.lattice).fixingSubgroup : Set Gal(D.L/D.F))))) := by
    rintro K (rfl | ⟨d, γ, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr (Set.mem_iUnion.mpr ⟨d, QuotientGroup.mk γ, ?_⟩)
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (residualField D d.lattice).fixingSubgroup γ
      dsimp only
      rw [hh, closure_insert_mul]
  refine (Set.finite_singleton _).union (Set.finite_iUnion fun d => ?_) |>.subset hsub
  have := Subgroup.quotient_finite_of_isOpen _ (hopen d)
  exact Set.finite_range _

theorem exists_isEnlargedSet : ∃ S' : Finset (PrimeIdeal D.F), IsEnlargedSet D S' := by
  classical
  have hfin := classFields_finite D
  have hS : ∀ K : IntermediateField D.F D.L, ∃ S : Finset (PrimeIdeal D.F), K ∈ classFields D →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
        (∀ Q : Ideal (𝓞 K), Q.IsPrime → J ≤ Q → ∃ p ∈ S, ∀ x ∈ p.asIdeal,
          ∃ y ∈ Q, algebraMap (𝓞 K) K y = algebraMap D.F K (algebraMap (𝓞 D.F) D.F x)) ∧
        (I * J).IsPrincipal := by
    intro K
    by_cases hK : K ∈ classFields D
    · have := finiteDimensional_of_mem_classFields D hK
      have : NumberField K := NumberField.of_module_finite (K := D.F) (L := K)
      obtain ⟨S, hS⟩ := exists_primes_principal D.F K
      exact ⟨S, fun _ => hS⟩
    · exact ⟨∅, fun h => absurd h hK⟩
  choose SK hSK using hS
  have hodd : ∀ d : LowDatum D, (oddSupport D.S (referenceClass d)).Finite := fun d =>
    (oddPrimes_discriminant D.S D.dyadic (referenceClass d)).2.1
  refine ⟨D.S ∪ Finset.univ.biUnion (fun d => (hodd d).toFinset) ∪ hfin.toFinset.biUnion SK,
    ?_, ?_, ?_⟩
  · intro p hp
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
  · intro K hK I hI
    obtain ⟨J, hJ, hQ, hP⟩ := hSK K hK I hI
    refine ⟨J, hJ, fun Q hQp hJQ => ?_, hP⟩
    obtain ⟨p, hp, hx⟩ := hQ Q hQp hJQ
    exact ⟨p, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨K, hfin.mem_toFinset.mpr hK, hp⟩), hx⟩
  · intro d p hp
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, (hodd d).mem_toFinset.mpr hp⟩))

theorem isEnlargedAll : IsEnlargedAll := fun D =>
  Classical.epsilon_spec (exists_isEnlargedSet D)

end B0198.Moment.Arith
