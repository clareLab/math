module

public import B0198.Criteria.Selmer.Divisible
public import B0198.Criteria.Selmer.LatticeBasis
public import B0198.Criteria.Selmer.Prufer
public import B0198.Realizations.CrossForms

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Arithmetic B0198.Twists NumberField Topology Filter

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L) (a : SquareClass F)

def coboundaryCocycle
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (x : Space (2 * A.dimension)) : cocycles (twist A.rep (quadraticCharacter L a)) :=
  ⟨fun g => twist A.rep (quadraticCharacter L a) g x - x,
    (continuous_twist A.rep hc a x).sub continuous_const, fun g h => coboundary_identity A a g h x⟩

theorem mk_coboundaryCocycle
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (x : Space (2 * A.dimension)) :
    (Submodule.Quotient.mk (coboundaryCocycle A a hc x) : H1 _) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨x, fun g => rfl⟩

theorem mem_primarySelmerCocycles
    (hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))))
    (u : cocycles (twist A.rep (quadraticCharacter L a)))
    (hu : Submodule.Quotient.mk u ∈ selmer L A.rep A.badPrimes A.localKummer a) :
    u.1 ∈ primarySelmerCocycles A a := by
  refine ⟨⟨isLocallyConstant_mk (isOpen_of_lattice hT.1) u.2.1, fun g h => ?_⟩, fun v => ?_⟩
  · rw [u.2.2 g h]
    simp
  · refine ⟨restriction (decomposition L v) (twist A.rep (quadraticCharacter L a)) _
      (fun _ => rfl) u, Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hu v), 0, fun d => ?_⟩
    show u.1 d - u.1 d - (twist A.rep (quadraticCharacter L a) d 0 - 0) ∈ A.lattice
    simp

set_option maxHeartbeats 1000000 in
theorem corank_primarySelmer
    (hc : Continuous fun p : Gal(L/F) × Space (2 * A.dimension) => A.rep p.1 p.2)
    (hT : IsStableLattice A.rep (A.lattice : Set (Space (2 * A.dimension))))
    (hfin : ∀ v, FiniteDimensional ℚ_[2] (A.localKummer v (localCharacter a v)))
    [FiniteDimensional ℚ_[2] (selmer L A.rep A.badPrimes A.localKummer a)] :
    corank (primarySelmer A a) = A.selmerCorank a := by
  classical
  have : IsGalois F L := {}
  obtain ⟨c0, hc0⟩ := bounded_of_lattice hT.1
  obtain ⟨kT, hkT⟩ := absorbing_of_lattice hT.1
  let Λ : Set (selmer L A.rep A.badPrimes A.localKummer a) :=
    {s | ∃ u : cocycles (twist A.rep (quadraticCharacter L a)),
      Submodule.Quotient.mk u = (s : H1 (twist A.rep (quadraticCharacter L a))) ∧
        ∀ g, u.1 g ∈ A.lattice}
  have h0 : (0 : selmer L A.rep A.badPrimes A.localKummer a) ∈ Λ :=
    ⟨0, by simp, fun g => A.lattice.zero_mem⟩
  have hadd : ∀ x ∈ Λ, ∀ y ∈ Λ, x + y ∈ Λ := by
    rintro x ⟨u, hu, huT⟩ y ⟨w, hw, hwT⟩
    exact ⟨u + w, by rw [Submodule.Quotient.mk_add, hu, hw, Submodule.coe_add],
      fun g => A.lattice.add_mem (huT g) (hwT g)⟩
  have hsmul : ∀ q : ℚ_[2], ‖q‖ ≤ 1 → ∀ x ∈ Λ, q • x ∈ Λ := by
    rintro q hq x ⟨u, hu, huT⟩
    exact ⟨q • u, by rw [Submodule.Quotient.mk_smul, hu, Submodule.coe_smul],
      fun g => smul_mem_of_lattice hT.1 hq (huT g)⟩
  have hbdd : ∀ ℓ : selmer L A.rep A.badPrimes A.localKummer a →ₗ[ℚ_[2]] ℚ_[2],
      ∃ N : ℝ, ∀ x ∈ Λ, ‖ℓ x‖ ≤ N := by
    intro ℓ
    obtain ⟨N, hN⟩ := exists_bound_of_integral (twist A.rep (quadraticCharacter L a))
      (A.lattice : Set (Space (2 * A.dimension))) c0 hc0
      (selmer L A.rep A.badPrimes A.localKummer a) ℓ
    exact ⟨N, fun x ⟨u, hu, huT⟩ => hN x u hu huT⟩
  have habs : ∀ s : selmer L A.rep A.badPrimes A.localKummer a,
      ∃ k : ℕ, (2 : ℚ_[2]) ^ k • s ∈ Λ := by
    intro s
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _
      (s : H1 (twist A.rep (quadraticCharacter L a)))
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (isCompact_range u.2.1).isBounded
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
    refine ⟨kT + j, (2 : ℚ_[2]) ^ (kT + j) • u, ?_, fun g => ?_⟩
    · rw [Submodule.Quotient.mk_smul, hu, Submodule.coe_smul]
    · change (2 : ℚ_[2]) ^ (kT + j) • u.1 g ∈ A.lattice
      rw [pow_add, mul_smul]
      apply hkT
      rw [norm_smul, norm_two_pow]
      have := hC _ ⟨g, rfl⟩
      calc (2 : ℝ)⁻¹ ^ j * ‖u.1 g‖ ≤ (2 : ℝ)⁻¹ ^ j * 2 ^ j := by gcongr; linarith
        _ = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨m, κ, hκ, hli, hexp, hspan⟩ := exists_lattice_basis Λ h0 hadd hsmul hbdd habs
  have hκ' : ∀ j, ∃ u : cocycles (twist A.rep (quadraticCharacter L a)),
      Submodule.Quotient.mk u = (κ j : H1 (twist A.rep (quadraticCharacter L a))) ∧
        ∀ g, u.1 g ∈ A.lattice := hκ
  choose w hw hwT using hκ'
  have hmk : ∀ q : Fin m → ℚ_[2],
      (Submodule.Quotient.mk (∑ j, q j • w j) : H1 (twist A.rep (quadraticCharacter L a))) =
        ((∑ j, q j • κ j : selmer L A.rep A.badPrimes A.localKummer a) :
          H1 (twist A.rep (quadraticCharacter L a))) := by
    intro q
    change Submodule.mkQ _ (∑ j, q j • w j) = _
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Submodule.mkQ_apply, hw j, Submodule.coe_smul]
  have hmem : ∀ q : Fin m → ℚ_[2],
      Submodule.Quotient.mk (∑ j, q j • w j) ∈ selmer L A.rep A.badPrimes A.localKummer a := by
    intro q
    rw [hmk]
    exact Submodule.coe_mem _
  have hint : ∀ q : Fin m → ℚ_[2], (∀ j, ‖q j‖ ≤ 1) →
      ∀ g, (∑ j, q j • w j).1 g ∈ A.lattice := by
    intro q hq g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    exact AddSubgroup.sum_mem _ fun j _ => smul_mem_of_lattice hT.1 (hq j) (hwT j g)
  let P : (Fin m → ℚ_[2]) →+ primarySelmerCocycles A a :=
    { toFun := fun q => ⟨(∑ j, q j • w j).1, mem_primarySelmerCocycles A a hT _ (hmem q)⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun q q' => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib]) }
  let Ψ : (Fin m → ℚ_[2]) →+ primarySelmer A a := (QuotientAddGroup.mk' _).comp P
  have hΨ : ∀ q, Ψ q = QuotientAddGroup.mk (P q) := fun _ => rfl
  have hker : ∀ j, (PadicInt.subring 2).toAddSubgroup ≤
      (Ψ.comp (AddMonoidHom.single (fun _ : Fin m => ℚ_[2]) j)).ker := by
    intro j q hq
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.single_apply, hΨ,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    refine ⟨0, fun g => ?_⟩
    rw [map_zero, sub_self, sub_zero]
    refine hint (Pi.single j q) (fun i => ?_) g
    rw [Pi.single_apply]
    split_ifs
    · exact hq
    · simp
  let Fj : Fin m → PruferGroup →+ primarySelmer A a := fun j =>
    QuotientAddGroup.lift _ (Ψ.comp (AddMonoidHom.single (fun _ : Fin m => ℚ_[2]) j)) (hker j)
  let Fbar : (Fin m → PruferGroup) →+ primarySelmer A a :=
    ∑ j, (Fj j).comp (Pi.evalAddMonoidHom (fun _ : Fin m => PruferGroup) j)
  have hFbar : ∀ q : Fin m → ℚ_[2],
      Fbar (fun j => (QuotientAddGroup.mk (q j) : PruferGroup)) = Ψ q := by
    intro q
    show (∑ j, (Fj j).comp (Pi.evalAddMonoidHom (fun _ : Fin m => PruferGroup) j))
      (fun j => (QuotientAddGroup.mk (q j) : PruferGroup)) = Ψ q
    rw [AddMonoidHom.finsetSum_apply]
    rw [show (∑ j, ((Fj j).comp (Pi.evalAddMonoidHom (fun _ : Fin m => PruferGroup) j))
        (fun j => (QuotientAddGroup.mk (q j) : PruferGroup))) =
        ∑ j, Ψ (Pi.single j (q j)) from Finset.sum_congr rfl fun j _ => rfl]
    conv_rhs => rw [← Finset.univ_sum_single q]
    rw [map_sum]
  have hinj : Function.Injective Fbar := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    choose q hq using fun j => QuotientAddGroup.mk_surjective (y j)
    have hyq : y = fun j => (QuotientAddGroup.mk (q j) : PruferGroup) :=
      funext fun j => (hq j).symm
    rw [hyq, hFbar, hΨ, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hy
    obtain ⟨x, hx⟩ : ∃ x, ∀ g, (∑ j, q j • w j).1 g -
        (twist A.rep (quadraticCharacter L a) g x - x) ∈ A.lattice := hy
    have hΛ : (∑ j, q j • κ j : selmer L A.rep A.badPrimes A.localKummer a) ∈ Λ := by
      refine ⟨∑ j, q j • w j - coboundaryCocycle A a hc x, ?_, fun g => hx g⟩
      rw [Submodule.Quotient.mk_sub, mk_coboundaryCocycle, sub_zero, hmk]
    obtain ⟨t, ht, he⟩ := hexp _ hΛ
    have hqt : ∀ j, q j = t j := Fintype.linearIndependent_iffₛ.1 hli q t he
    rw [hyq]
    funext j
    show (QuotientAddGroup.mk (q j) : PruferGroup) = 0
    rw [B0198.Criteria.mk_eq_zero_iff, hqt j]
    exact ht j
  have hrange : ∀ (u : cocycles (twist A.rep (quadraticCharacter L a)))
      (hS : Submodule.Quotient.mk u ∈ selmer L A.rep A.badPrimes A.localKummer a)
      (hu : u.1 ∈ primarySelmerCocycles A a),
      (QuotientAddGroup.mk ⟨u.1, hu⟩ : primarySelmer A a) ∈ Fbar.range := by
    intro u hSu hu
    obtain ⟨q, hq⟩ := hspan ⟨_, hSu⟩
    refine ⟨fun j => QuotientAddGroup.mk (q j), ?_⟩
    rw [hFbar, hΨ, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : (Submodule.Quotient.mk u : H1 (twist A.rep (quadraticCharacter L a))) =
        Submodule.Quotient.mk (∑ j, q j • w j) := by
      rw [hmk]
      exact congrArg Subtype.val hq
    obtain ⟨x, hx⟩ :=
      (B0198.Criteria.mk_eq_mk_iff (twist A.rep (quadraticCharacter L a)) u _).1 e
    refine ⟨x, fun g => ?_⟩
    have e2 : -(∑ j, q j • w j).1 g + u.1 g -
        (twist A.rep (quadraticCharacter L a) g x - x) = 0 := by
      rw [← hx g]
      abel
    have h3 : -(∑ j, q j • w j).1 g + u.1 g -
        (twist A.rep (quadraticCharacter L a) g x - x) ∈ A.lattice := by
      rw [e2]
      exact A.lattice.zero_mem
    exact h3
  have hr : ∀ r (g : (Fin r → PruferGroup) →+ primarySelmer A a), Function.Injective g →
      ∀ e, g e ∈ Fbar.range := by
    intro r g _ e
    choose e' he' using fun i => QuotientAddGroup.mk_surjective (e i)
    let z : ℕ → primarySelmer A a := fun k =>
      g fun i => (QuotientAddGroup.mk (((2 : ℚ_[2]) ^ k)⁻¹ * e' i) : PruferGroup)
    have hz : ∀ k, 2 • z (k + 1) = z k := by
      intro k
      change 2 • g _ = g _
      rw [← map_nsmul]
      congr 1
      funext i
      show 2 • (QuotientAddGroup.mk (((2 : ℚ_[2]) ^ (k + 1))⁻¹ * e' i) : PruferGroup) =
        QuotientAddGroup.mk (((2 : ℚ_[2]) ^ k)⁻¹ * e' i)
      rw [← QuotientAddGroup.mk_nsmul, two_nsmul]
      congr 1
      rw [pow_succ]
      field_simp
      ring
    obtain ⟨u, hSu, hu, hz0⟩ := exists_rational_of_chain A a hc hT hfin z hz
    have hg : g e = z 0 := by
      change g e = g _
      congr 1
      funext i
      simp only [pow_zero, inv_one, one_mul, he']
    rw [hg, ← hz0]
    exact hrange u hSu hu
  rw [corank_eq Fbar hinj hr]
  have hsp : ⊤ ≤ Submodule.span ℚ_[2] (Set.range κ) := by
    intro x _
    obtain ⟨q, rfl⟩ := hspan x
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold AbelianRealization.selmerCorank selmerRank
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

end B0198.Criteria
