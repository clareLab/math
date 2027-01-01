module

public import B0198.RamifiedCharacters.Core.SelmerReductions
import Mathlib.FieldTheory.Galois.Infinite

public section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters Topology Filter

variable {D : Datum}

def reductionKernel {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ) :
    Subgroup Gal(D.L/D.F) where
  carrier := {g | ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T k}
  mul_mem' := by
    intro g h hg hh y hy
    have e : D.ρ (g * h) y - y = D.ρ g (D.ρ h y - y) + (D.ρ g y - y) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]
      abel
    rw [e]
    exact add_mem (scaled_stable hT k g (hh y hy)) (hg y hy)
  one_mem' := by
    intro y _
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  inv_mem' := by
    intro g hg y hy
    have e : D.ρ g⁻¹ y - y = -D.ρ g⁻¹ (D.ρ g y - y) := by
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self, neg_sub]
    rw [e]
    exact neg_mem (scaled_stable hT k g⁻¹ (hg y hy))

theorem mem_reductionKernel {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ)
    (g : Gal(D.L/D.F)) :
    g ∈ reductionKernel hT k ↔ ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T k :=
  Iff.rfl

theorem isOpen_reductionKernel {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T) (k : ℕ) :
    IsOpen (reductionKernel hT k : Set Gal(D.L/D.F)) := by
  obtain ⟨⟨M, hM⟩, -⟩ := id hT
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hopen : ∀ i : Fin D.n, ∀ᶠ g in 𝓝 (1 : Gal(D.L/D.F)),
      D.ρ g (M (Pi.single i 1)) - M (Pi.single i 1) ∈ scaled D T k := by
    intro i
    have hc : Continuous fun g : Gal(D.L/D.F) =>
        D.ρ g (M (Pi.single i 1)) - M (Pi.single i 1) :=
      (D.cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    refine hc.continuousAt.preimage_mem_nhds ((isOpen_scaled hT k).mem_nhds ?_)
    show D.ρ 1 (M (Pi.single i 1)) - M (Pi.single i 1) ∈ scaled D T k
    rw [map_one, one_apply_eq_self, sub_self]
    exact zero_mem _
  filter_upwards [Filter.eventually_all.2 hopen] with g hg
  show ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T k
  intro y hy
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
  obtain ⟨t, ht, et⟩ := (mem_scaled_iff k _).1 (hg i)
  rw [et, smul_comm]
  exact (mem_scaled_iff k _).2 ⟨w i • t, lat_smul hT (hw i) ht, rfl⟩

theorem reduction_of_mem_fixingSubgroup {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    {g : Gal(D.L/D.F)} (hg : g ∈ (residualField D T).fixingSubgroup) :
    ∀ y ∈ Lat D T, D.ρ g y - y ∈ scaled D T 1 := by
  have : IsGalois D.F D.L := {}
  have hK : residualField D T = IntermediateField.fixedField (reductionKernel hT 1) := by
    unfold residualField
    congr 1
    exact Subgroup.closure_eq (reductionKernel hT 1)
  have hclosed : IsClosed (reductionKernel hT 1 : Set Gal(D.L/D.F)) :=
    Subgroup.isClosed_of_isOpen _ (isOpen_reductionKernel hT 1)
  have h2 : (IntermediateField.fixedField (reductionKernel hT 1)).fixingSubgroup =
      reductionKernel hT 1 :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨reductionKernel hT 1, hclosed⟩
  rw [hK, h2] at hg
  exact hg

theorem residueAction_zero_of_stable {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (k : ℕ) (g : Gal(D.L/D.F)) : residueAction D T k g 0 = 0 := by
  have h0 : (0 : Residue D T k) = toResidue D T k 0 := rfl
  rw [h0, residueAction_toResidue hT]
  apply (toResidue_eq_zero_iff k _).2
  show D.ρ g 0 ∈ scaled D T k
  rw [map_zero]
  exact zero_mem _

theorem twist_inertia_sign (a : SquareClass D.F) {p : PrimeIdeal D.F} (hpS : p ∉ D.S)
    {g : Gal(D.L/D.F)} (hg : g ∈ (primeAbove D.L p).inertia Gal(D.L/D.F)) (y : Space D.n) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y = y ∨
      B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y = -y := by
  have over := primeAbove_spec (L := D.L) p
  rw [quadraticCharacter_smul, D.unram p hpS _ over.1 over.2 g hg]
  split_ifs <;> simp

theorem twist_add_mem_scaled {T : Set (Space D.n)} (hT : IsStableLattice D.ρ T)
    (a : SquareClass D.F) (g : Gal(D.L/D.F)) {y : Space D.n} (hy : y ∈ Lat D T) :
    B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g y + D.ρ g y ∈ scaled D T 1 := by
  rw [quadraticCharacter_smul]
  split_ifs
  · rw [LinearMap.smul_apply, one_smul, ← two_smul ℚ_[2]]
    exact (mem_scaled_iff 1 _).2 ⟨D.ρ g y, lat_stable hT g hy, by rw [pow_one]⟩
  · rw [LinearMap.smul_apply, neg_one_smul, neg_add_cancel]
    exact zero_mem _

theorem two_smul_mem_scaled {T : Set (Space D.n)} {y : Space D.n} (hy : y ∈ Lat D T) :
    (2 : ℚ_[2]) • y ∈ scaled D T 1 :=
  (mem_scaled_iff 1 _).2 ⟨y, hy, by rw [pow_one]⟩

theorem inertiaLabel_three {d : LowDatum D} {θ : Gal(D.L/D.F) → Residue D d.lattice 3}
    {p : PrimeIdeal D.F} {y : Lat D d.lattice}
    (h : θ (selTau D.L p) = toResidue D d.lattice 3 (2 • y)) :
    inertiaLabel d 3 θ p = toResidue D d.lattice 1 y := by
  obtain ⟨y', e, f⟩ := Classical.epsilon_spec (p := fun s => ∃ y : Lat D d.lattice,
    θ (selTau D.L p) = toResidue D d.lattice 3 (2 • y) ∧ s = toResidue D d.lattice 1 y)
    ⟨_, y, h, rfl⟩
  have l : inertiaLabel d 3 θ p = toResidue D d.lattice 1 y' := f
  rw [l]
  apply scaleResidue_injective 1 1
  rw [scaleResidue_toResidue, scaleResidue_toResidue, pow_one]
  rw [h] at e
  have e2 := congrArg (residueMap D d.lattice 3 2) e
  rw [residueMap_toResidue (by norm_num), residueMap_toResidue (by norm_num)] at e2
  exact e2.symm

theorem lowLattice_representative {a : SquareClass D.F}
    (u : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)))
    (sel : Submodule.Quotient.mk u ∈ selmer D.L D.ρ D.S D.C a)
    (gen : ∀ e : Space D.n →ₗ[ℚ_[2]] Space D.n, (∀ g x, e (D.ρ g x) = D.ρ g (e x)) →
      e * e = e → e ≠ 0 → ¬ ∃ x, ∀ g,
        e (u.1 g) = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g x - x)
    {I : Type} [Finite I] (w : I → Space D.n) (b : I) (H : I → Subgroup Gal(D.L/D.F))
    (hH : ∀ i, ∀ g ∈ H i,
      u.1 g = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g (w i) - w i) :
    ∃ T ∈ lowLattices D, ∃ e : Space D.n ≃ₗ[ℚ_[2]] Space D.n,
      ∃ u' : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)),
        Submodule.Quotient.mk u' ∈ selmer D.L D.ρ D.S D.C a ∧ (∀ g, u'.1 g ∈ T) ∧
        (∀ i, e (w i - w b) ∈ T) ∧
        (∀ i, ∀ g ∈ H i, u'.1 g = B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g
          (e (w i - w b)) - e (w i - w b)) ∧
        T = (affineDifferenceSpan
          (fun g => (B0198.Twists.twist D.ρ (quadraticCharacter D.L a) g).restrictScalars ℤ_[2])
          u'.1 (fun i => e (w i - w b)) : Set (Space D.n)) := by
  let σ := B0198.Twists.twist D.ρ (quadraticCharacter D.L a)
  have hH' : ∀ i, ∀ g ∈ H i, u.1 g = σ g (w i) - w i := hH
  have lattice := generating_lattice D.F D.L D.n D.ρ a D.cont D.semisimple u gen w b
  let R := fun g => (σ g).restrictScalars ℤ_[2]
  let Λ := affineDifferenceSpan R u.1 w
  have stableL : IsStableLattice D.ρ (Λ : Set (Space D.n)) := lattice.1
  have points : ∀ i, w i - w b ∈ Λ := lattice.2.1
  have vals : ∀ g, u.1 g - (σ g (w b) - w b) ∈ Λ := lattice.2.2
  obtain ⟨T, hT, e₁, comm₁, hΛ'⟩ := (lowLattices_spec D).2 _ stableL
  let e : Space D.n ≃ₗ[ℚ_[2]] Space D.n := e₁.symm
  have ee : ∀ x, e (e₁ x) = x := e₁.symm_apply_apply
  have ee' : ∀ x, e₁ (e x) = x := e₁.apply_symm_apply
  have comm : ∀ g x, e (D.ρ g x) = D.ρ g (e x) := by
    intro g x
    apply e₁.injective
    rw [comm₁, ee', ee']
  have commσ : ∀ g x, e (σ g x) = σ g (e x) := fun g x =>
    twist_apply_comm D.ρ (quadraticCharacter D.L a) e.toLinearMap comm g x
  obtain ⟨one, mul⟩ := twisted_action_mul (K := ℚ_[2]) D.ρ (quadraticCharacter D.L a)
  have mulσ : ∀ g h x, σ (g * h) x = σ g (σ h x) := mul
  have Λmem : ∀ x ∈ Λ, e x ∈ T := by
    intro x hx
    have hx' : x ∈ (Λ : Set (Space D.n)) := hx
    rw [hΛ'] at hx'
    obtain ⟨t, ht, rfl⟩ := hx'
    rw [ee]
    exact ht
  have hT' : T = e '' (Λ : Set (Space D.n)) := by
    rw [hΛ']
    ext x
    constructor
    · intro hx
      exact ⟨e₁ x, ⟨x, hx, rfl⟩, ee x⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [ee]
      exact ht
  have econt : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  let z : Gal(D.L/D.F) → Space D.n := fun g => e (u.1 g - (σ g (w b) - w b))
  have zcont : Continuous z :=
    econt.comp (u.2.1.sub ((continuous_twist_apply D.ρ D.cont a (w b)).sub continuous_const))
  have zcoc : ∀ g h, z (g * h) = z g + σ g (z h) := by
    intro g h
    change e (u.1 (g * h) - (σ (g * h) (w b) - w b)) =
      e (u.1 g - (σ g (w b) - w b)) + σ g (e (u.1 h - (σ h (w b) - w b)))
    rw [← commσ, ← map_add e]
    congr 1
    have hu : u.1 (g * h) = u.1 g + σ g (u.1 h) := u.2.2 g h
    rw [hu, mulσ, map_sub (σ g), map_sub (σ g)]
    abel
  let u' : cocycles (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)) :=
    ⟨z, ⟨zcont, zcoc⟩⟩
  have sel' : Submodule.Quotient.mk u' ∈ selmer D.L D.ρ D.S D.C a := by
    unfold selmer at sel ⊢
    rw [Submodule.mem_iInf] at sel ⊢
    intro v
    have hv := sel v
    rw [Submodule.mem_comap] at hv ⊢
    unfold restrictionH1 at hv ⊢
    rw [Submodule.mapQ_apply] at hv ⊢
    by_cases old : IsOld D.S v
    · rw [ite_eq_left_of_eq_true _ _ (eq_true old)] at hv ⊢
      let ψ := (quadraticCharacter D.L a).comp (decomposition D.L v).subtype
      let r := B0198.Twists.restriction (decomposition D.L v)
        (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)) (localTwist D.L D.ρ v ψ)
        (fun _ => rfl) u
      have rcoc : ∀ d₁ d₂ : decomposition D.L v, e (u.1 (d₁ * d₂).1) =
          e (u.1 d₁.1) + localTwist D.L D.ρ v ψ d₁ (e (u.1 d₂.1)) := by
        intro d₁ d₂
        change e (u.1 (d₁.1 * d₂.1)) = e (u.1 d₁.1) + σ d₁.1 (e (u.1 d₂.1))
        have hu : u.1 (d₁.1 * d₂.1) = u.1 d₁.1 + σ d₁.1 (u.1 d₂.1) := u.2.2 _ _
        rw [hu, map_add e, commσ]
      let r' : cocycles (localTwist D.L D.ρ v ψ) :=
        ⟨fun d => e (u.1 d.1), ⟨econt.comp (u.2.1.comp continuous_subtype_val), rcoc⟩⟩
      have hr' : Submodule.Quotient.mk r' ∈ D.C v ψ :=
        D.stable e comm v ψ r r' (fun d => rfl) hv
      have eq : (Submodule.Quotient.mk (B0198.Twists.restriction (decomposition D.L v)
          (B0198.Twists.twist D.ρ (quadraticCharacter D.L a)) (localTwist D.L D.ρ v ψ)
            (fun _ => rfl) u') : H1 (localTwist D.L D.ρ v ψ)) = Submodule.Quotient.mk r' := by
        rw [Submodule.Quotient.eq]
        refine ⟨-(e (w b)), fun d => ?_⟩
        change e (u.1 d.1 - (σ d.1 (w b) - w b)) - e (u.1 d.1) =
          σ d.1 (-(e (w b))) - -(e (w b))
        rw [map_sub e, map_sub e, commσ, map_neg (σ d.1)]
        abel
      exact (congrArg (fun x => x ∈ D.C v ψ) eq).mpr hr'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false old), Submodule.mem_bot,
        Submodule.Quotient.mk_eq_zero] at hv ⊢
      obtain ⟨x, hx⟩ := hv
      refine ⟨e (x - w b), fun d => ?_⟩
      have hxd : u.1 d.1 = σ d.1 x - x := hx d
      change e (u.1 d.1 - (σ d.1 (w b) - w b)) = σ d.1 (e (x - w b)) - e (x - w b)
      rw [hxd, ← commσ, ← map_sub e]
      congr 1
      rw [map_sub (σ d.1)]
      abel
  refine ⟨T, hT, e, u', sel', fun g => Λmem _ (vals g), fun i => Λmem _ (points i), ?_, ?_⟩
  · intro i g hg
    change e (u.1 g - (σ g (w b) - w b)) = σ g (e (w i - w b)) - e (w i - w b)
    rw [hH' i g hg, ← commσ, ← map_sub e]
    congr 1
    rw [map_sub (σ g)]
    abel
  · obtain ⟨_, eqΛ, _, _, _⟩ := affine_difference_span R one mul u.1 u.2.2 w b
    rw [hT']
    change e '' (affineDifferenceSpan R u.1 w : Set (Space D.n)) = _
    rw [eqΛ]
    let f : Space D.n →ₗ[ℤ_[2]] Space D.n := e.toLinearMap.restrictScalars ℤ_[2]
    have img : ∀ P : Submodule ℤ_[2] (Space D.n),
        e '' (P : Set (Space D.n)) = (P.map f : Set (Space D.n)) := fun P =>
      (Submodule.map_coe f P).symm
    rw [img]
    unfold affineDifferenceSpan
    rw [Submodule.map_span]
    congr 2
    ext x
    constructor
    · rintro ⟨_, ⟨g, i, j, rfl⟩, rfl⟩
      refine ⟨g, i, j, ?_⟩
      change e (σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b)) =
        σ g (e (w i - w b)) - e (u.1 g - (σ g (w b) - w b)) - e (w j - w b)
      rw [map_sub e, map_sub e, commσ]
    · rintro ⟨g, i, j, rfl⟩
      refine ⟨σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b), ⟨g, i, j, rfl⟩, ?_⟩
      change e (σ g (w i - w b) - (u.1 g - (σ g (w b) - w b)) - (w j - w b)) =
        σ g (e (w i - w b)) - e (u.1 g - (σ g (w b) - w b)) - e (w j - w b)
      rw [map_sub e, map_sub e, commσ]

end B0198.Moment
