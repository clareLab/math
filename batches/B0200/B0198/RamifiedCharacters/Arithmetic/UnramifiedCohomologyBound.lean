module

public import B0198.RamifiedCharacters.Algebra.ReductionDimensionBound
public import B0198.RamifiedCharacters.Algebra.IntegralConjugate
public import B0198.RamifiedCharacters.Descent.CharacterBound
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
public import B0198.RamifiedCharacters.Arithmetic.GaloisCompletion
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.QuasiFinite.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter

section Reduced

variable {G : Type} {n : ℕ}

theorem reduceVector_congr (σ : G → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (hσ : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ g x i‖ ≤ 1) {g : G} {x y : Fin n → ℚ_[2]}
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (h : reduceVector x = reduceVector y) :
    reduceVector (σ g x) = reduceVector (σ g y) := by
  obtain ⟨t, ht, e⟩ := reduceVector_eq hx hy h
  have ex : x = y + (2 : ℚ_[2]) • t := by
    rw [← e]
    abel
  have two : ∀ i, ‖((2 : ℚ_[2]) • σ g t) i‖ ≤ 1 := fun i => by
    simpa [smul_eq_mul] using norm_two_mul_le (hσ g t ht i)
  rw [ex, map_add, map_smul, reduceVector_add (hσ g y hy) two, reduceVector_two_smul (hσ g t ht),
    add_zero]

noncomputable def reducedAction (σ : G → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (hσ : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ g x i‖ ≤ 1) (g : G) :
    (Fin n → ZMod (2 ^ 1)) →+ (Fin n → ZMod (2 ^ 1)) where
  toFun y := reduceVector (σ g (liftVector y))
  map_zero' := by
    have : liftVector (0 : Fin n → ZMod (2 ^ 1)) = 0 := funext fun i => by
      simp [liftVector_apply]
    rw [this, map_zero, reduceVector_zero]
  map_add' y y' := by
    have h : reduceVector (liftVector (y + y')) = reduceVector (liftVector y + liftVector y') := by
      rw [reduceVector_liftVector, reduceVector_add (liftVector_integral y)
        (liftVector_integral y'), reduceVector_liftVector, reduceVector_liftVector]
    have hsum : ∀ i, ‖(liftVector y + liftVector y') i‖ ≤ 1 := fun i =>
      norm_add_le_one (liftVector_integral y i) (liftVector_integral y' i)
    change reduceVector (σ g (liftVector (y + y'))) =
      reduceVector (σ g (liftVector y)) + reduceVector (σ g (liftVector y'))
    rw [reduceVector_congr σ hσ (liftVector_integral _) hsum h, map_add,
      reduceVector_add (hσ g _ (liftVector_integral y)) (hσ g _ (liftVector_integral y'))]

theorem reduceVector_map (σ : G → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (hσ : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ g x i‖ ≤ 1) (g : G) {x : Fin n → ℚ_[2]}
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    reduceVector (σ g x) = reducedAction σ hσ g (reduceVector x) :=
  reduceVector_congr σ hσ hx (liftVector_integral _) (reduceVector_liftVector _).symm

end Reduced

theorem finite_primes_above {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (A : Finset (PrimeIdeal F)) :
    {q : PrimeIdeal E | ∃ p ∈ A, q.asIdeal.LiesOver p.asIdeal}.Finite := by
  refine Set.Finite.of_finite_image ?_ (fun q _ q' _ e => IsDedekindDomain.HeightOneSpectrum.ext e)
  apply (A.finite_toSet.biUnion fun p _ =>
    Algebra.QuasiFinite.finite_primesOver (S := 𝓞 E) p.asIdeal).subset
  rintro _ ⟨q, ⟨p, hp, hl⟩, rfl⟩
  exact Set.mem_biUnion hp ⟨q.isPrime, hl⟩

theorem unramified_cohomology_bound : Statements.UnramifiedCohomologyBound := by
  classical
  intro F L _ _ _ _ _ n ρ A P cont over triv
  obtain ⟨e, he⟩ := exists_integral_conjugate ρ cont
  let σ : Gal(L/F) → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]) :=
    fun g => e.symm.toLinearMap ∘ₗ ρ g ∘ₗ e.toLinearMap
  have σint : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ g x i‖ ≤ 1 := he
  have σmul : ∀ g h x, σ (g * h) x = σ g (σ h x) := by
    intro g h x
    simp [σ, map_mul]
  have σone : ∀ x, σ 1 x = x := by
    intro x
    simp [σ]
  have escont : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have econt : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have σcont : ∀ x, Continuous fun g => σ g x := fun x =>
    escont.comp (cont.comp (continuous_id.prodMk continuous_const))
  have σtriv : ∀ g ∈ absoluteInertia A P, ∀ x, σ g x = x := by
    rintro g ⟨p, hp, hg⟩ x
    simp [σ, triv p hp g hg]
  let Z : Submodule ℚ_[2] (Gal(L/F) → Fin n → ℚ_[2]) :=
    { carrier := {w | Continuous w ∧ (∀ g h, w (g * h) = w g + σ g (w h)) ∧
        ∀ g ∈ absoluteInertia A P, w g = 0}
      add_mem' := by
        rintro w w' ⟨c, h, z⟩ ⟨c', h', z'⟩
        refine ⟨c.add c', fun g k => ?_, fun g hg => ?_⟩
        · simp only [Pi.add_apply, h, h', map_add]
          abel
        · simp [z g hg, z' g hg]
      zero_mem' := ⟨continuous_const, by simp, by simp⟩
      smul_mem' := by
        rintro a w ⟨c, h, z⟩
        refine ⟨c.const_smul a, fun g k => ?_, fun g hg => ?_⟩
        · simp only [Pi.smul_apply, h, map_smul, smul_add]
        · simp [z g hg] }
  have conj : ∀ w ∈ Z, ∀ g ∈ conjugates (absoluteInertia A P), w g = 0 := by
    rintro w ⟨-, hw, hz⟩ _ ⟨k, t, ht, rfl⟩
    have one : w 1 = 0 := by
      have h := hw 1 1
      rwa [mul_one, σone, left_eq_add] at h
    rw [hw (k * t) k⁻¹, hw k t, hz t ht, map_zero, add_zero, σmul, σtriv t ht, ← hw k k⁻¹,
      mul_inv_cancel, one]
  have bounded : ∀ w ∈ Z, ∃ c : ℚ_[2], c ≠ 0 ∧ ∀ g i, ‖c * w g i‖ ≤ 1 := by
    rintro w ⟨hc, -, -⟩
    obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    have pos : (0 : ℝ) < max C 0 + 1 := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr pos) (by norm_num : (2⁻¹ : ℝ) < 1)
    refine ⟨2 ^ k, pow_ne_zero _ two_ne_zero, fun g i => ?_⟩
    have h1 : ‖w g i‖ ≤ max C 0 + 1 :=
      ((norm_le_pi_norm (w g) i).trans (hC _ ⟨g, rfl⟩)).trans
        (by linarith [le_max_left C 0])
    rw [norm_mul, norm_pow, norm_two]
    have h2 := mul_lt_mul_of_pos_right hk pos
    rw [inv_mul_cancel₀ pos.ne'] at h2
    calc (2⁻¹ : ℝ) ^ k * ‖w g i‖ ≤ (2⁻¹ : ℝ) ^ k * (max C 0 + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := h2.le
  let _ : TopologicalSpace (ZMod (2 ^ 1)) := ⊥
  have : DiscreteTopology (ZMod (2 ^ 1)) := ⟨rfl⟩
  let _ : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let ρbar := reducedAction σ σint
  let T := conjugates (absoluteInertia A P)
  let R := {r : Gal(L/F) → Fin n → ZMod (2 ^ 1) |
    ∃ w ∈ Z, (∀ g i, ‖w g i‖ ≤ 1) ∧ ∀ g i, r g i = reduction 1 (w g i)}
  have sub : R ⊆ (binaryCocycles ρbar T : Set (Gal(L/F) → Fin n → ZMod (2 ^ 1))) := by
    rintro r ⟨w, hw, iw, hr⟩
    have er : r = fun g => reduceVector (w g) := funext fun g => funext fun i =>
      (hr g i).trans (reduceVector_apply _ _).symm
    rw [er]
    refine ⟨(reduceVector_isLocallyConstant hw.1 iw).continuous, fun g h => ?_, fun g => ?_,
      fun g hg => ?_⟩
    · show reduceVector (w (g * h)) = reduceVector (w g) + ρbar g (reduceVector (w h))
      rw [hw.2.1, reduceVector_add (iw g) (σint g _ (iw h)), reduceVector_map σ σint g (iw h)]
    · show (2 : ℕ) • reduceVector (w g) = 0
      funext i
      rw [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      generalize reduceVector (w g) i = t
      revert t
      decide
    · show reduceVector (w g) = 0
      rw [conj w hw g hg, reduceVector_zero]
  have nhd : {g : Gal(L/F) | ∀ y, ρbar g y = y} ∈ 𝓝 1 := by
    have each : ∀ y : Fin n → ZMod (2 ^ 1), ∀ᶠ g in 𝓝 (1 : Gal(L/F)), ρbar g y = y := by
      intro y
      have ev := Filter.Tendsto.eventually ((σcont (liftVector y)).continuousAt (x := 1))
        (reduceVector_eventually (σint 1 _ (liftVector_integral y)))
      filter_upwards [ev] with g hg
      change reduceVector (σ g (liftVector y)) = y
      rw [hg.2, σone, reduceVector_liftVector]
    exact Filter.eventually_all.mpr each
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff F L _).mp nhd
  have : NumberField E := NumberField.of_module_finite F E
  have : Finite (Gal(L/F) ⧸ E.fixingSubgroup) := by
    apply E.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← E.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨S, -, reps⟩ := finite_transversal E.fixingSubgroup
  let Tq := (finite_primes_above (E := E) A).toFinset
  obtain ⟨Hfin, -⟩ := absolute_restriction F L E A P Tq Tq subset_rfl over
    (fun p hp q hq => (finite_primes_above (E := E) A).mem_toFinset.mpr ⟨p, hp, hq⟩)
  obtain ⟨cfin, -⟩ := character_bound 1 ρbar T E.fixingSubgroup S
    (fun k v => hE k.property v) reps Hfin
  have Rfin : R.Finite := (Set.toFinite _).subset sub
  refine ⟨Nat.card (binaryCocycles ρbar T), fun d u hu ind => ?_⟩
  let u' : Fin d → Gal(L/F) → Fin n → ℚ_[2] := fun i g => e.symm (u i g)
  have hu' : ∀ i, u' i ∈ Z := by
    intro i
    obtain ⟨c, h, z⟩ := hu i
    refine ⟨escont.comp c, fun g k => ?_, ?_⟩
    · simp only [u', h, map_add, σ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]
    · rintro g ⟨p, hp, hg⟩
      simp [u', z p hp g hg]
  have ind' : ∀ c : Fin d → ℚ_[2], (∃ x, ∀ g, ∑ i, c i • u' i g = σ g x - x) → c = 0 := by
    rintro c ⟨x, hx⟩
    refine ind c ⟨e x, fun g => ?_⟩
    have h := congrArg e (hx g)
    simpa [u', σ, map_sum, map_smul, map_sub] using h
  have bound := reduction_dimension_bound n σ Z bounded Rfin d u' hu' ind'
  have le : R.ncard ≤ Nat.card (binaryCocycles ρbar T) := by
    rw [← Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard sub (Set.toFinite _)
  exact (Nat.lt_two_pow_self).le.trans (bound.trans le)

end B0198.RamifiedCharacters
