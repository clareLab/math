module

public import B0199.Pieces.DualLattices
public import B0199.Densities.Discriminant
public import Mathlib.RingTheory.Ideal.Int

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

section Primes

theorem exists_prime_above : ∃ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal := by
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
    Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ⟩ := (inferInstance : Nonempty ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hQp : Q.IsPrime := hQ.1
  have hlies : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hmem : (p : 𝓞 F) ∈ Q := by
    have h1 : (p : ℤ) ∈ Q.under ℤ := by
      rw [← hlies.over]
      exact Ideal.subset_span rfl
    simpa using h1
  have hne : Q ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hmem)
  exact ⟨⟨Q, hQp, hne⟩, hmem⟩

variable [IsAlgClosure F L]

theorem finite_supportSet (S : Finset (PrimeIdeal F)) (χ : PChar p F L) :
    (supportSet p L S χ).Finite := by
  by_cases h : χ.1 = 1
  · refine Set.finite_empty.subset fun q hq => ?_
    obtain ⟨-, g, -, hg⟩ := hq
    exact hg (by rw [h]; rfl)
  · exact (supportNorm_bound χ h S).1

open scoped Classical in
def badSet (S : Finset (PrimeIdeal F)) (χ : PChar p F L) : Finset (PrimeIdeal F) :=
  S ∪ (finite_supportSet S χ).toFinset

open scoped Classical in
theorem subset_badSet (S : Finset (PrimeIdeal F)) (χ : PChar p F L) : S ⊆ badSet S χ :=
  fun _ hq => Finset.mem_union_left _ hq

theorem character_eq_one_of_not_mem {S : Finset (PrimeIdeal F)} {χ : PChar p F L}
    {q : PrimeIdeal F} (hq : q ∉ badSet S χ) {g : Gal(L/F)}
    (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) : χ.1 g = 1 := by
  classical
  by_contra hne
  apply hq
  refine Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨?_, g, hg, hne⟩)
  intro hS
  exact hq (Finset.mem_union_left _ hS)

end Primes

variable {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (hP : PolarisationP A) {i j : Fin D.length}
  (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)
  (χ : PChar p F L)

theorem leftCoordinates_stable :
    (∀ g, ∀ x ∈ leftCoordinates D hP hxy hT '' integralCube p _,
      partRep A D i g x ∈ leftCoordinates D hP hxy hT '' integralCube p _) ∧
    ∀ x ∈ leftCoordinates D hP hxy hT '' integralCube p _,
      partOp A D i x ∈ leftCoordinates D hP hxy hT '' integralCube p _ := by
  rw [← leftLattice_eq]
  exact (isStableLatticeP_leftLattice D hP hxy hT).2

theorem rightCoordinates_stable :
    (∀ g, ∀ x ∈ rightCoordinates D hP hxy hT '' integralCube p _,
      partRep A D j g x ∈ rightCoordinates D hP hxy hT '' integralCube p _) ∧
    ∀ x ∈ rightCoordinates D hP hxy hT '' integralCube p _,
      partOp A D j x ∈ rightCoordinates D hP hxy hT '' integralCube p _ :=
  isStableLatticeP_rightLattice D hP hxy hT

def leftRep : IntegralRepresentation p Gal(L/F) (Module.finrank ℚ_[p] (D.part i)) :=
  latticeRep (partRep A D i) (partOp A D i) (partOp_commute A D i) (partOp_pow_prime D i) χ
    (leftCoordinates D hP hxy hT) (leftCoordinates_stable D hP hxy hT)

def rightRep : IntegralRepresentation p Gal(L/F) (Module.finrank ℚ_[p] (D.part i)) :=
  latticeRep (partRep A D j) (partOp A D j) (partOp_commute A D j) (partOp_pow_prime D j) χ
    (rightCoordinates D hP hxy hT) (rightCoordinates_stable D hP hxy hT)

def dotForm (m : ℕ) : LinearMap.BilinForm ℚ_[p] (SpaceP p m) :=
  LinearMap.mk₂ ℚ_[p] (fun x y => ∑ k, x k * y k)
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

theorem dotForm_apply (m : ℕ) (x y : SpaceP p m) : dotForm m x y = ∑ k, x k * y k := rfl

theorem dotForm_single_left {m : ℕ} (k : Fin m) (y : SpaceP p m) :
    dotForm m (Pi.single k 1) y = y k := by
  simp [dotForm_apply, Pi.single_apply]

theorem dotForm_single_right {m : ℕ} (x : SpaceP p m) (k : Fin m) :
    dotForm m x (Pi.single k 1) = x k := by
  simp [dotForm_apply, Pi.single_apply]

theorem isPerfectIntegralPairing_dot :
    IsPerfectIntegralPairing (leftRep D hP hxy hT χ) (rightRep D hP hxy hT χ)
      (dotForm (Module.finrank ℚ_[p] (D.part i))) where
  integral x hx y hy := by
    rw [dotForm_apply]
    exact norm_sum_le_one _ _ fun k _ => norm_mul_le_one p (hx k) (hy k)
  left_dual x h k := by
    have := h (Pi.single k 1) (single_mem k)
    rwa [dotForm_single_right] at this
  right_dual y h k := by
    have := h (Pi.single k 1) (single_mem k)
    rwa [dotForm_single_left] at this
  cyclotomic g x y := by
    rw [dotForm_apply, dotForm_apply, ← partBilin_coordinates D hP hxy hT,
      ← partBilin_coordinates D hP hxy hT]
    change partBilin D i j (leftCoordinates D hP hxy hT (leftCoordinates D hP hxy hT |>.symm
      (twistP p (partRep A D i) (partOp A D i) χ.1 g (leftCoordinates D hP hxy hT x))))
      (rightCoordinates D hP hxy hT (rightCoordinates D hP hxy hT |>.symm
      (twistP p (partRep A D j) (partOp A D j) χ.1 g (rightCoordinates D hP hxy hT y)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, partBilin_apply,
      partBilin_apply, partInclusion_twistP, partInclusion_twistP, weilD_twistP hP]

theorem continuousIntegral_leftRep (hc : ContinuityP A) :
    ContinuousIntegral (leftRep D hP hxy hT χ) :=
  continuousIntegral_latticeRep _ _ _ _ _ _ _ (continuous_partRep A D i hc)

theorem continuousIntegral_rightRep (hc : ContinuityP A) :
    ContinuousIntegral (rightRep D hP hxy hT χ) :=
  continuousIntegral_latticeRep _ _ _ _ _ _ _ (continuous_partRep A D j hc)

theorem twistP_part_eq_one [IsAlgClosure F L] (hN : NeronOggShafarevichP A) (k : Fin D.length)
    {q : PrimeIdeal F}
    (hq : q ∉ badSet A.badPrimes χ) {g : Gal(L/F)} (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    twistP p (partRep A D k) (partOp A D k) χ.1 g = 1 := by
  have hqS : q ∉ A.badPrimes := fun h => hq (subset_badSet _ χ h)
  obtain ⟨hpr, hlo⟩ := primeAbove_isPrime_liesOver (L := L) q
  rw [twistP, character_eq_one_of_not_mem hq hg,
    unramifiedOutsideP_part A D k hN q hqS _ hpr hlo g hg]
  simp

theorem leftRep_unramified [IsAlgClosure F L] (hN : NeronOggShafarevichP A) {q : PrimeIdeal F}
    (hq : q ∉ badSet A.badPrimes χ) {g : Gal(L/F)} (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    (leftRep D hP hxy hT χ).toFun g = 1 := by
  refine LinearMap.ext fun x => ?_
  change (leftCoordinates D hP hxy hT).symm (twistP p (partRep A D i) (partOp A D i) χ.1 g
    (leftCoordinates D hP hxy hT x)) = x
  rw [twistP_part_eq_one D χ hN i hq hg, one_apply_eq_self, LinearEquiv.symm_apply_apply]

theorem rightRep_unramified [IsAlgClosure F L] (hN : NeronOggShafarevichP A) {q : PrimeIdeal F}
    (hq : q ∉ badSet A.badPrimes χ) {g : Gal(L/F)} (hg : g ∈ (primeAbove L q).inertia Gal(L/F)) :
    (rightRep D hP hxy hT χ).toFun g = 1 := by
  refine LinearMap.ext fun x => ?_
  change (rightCoordinates D hP hxy hT).symm (twistP p (partRep A D j) (partOp A D j) χ.1 g
    (rightCoordinates D hP hxy hT x)) = x
  rw [twistP_part_eq_one D χ hN j hq hg, one_apply_eq_self, LinearEquiv.symm_apply_apply]

theorem part_fixed_eq_zero (hF7 : LocalTorsionFiniteP A) (k : Fin D.length) (q : PrimeIdeal F)
    (y : SpaceP p (Module.finrank ℚ_[p] (D.part k)))
    (hy : ∀ g : decomposition L (.inl q), twistP p (partRep A D k) (partOp A D k) χ.1 g y = y) :
    y = 0 := by
  apply partInclusion_injective A D k
  rw [map_zero]
  refine hF7 q (χ.1.comp (decomposition L (.inl q)).subtype)
    (χ.2.comp_continuous continuous_subtype_val) _ fun d => ?_
  have := congrArg (partInclusion A D k) (hy d)
  rw [partInclusion_twistP] at this
  exact this

theorem leftRep_fixed (hF7 : LocalTorsionFiniteP A) (q : PrimeIdeal F)
    (x : SpaceP p (Module.finrank ℚ_[p] (D.part i)))
    (hx : ∀ g : decomposition L (.inl q), (leftRep D hP hxy hT χ).toFun g x = x) : x = 0 := by
  have h := part_fixed_eq_zero D χ hF7 i q (leftCoordinates D hP hxy hT x) fun g => by
    have := congrArg (leftCoordinates D hP hxy hT) (hx g)
    unfold leftRep at this
    rwa [latticeRep_intertwine_inv] at this
  exact (leftCoordinates D hP hxy hT).map_eq_zero_iff.mp h

theorem rightRep_fixed (hF7 : LocalTorsionFiniteP A) (q : PrimeIdeal F)
    (x : SpaceP p (Module.finrank ℚ_[p] (D.part i)))
    (hx : ∀ g : decomposition L (.inl q), (rightRep D hP hxy hT χ).toFun g x = x) : x = 0 := by
  have h := part_fixed_eq_zero D χ hF7 j q (rightCoordinates D hP hxy hT x) fun g => by
    have := congrArg (rightCoordinates D hP hxy hT) (hx g)
    unfold rightRep at this
    rwa [latticeRep_intertwine_inv] at this
  exact (rightCoordinates D hP hxy hT).map_eq_zero_iff.mp h

def leftConditions (v : Place F) :=
  transportConditions (partRep A D i) (partOp A D i) (partOp_commute A D i) (partOp_pow_prime D i)
    χ (leftCoordinates D hP hxy hT) (leftCoordinates_stable D hP hxy hT) A.badPrimes
    (partConditions A D i) v

def rightConditions (v : Place F) :=
  transportConditions (partRep A D j) (partOp A D j) (partOp_commute A D j) (partOp_pow_prime D j)
    χ (rightCoordinates D hP hxy hT) (rightCoordinates_stable D hP hxy hT) A.badPrimes
    (partConditions A D j) v

theorem finrank_partSelmer_left :
    Module.finrank ℚ_[p] (selmerP p L (partRep A D i) (partOp A D i) A.badPrimes
      (partConditions A D i) χ) =
      Module.finrank ℚ_[p]
        (rationalSelmer (leftRep D hP hxy hT χ) (leftConditions D hP hxy hT χ)) :=
  finrank_selmerP_eq _ _ _ _ _ _ _ _ _

theorem finrank_partSelmer_right :
    Module.finrank ℚ_[p] (selmerP p L (partRep A D j) (partOp A D j) A.badPrimes
      (partConditions A D j) χ) =
      Module.finrank ℚ_[p]
        (rationalSelmer (rightRep D hP hxy hT χ) (rightConditions D hP hxy hT χ)) :=
  finrank_selmerP_eq _ _ _ _ _ _ _ _ _

theorem leftConditions_eq_bot {q : PrimeIdeal F} (hq : q ∉ A.badPrimes) :
    leftConditions D hP hxy hT χ (.inl q) = ⊥ := by
  unfold leftConditions transportConditions
  simp only [show ¬ IsOld A.badPrimes (.inl q) from hq, ↓reduceIte]

theorem rightConditions_eq_bot {q : PrimeIdeal F} (hq : q ∉ A.badPrimes) :
    rightConditions D hP hxy hT χ (.inl q) = ⊥ := by
  unfold rightConditions transportConditions
  simp only [show ¬ IsOld A.badPrimes (.inl q) from hq, ↓reduceIte]

end B0199.Cyclic
