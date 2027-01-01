module

public import B0199.Statements.Main
public import B0199.Pieces.Assembly
public import B0199.Cohomology.DualIdentity
public import B0199.Theorems.DualSelmer

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField IntegralRepresentation FiniteGaloisModule

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem eq_one_of_mul_self_eq_one (hp2 : p ≠ 2) {x : Multiplicative (ZMod p)} (hx : x * x = 1) :
    x = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have hle := Nat.le_of_dvd two_pos hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have ha : (2 : ZMod p) * Multiplicative.toAdd x = 0 := by
    rw [two_mul, ← toAdd_mul, hx, toAdd_one]
  exact Multiplicative.toAdd.injective ((mul_eq_zero.mp ha).resolve_left h2)

variable [IsAlgClosure F L] {A : CyclicRealization p F L}

open scoped Classical in
def LieBettiIdentityP (A : CyclicRealization p F L) : Prop :=
  ∀ (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (i : Fin D.length) (c : InfinitePlace F → Gal(L/F)),
    (∀ v, c v ∈ decomposition L (.inr v) ∧ c v * c v = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c v) →
    ∀ χ : PChar p F L,
      ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal,
          Module.finrank ℚ_[p] (partConditions A D i (.inl q)
            (χ.1.comp (decomposition L (.inl q)).subtype)) =
        ∑ v, Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i (c v) - LinearMap.id))

set_option maxHeartbeats 4000000 in
open scoped Classical in
theorem sum_leftConditions (hLE : LocalEulerCharacteristicFormula) (hF7 : LocalTorsionFiniteP A)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)
    (χ : PChar p F L) (hσ : ContinuousIntegral (leftRep D hP hxy hT χ))
    (hτ : ContinuousIntegral (rightRep D hP hxy hT χ)) :
    ∑ q ∈ A.badPrimes, Module.finrank ℚ_[p] (leftConditions D hP hxy hT χ (.inl q)) =
      ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal, Module.finrank ℚ_[p]
        (partConditions A D i (.inl q) (χ.1.comp (decomposition L (.inl q)).subtype)) := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q hq => ?_
  split_ifs with hpq
  · exact finrank_transportConditions (partRep A D i) (partOp A D i) (partOp_commute A D i)
      (partOp_pow_prime D i) χ (leftCoordinates D hP hxy hT) (leftCoordinates_stable D hP hxy hT)
      A.badPrimes (partConditions A D i) hq
  · have h0 : leftConditions D hP hxy hT χ (.inl q) = ⊥ := by
      refine eq_bot_iff.mpr fun x _ => ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [Submodule.mem_bot]
      exact localH1_eq_zero (σ := leftRep D hP hxy hT χ) (τ := rightRep D hP hxy hT χ) hσ hτ
        (isPerfectIntegralPairing_dot D hP hxy hT χ) hLE hpq
        (leftRep_fixed D hP hxy hT χ hF7 q) (rightRep_fixed D hP hxy hT χ hF7 q) z
    rw [h0, finrank_bot]

omit [IsAlgClosure F L] in
theorem finrank_ker_leftRep (hp2 : p ≠ 2)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) (hT : TorsionP A)
    (χ : PChar p F L) {g : Gal(L/F)} (hg : g * g = 1) :
    Module.finrank ℚ_[p] (LinearMap.ker ((leftRep D hP hxy hT χ).toFun g - LinearMap.id)) =
      Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i g - LinearMap.id)) :=
  finrank_ker_latticeRep _ _ _ _ _ _ _ (eq_one_of_mul_self_eq_one hp2 (by
    rw [← _root_.map_mul, hg, _root_.map_one]))

set_option maxHeartbeats 4000000 in
open scoped Classical in
theorem finrank_partSelmer_add_eq {𝒜 : CyclicRealizationClass} (hE : GeneralSelmerHypotheses 𝒜) (hp2
    : p ≠ 2) (hA : A ∈ 𝒜 p F L)
    (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
    {i j : Fin D.length} (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0)
    (c : InfinitePlace F → Gal(L/F))
    (hc : ∀ v, c v ∈ decomposition L (.inr v) ∧ c v * c v = 1 ∧
      ∀ g ∈ decomposition L (.inr v), g = 1 ∨ g = c v) (χ : PChar p F L) :
    FiniteDimensional ℚ_[p] (partSelmer A D i χ) ∧ FiniteDimensional ℚ_[p] (partSelmer A D j χ) ∧
    Module.finrank ℚ_[p] (partSelmer A D i χ) +
        ∑ v, Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i (c v) - LinearMap.id)) =
      Module.finrank ℚ_[p] (partSelmer A D j χ) +
        ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal,
          Module.finrank ℚ_[p] (partConditions A D i (.inl q)
            (χ.1.comp (decomposition L (.inl q)).subtype)) := by
  have hT := hE.torsion p F L A hA
  have hP := hE.polarisation p F L A hA
  have hN := hE.neronOggShafarevich p F L A hA
  have hF7 := hE.localTorsionFinite p F L A hA
  have hσ := continuousIntegral_leftRep D hP hxy hT χ (hE.continuity p F L A hA)
  have hτ := continuousIntegral_rightRep D hP hxy hT χ (hE.continuity p F L A hA)
  obtain ⟨hFDσ, hFDτ, key⟩ := finrank_rationalSelmer_add_eq_of_local hσ hτ
    (isPerfectIntegralPairing_dot D hP hxy hT χ) hE.greenbergWiles hE.localEulerCharacteristic
    hE.unramifiedOrthogonal hp2 (S := badSet A.badPrimes χ) (S₀ := A.badPrimes) hN.1
    (subset_badSet _ χ) (fun q hq g hg => leftRep_unramified D hP hxy hT χ hN hq hg)
    (fun q hq g hg => rightRep_unramified D hP hxy hT χ hN hq hg)
    (leftConditions D hP hxy hT χ) (rightConditions D hP hxy hT χ)
    (fun q hq => leftConditions_eq_bot D hP hxy hT χ hq)
    (fun q hq => rightConditions_eq_bot D hP hxy hT χ hq)
    (leftRep_fixed D hP hxy hT χ hF7) (rightRep_fixed D hP hxy hT χ hF7) c hc
    (exists_dual_badPrimes D hP hxy hT χ (hE.equivariance p F L A hA) (hE.faltings p F L A hA)
      (hE.twistKummerEnd p F L A hA) (hE.tateDuality p F L A hA) (hE.kummerLevels p F L A hA)
      hσ hτ)
  refine ⟨finiteDimensional_selmerP (partRep A D i) (partOp A D i) (partOp_commute A D i)
    (partOp_pow_prime D i) χ (leftCoordinates D hP hxy hT) (leftCoordinates_stable D hP hxy hT)
    A.badPrimes (partConditions A D i) (h := hFDσ),
    finiteDimensional_selmerP (partRep A D j) (partOp A D j) (partOp_commute A D j)
    (partOp_pow_prime D j) χ (rightCoordinates D hP hxy hT) (rightCoordinates_stable D hP hxy hT)
    A.badPrimes (partConditions A D j) (h := hFDτ), ?_⟩
  have e1 : Module.finrank ℚ_[p] (partSelmer A D i χ) = _ := finrank_partSelmer_left D hP hxy hT χ
  have e2 : Module.finrank ℚ_[p] (partSelmer A D j χ) = _ :=
    finrank_partSelmer_right D hP hxy hT χ
  have e3 := sum_leftConditions hE.localEulerCharacteristic hF7 D hP hxy hT χ hσ hτ
  have e4 : ∀ v, Module.finrank ℚ_[p] (LinearMap.ker ((leftRep D hP hxy hT χ).toFun (c v) -
      LinearMap.id)) = Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i (c v) - LinearMap.id)) :=
    fun v => finrank_ker_leftRep hp2 D hP hxy hT χ (hc v).2.1
  have e5 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => e4 v
  exact (congrArg₂ (· + ·) e1 e5.symm).trans (key.trans (congrArg₂ (· + ·) e2.symm e3))

set_option maxHeartbeats 4000000 in
theorem dualSelmer_of_lieBetti {𝒜 : CyclicRealizationClass} (hE : GeneralSelmerHypotheses 𝒜) (hp2 :
    p ≠ 2) (hA : A ∈ 𝒜 p F L)
    (hLB : LieBettiIdentityP A) : DualSelmerP A := by
  intro D i j hxy χ
  choose c hc using fun v : InfinitePlace F => exists_conjugation (L := L) v
  obtain ⟨hfi, hfj, he⟩ := finrank_partSelmer_add_eq hE hp2 hA D hxy c hc χ
  refine ⟨hfi, hfj, ?_⟩
  exact Nat.add_right_cancel (he.trans (congrArg (_ + ·) (hLB D i c hc χ)))

end B0199.Cyclic
