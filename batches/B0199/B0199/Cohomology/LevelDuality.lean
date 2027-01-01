module

public import B0199.Cohomology.LevelPairing

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}
  {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)

theorem norm_le_of_reductionP_eq_zero {n : ℕ} {q : ℚ_[p]} (hq : ‖q‖ ≤ 1)
    (h : reductionP p n q = 0) : ‖q‖ ≤ ((p : ℝ)⁻¹) ^ n := by
  have h0 : reductionP p n (0 : ℚ_[p]) = 0 := by
    rw [reductionP_of_norm p (by simp),
      show integralOf p (0 : ℚ_[p]) (by simp) = 0 from PadicInt.ext rfl, map_zero]
  have := norm_sub_le_of_reductionP_eq hq (by simp) (h.trans h0.symm)
  rwa [sub_zero] at this

include hP in
theorem mem_pow_of_pairing {n : ℕ} {x : SpaceP p m}
    (h : ∀ y ∈ integralCube p m, ‖P x y‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    CongruentMod n x 0 := by
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmem : ((p : ℚ_[p]) ^ n)⁻¹ • x ∈ integralCube p m := by
    refine hP.left_dual _ fun y hy => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_p_pow]
    calc (((p : ℝ)⁻¹) ^ n)⁻¹ * ‖P x y‖ ≤ (((p : ℝ)⁻¹) ^ n)⁻¹ * ((p : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left (h y hy) (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _
          (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))
  exact ⟨_, hmem, by rw [sub_zero, smul_smul, mul_inv_cancel₀ hpn, one_smul]⟩

include hP in
theorem mem_pow_of_pairing_right {n : ℕ} {y : SpaceP p m}
    (h : ∀ x ∈ integralCube p m, ‖P x y‖ ≤ ((p : ℝ)⁻¹) ^ n) :
    CongruentMod n y 0 := by
  have hpn : ((p : ℚ_[p]) ^ n) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hmem : ((p : ℚ_[p]) ^ n)⁻¹ • y ∈ integralCube p m := by
    refine hP.right_dual _ fun x hx => ?_
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, norm_p_pow]
    calc (((p : ℝ)⁻¹) ^ n)⁻¹ * ‖P x y‖ ≤ (((p : ℝ)⁻¹) ^ n)⁻¹ * ((p : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left (h x hx) (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _
          (inv_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)))
  exact ⟨_, hmem, by rw [sub_zero, smul_smul, mul_inv_cancel₀ hpn, one_smul]⟩

theorem levelPairing_left_perfect (n : ℕ) (a : (levelModule σ hσ n).M)
    (ha : ∀ b, levelPairing hσ hτ hP n a b = 0) : a = 0 := by
  have hx : CongruentMod n (lift a) 0 := by
    refine mem_pow_of_pairing hP fun y hy => ?_
    have e := ha (reduce n y)
    change reductionP p n (P (lift a) (lift (reduce n y))) = 0 at e
    rw [reductionP_pairing_eq hP (lift_mem a) (lift_mem _) hy (CongruentMod.refl n _)
      (CongruentMod.lift_reduce hy)] at e
    exact norm_le_of_reductionP_eq_zero (hP.integral _ (lift_mem a) _ hy) e
  have e := hx.reduce_eq (fun i => by simp)
  rw [reduce_lift_level hσ a, reduce_zero] at e
  exact e

theorem levelPairing_right_perfect (n : ℕ) (b : (levelModule τ hτ n).M)
    (hb : ∀ a, levelPairing hσ hτ hP n a b = 0) : b = 0 := by
  have hy : CongruentMod n (lift b) 0 := by
    refine mem_pow_of_pairing_right hP fun x hx => ?_
    have e := hb (reduce n x)
    change reductionP p n (P (lift (reduce n x)) (lift b)) = 0 at e
    rw [reductionP_pairing_eq hP hx (lift_mem b) (lift_mem b) (CongruentMod.lift_reduce hx)
      (CongruentMod.refl n _)] at e
    exact norm_le_of_reductionP_eq_zero (hP.integral _ hx _ (lift_mem b)) e
  have e := hy.reduce_eq (fun i => by simp)
  rw [reduce_lift_level hτ b, reduce_zero] at e
  exact e

variable [NumberField F] [IsAlgClosure F L] {S : Finset (PrimeIdeal F)}
  {R : ∀ v : Place F, Submodule ℚ_[p] (H1P p (σ.restrictTo (decomposition L v)))}

omit [IsAlgClosure F L] in
theorem levelConditions_unramified {q : PrimeIdeal F} (hq : q ∉ S) (n : ℕ) :
    (levelConditions hσ S R n (.inl q) : Set ((levelModule σ hσ n).H1 _)) =
      (levelModule σ hσ n).unramifiedClasses q := by
  classical
  simp only [levelConditions, hq, ↓reduceIte]
  rfl

theorem greenbergWiles_levels (hGW : GreenbergWilesFormula)
    (hS : ∀ q : PrimeIdeal F, (p : 𝓞 F) ∈ q.asIdeal → q ∈ S)
    (hun : ∀ q ∉ S, ∀ g ∈ (primeAbove L q).inertia Gal(L/F), σ.toFun g = 1) (n : ℕ) :
    let X := levelModule σ hσ n
    let Y := levelModule τ hτ n
    let e := levelPairing hσ hτ hP n
    let C := levelConditions hσ S R n
    (X.finiteSelmer fun v => C v).Finite ∧
    (Y.finiteSelmer fun v => X.orthogonalClasses p n Y e v (C v)).Finite ∧
    Nat.card (X.finiteSelmer fun v => C v) * Nat.card (Y.invariants ⊤) *
        (∏ q ∈ S, Nat.card (X.invariants (decomposition L (.inl q)))) *
        ∏ v : InfinitePlace F, Nat.card (X.invariants (decomposition L (.inr v))) =
      Nat.card (Y.finiteSelmer fun v => X.orthogonalClasses p n Y e v (C v)) *
        Nat.card (X.invariants ⊤) * (∏ q ∈ S, Nat.card (C (.inl q))) *
        ∏ v : InfinitePlace F, Nat.card (C (.inr v)) := by
  intro X Y e C
  refine hGW p F L n X Y e S C (levelPairing_smul hσ hτ hP n)
    (levelPairing_left_perfect hσ hτ hP n) (levelPairing_right_perfect hσ hτ hP n) hS
    (fun q hq g hg x => ?_) (fun q hq => levelConditions_unramified hσ hq n)
  change σ.levelMatrix n g *ᵥ x = x
  rw [levelMatrix_eq_one_of_eq_one (hun q hq g hg)]
  exact Matrix.one_mulVec _

end B0199.Cyclic
