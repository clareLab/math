module

public import B0199.Cohomology.InfinitePlaces

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

structure IsPerfectIntegralPairing (σ τ : IntegralRepresentation p Gal(L/F) m)
    (P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)) : Prop where
  integral : ∀ x ∈ integralCube p m, ∀ y ∈ integralCube p m, ‖P x y‖ ≤ 1
  left_dual : ∀ x, (∀ y ∈ integralCube p m, ‖P x y‖ ≤ 1) → x ∈ integralCube p m
  right_dual : ∀ y, (∀ x ∈ integralCube p m, ‖P x y‖ ≤ 1) → y ∈ integralCube p m
  cyclotomic : ∀ g x y, P (σ.toFun g x) (τ.toFun g y) = (cyclotomicP p L g : ℚ_[p]) * P x y

variable {σ τ : IntegralRepresentation p Gal(L/F) m} {P : LinearMap.BilinForm ℚ_[p] (SpaceP p m)}
  (hσ : ContinuousIntegral σ) (hτ : ContinuousIntegral τ) (hP : IsPerfectIntegralPairing σ τ P)

theorem lift_zero_level {n : ℕ} : lift (0 : Fin m → ZMod (p ^ n)) = (0 : SpaceP p m) :=
  funext fun i => by simp [lift]

include hP in
theorem reductionP_pairing_eq {n : ℕ} {x x' y y' : SpaceP p m}
    (hx' : x' ∈ integralCube p m) (hy : y ∈ integralCube p m) (hy' : y' ∈ integralCube p m)
    (hxx : CongruentMod n x x') (hyy : CongruentMod n y y') :
    reductionP p n (P x y) = reductionP p n (P x' y') := by
  obtain ⟨s, hs, es⟩ := hxx
  obtain ⟨t, ht, et⟩ := hyy
  have e : P x y - P x' y' = (p : ℚ_[p]) ^ n * (P s y + P x' t) := by
    have h1 : x = x' + (p : ℚ_[p]) ^ n • s := by rw [← es]; abel
    have h2 : y = y' + (p : ℚ_[p]) ^ n • t := by rw [← et]; abel
    rw [h1, h2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  exact reductionP_eq_of_sub p (hP.integral _ hx' _ hy')
    (norm_add_le_one p (hP.integral _ hs _ hy) (hP.integral _ hx' _ ht)) e

def levelPairing (n : ℕ) :
    (levelModule σ hσ n).M →+ (levelModule τ hτ n).M →+ ZMod (p ^ n) where
  toFun a :=
    { toFun := fun b => reductionP p n (P (lift a) (lift b))
      map_zero' := by
        change reductionP p n (P (lift a) (lift (0 : Fin m → ZMod (p ^ n)))) = 0
        rw [lift_zero_level, map_zero]
        exact reductionP_of_norm p (by simp) |>.trans (by
          rw [show integralOf p (0 : ℚ_[p]) (by simp) = 0 from PadicInt.ext rfl, map_zero])
      map_add' := fun b b' => by
        change reductionP p n (P (lift a) (lift (b + b'))) =
          reductionP p n (P (lift a) (lift b)) + reductionP p n (P (lift a) (lift b'))
        rw [← reductionP_add p (hP.integral _ (lift_mem a) _ (lift_mem b))
          (hP.integral _ (lift_mem a) _ (lift_mem b')), ← map_add]
        exact reductionP_pairing_eq hP (lift_mem a) (lift_mem _)
          (fun i => norm_add_le_one p (lift_mem b i) (lift_mem b' i)) (CongruentMod.refl _ _)
          (congruentMod_lift_add b b') }
  map_zero' := by
    ext b
    change reductionP p n (P (lift (0 : Fin m → ZMod (p ^ n))) (lift b)) = 0
    rw [lift_zero_level, map_zero, LinearMap.zero_apply]
    exact reductionP_of_norm p (by simp) |>.trans (by
      rw [show integralOf p (0 : ℚ_[p]) (by simp) = 0 from PadicInt.ext rfl, map_zero])
  map_add' a a' := by
    ext b
    change reductionP p n (P (lift (a + a')) (lift b)) =
      reductionP p n (P (lift a) (lift b)) + reductionP p n (P (lift a') (lift b))
    rw [← reductionP_add p (hP.integral _ (lift_mem a) _ (lift_mem b))
      (hP.integral _ (lift_mem a') _ (lift_mem b)), ← LinearMap.add_apply, ← map_add]
    exact reductionP_pairing_eq hP
      (fun i => norm_add_le_one p (lift_mem a i) (lift_mem a' i)) (lift_mem b) (lift_mem b)
      (congruentMod_lift_add a a') (CongruentMod.refl _ _)

theorem levelPairing_apply (n : ℕ) (a : (levelModule σ hσ n).M) (b : (levelModule τ hτ n).M) :
    levelPairing hσ hτ hP n a b = reductionP p n (P (lift a) (lift b)) := rfl

theorem levelPairing_smul (n : ℕ) (g : Gal(L/F)) (a : (levelModule σ hσ n).M)
    (b : (levelModule τ hτ n).M) :
    levelPairing hσ hτ hP n (g • a) (g • b) =
      PadicInt.toZModPow n (cyclotomicP p L g) * levelPairing hσ hτ hP n a b := by
  rw [levelPairing_apply, levelPairing_apply]
  change reductionP p n (P (lift (σ.levelMatrix n g *ᵥ a)) (lift (τ.levelMatrix n g *ᵥ b))) = _
  have hσa := σ.congruentMod_lift_apply g a
  have hτb := τ.congruentMod_lift_apply g b
  rw [reductionP_pairing_eq hP (σ.integral g _ (lift_mem a)) (lift_mem _)
    (τ.integral g _ (lift_mem b)) hσa hτb, hP.cyclotomic]
  have hκ : ‖((cyclotomicP p L g : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hPab := hP.integral _ (lift_mem a) _ (lift_mem b)
  rw [reductionP_of_norm p (norm_mul_le_one p hκ hPab), reductionP_of_norm p hPab, ← _root_.map_mul]
  congr 1

end B0199.Cyclic
