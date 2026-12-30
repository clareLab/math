module

public import B0192.Hughes.Monomial

@[expose] public section

namespace B0192

open SkewLaurentSeries

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {H J : Subgroup G}

noncomputable def twistedUnit (deg : U →* G) (φ : U →* Dˣ)
    (ψ : J →* Multiplicative ℤ) (x : U) : CentralLaurentSeries D :=
  single (φ x : D) (characterExponent ψ (deg x))

variable {ψ : J →* Multiplicative ℤ}

theorem twistedUnit_one (deg : U →* G) (φ : U →* Dˣ) (ψ : J →* Multiplicative ℤ) :
    twistedUnit deg φ ψ 1 = 1 := by
  rw [twistedUnit, map_one, map_one, characterExponent_eq _ J.one_mem]
  change single (1 : D) (ψ 1).toAdd = (1 : CentralLaurentSeries D)
  rw [map_one, toAdd_one, single_zero_one]

theorem twistedUnit_mul {x y : U} (hx : deg x ∈ J) (hy : deg y ∈ J) :
    twistedUnit deg φ ψ (x * y) = twistedUnit deg φ ψ x * twistedUnit deg φ ψ y := by
  unfold twistedUnit
  rw [map_mul, map_mul, Units.val_mul, single_mul_single, one_zpow,
    characterExponent_eq _ (J.mul_mem hx hy), characterExponent_eq _ hx,
    characterExponent_eq _ hy]
  change single _ (ψ ((⟨deg x, hx⟩ : J) * ⟨deg y, hy⟩)).toAdd = _
  rw [map_mul, toAdd_mul]
  rfl

theorem twistedUnit_inv {x : U} (hx : deg x ∈ J) :
    twistedUnit deg φ ψ x⁻¹ = (twistedUnit deg φ ψ x)⁻¹ := by
  have hi : deg x⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem hx
  exact eq_inv_of_mul_eq_one_left (by
    rw [← twistedUnit_mul hi hx, inv_mul_cancel, twistedUnit_one])

theorem twistedUnit_ne_zero {x : U} (hx : deg x ∈ J) : twistedUnit deg φ ψ x ≠ 0 := by
  have hi : deg x⁻¹ ∈ J := by rw [map_inv]; exact J.inv_mem hx
  intro h
  have he := twistedUnit_mul (φ := φ) (ψ := ψ) hi hx
  rw [inv_mul_cancel, twistedUnit_one, h, mul_zero] at he
  exact one_ne_zero he

def IsCharacterTwist (deg : U →* G) (φ : U →* Dˣ) (ψ : J →* Multiplicative ℤ)
    (H : Subgroup G) (k : unitClosure deg φ H →+* CentralLaurentSeries D) : Prop :=
  H ≤ J ∧ ∀ u (hu : deg u ∈ H),
    k ⟨φ u, unit_mem_unitClosure deg φ hu⟩ = twistedUnit deg φ ψ u

theorem exists_characterTwist (hd : Function.Surjective deg) (h : H ≤ J)
    (hi : ∀ β : H →* Multiplicative ℤ, Function.Surjective β → IsPowerIndependent deg φ β)
    (ψ : J →* Multiplicative ℤ) :
    ∃ k, IsCharacterTwist deg φ ψ H k := by
  let α := ψ.comp (Subgroup.inclusion h)
  have he (u : U) (hu : deg u ∈ H) : characterExponent ψ (deg u) =
      (α ⟨deg u, hu⟩).toAdd := characterExponent_eq ψ (h hu)
  by_cases ha : ∃ z, α z ≠ 1
  · obtain ⟨z, hz⟩ := ha
    obtain ⟨m, t, ht, β, hm, hb, he'⟩ := exists_divisor_hom (le_refl H) α ⟨z, z.2, hz⟩
    have hs : Function.Surjective β := fun a => ⟨(⟨t, ht⟩ : H) ^ a.toAdd, by
      rw [map_zpow, hb, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
    obtain ⟨j, hj⟩ := (hi β hs).exists_central_twist hd hs
    let c : ℤ → D := fun _ => 1
    have hc (a b : ℤ) (e : D) :
        RingHom.id D (((1 : RingAut D) ^ a) e) * c (a + b) =
          c a * ((1 : RingAut D) ^ ((m : ℤ) * a)) (RingHom.id D e * c b) := by
      rw [one_zpow, one_zpow, show c a = 1 from rfl, one_mul]
      rfl
    let q := transportHom (σ := 1) (τ := 1) (RingHom.id D) c hm rfl hc
    refine ⟨q.comp j, h, fun u hu => ?_⟩
    rw [RingHom.comp_apply, hj u hu, twistedUnit, he u hu, he' _ hu, characterExponent_eq _ hu]
    change transport (τ := 1) (RingHom.id D) c hm
      (single _ _ : CentralLaurentSeries D) = _
    rw [transport_single]
    simp [c]
  · push Not at ha
    refine ⟨(C 1).comp (unitClosure deg φ H).subtype, h, fun u hu => ?_⟩
    rw [RingHom.comp_apply, C_apply, twistedUnit, he u hu, ha, toAdd_one]
    rfl

end B0192
