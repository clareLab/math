module

public import B0192.Hughes.TwistSubfield
public import B0192.Hughes.StabilizerTwist

@[expose] public section

namespace B0192

open SkewLaurentSeries MulAction

variable {U G D V : Type*} [Group U] [Group G] [DivisionRing D] [MulAction G V]
  {deg : U →* G} {φ : U →* Dˣ} {P E J : Subgroup G}
  {ψ : J →* Multiplicative ℤ} {k : unitClosure deg φ P →+* CentralLaurentSeries D}

theorem IsCharacterTwist.coeff_mem_of_conjugation (hk : IsCharacterTwist deg φ ψ P k)
    {s t g : U} (hp : ∀ p ∈ P, (deg s)⁻¹ * p * deg s ∈ E)
    (hg : (deg s)⁻¹ * deg g * deg t ∈ E) (a : unitClosure deg φ P) (n : ℤ) :
    (C 1 (φ s⁻¹ : D) * (k a * twistedUnit deg φ ψ g) * C 1 (φ t : D)).coeff n ∈
      unitClosure deg φ E := by
  rw [C_apply, C_apply, coeff_mul_single, sub_zero, coeff_single_mul, sub_zero,
    twistedUnit, coeff_mul_single, one_zpow, one_zpow, one_zpow]
  have hc (p : G) (h : p ∈ P) : deg s⁻¹ * p * (deg s⁻¹)⁻¹ ∈ E := by
    rw [map_inv, inv_inv]
    exact hp p h
  have hu : deg (s⁻¹ * g * t) ∈ E := by rw [map_mul, map_mul, map_inv]; exact hg
  have hm := mul_mem (unitConjugation_mem_of_le deg φ hc
    (hk.coeff_mem a (n - characterExponent ψ (deg g)))) (unit_mem_unitClosure deg φ hu)
  rw [unitConjugation_apply, map_mul, map_mul, Units.val_mul, Units.val_mul] at hm
  simp only [mul_assoc, Units.inv_mul_cancel_left] at hm
  change (φ s⁻¹ : D) * ((k a).coeff (n - characterExponent ψ (deg g)) * (φ g : D)) *
    (φ t : D) ∈ unitClosure deg φ E
  simpa only [mul_assoc] using hm

def IsEdgeTwist (V : Type*) [MulAction G V] (deg : U →* G) (φ : U →* Dˣ)
    (E : Subgroup G) (ψ : J →* Multiplicative ℤ) (s t : U) (q : D)
    (z : CentralLaurentSeries D) : Prop :=
  (∀ n, z.coeff n ∈ unitClosure deg φ E) ∧ (q = 0 → z = 0) ∧ (s = t → q = 1 → z = 1) ∧
    ∀ v : V, E ≤ stabilizer G v → ∀ h : U, deg h ∈ J →
      TwistRelation deg φ ψ (deg h • (deg s • v)) (deg t • v)
        ((φ h : D) * ((φ s : D) * q * (φ t⁻¹ : D)))
        (twistedUnit deg φ ψ h * (C 1 (φ s : D) * z * C 1 (φ t⁻¹ : D)))

theorem twistRelation_of_edge {s t g h : U}
    (hk : IsCharacterTwist deg φ ψ P k) (a : unitClosure deg φ P)
    (hh : deg h ∈ J) (hg : deg g ∈ J)
    (hp : ∀ p ∈ P, (deg s)⁻¹ * p * deg s ∈ E)
    (he : (deg s)⁻¹ * deg g * deg t ∈ E) {v : V} (hv : E ≤ stabilizer G v) :
    TwistRelation deg φ ψ (deg h • (deg s • v)) (deg t • v)
      ((φ h : D) * (a.val * (φ g : D)))
      (twistedUnit deg φ ψ h * (k a * twistedUnit deg φ ψ g)) := by
  have hgv : deg g • (deg t • v) = deg s • v := by
    have hu := mem_stabilizer_iff.mp (hv he)
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hu
  rw [← mul_assoc, ← mul_assoc]
  refine .term hk a h g hh hg (by rw [hgv]) ?_
  rw [hgv]
  intro p h
  have hu := mem_stabilizer_iff.mp (hv (hp p h))
  rw [mem_stabilizer_iff]
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hu

theorem constant_mul_inv (φ : U →* Dˣ) (s : U) (x : CentralLaurentSeries D) :
    C 1 (φ s : D) * (C 1 (φ s⁻¹ : D) * x) = x := by
  rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, map_one, one_mul]

theorem constant_inv_mul (φ : U →* Dˣ) (s : U) (x : CentralLaurentSeries D) :
    x * C 1 (φ s : D) * C 1 (φ s⁻¹ : D) = x := by
  rw [mul_assoc, ← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
    Units.val_one, map_one, mul_one]

end B0192
