module

public import B0192.Hughes.TwistConjugation

@[expose] public section

namespace B0192

open MulAction

variable {U G D V : Type*} [Group U] [Group G] [DivisionRing D] [MulAction G V]

inductive TwistRelation (deg : U →* G) (φ : U →* Dˣ) {J : Subgroup G}
    (ψ : J →* Multiplicative ℤ) (r c : V) : D → CentralLaurentSeries D → Prop
  | zero : TwistRelation deg φ ψ r c 0 0
  | add {a b a' b'} : TwistRelation deg φ ψ r c a a' → TwistRelation deg φ ψ r c b b' →
      TwistRelation deg φ ψ r c (a + b) (a' + b')
  | term {P : Subgroup G} {k : unitClosure deg φ P →+* CentralLaurentSeries D}
      (hk : IsCharacterTwist deg φ ψ P k) (a : unitClosure deg φ P)
      (h g : U) (hh : deg h ∈ J) (hg : deg g ∈ J)
      (hr : deg h • (deg g • c) = r) (hp : P ≤ stabilizer G (deg g • c)) :
      TwistRelation deg φ ψ r c ((φ h : D) * a.val * (φ g : D))
        (twistedUnit deg φ ψ h * k a * twistedUnit deg φ ψ g)

variable {deg : U →* G} {φ : U →* Dˣ} {J : Subgroup G}
  {ψ : J →* Multiplicative ℤ} {r c : V} {d : D} {e : CentralLaurentSeries D}

theorem TwistRelation.eq_zero_of_not_iff (h : TwistRelation deg φ ψ r c d e) (x : V)
    (hn : ¬ ((∃ u, deg u ∈ J ∧ deg u • x = r) ↔ (∃ u, deg u ∈ J ∧ deg u • x = c))) :
    d = 0 ∧ e = 0 := by
  induction h with
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ h₁ h₂ => rw [h₁.1, h₁.2, h₂.1, h₂.2, add_zero, add_zero]; exact ⟨rfl, rfl⟩
  | term _ _ h g hh hg hr _ =>
    exfalso
    apply hn
    constructor
    · rintro ⟨u, hu, hx⟩
      exact ⟨g⁻¹ * (h⁻¹ * u), by
        rw [map_mul, map_mul, map_inv, map_inv]
        exact J.mul_mem (J.inv_mem hg) (J.mul_mem (J.inv_mem hh) hu), by
        rw [map_mul, map_mul, map_inv, map_inv, mul_smul, mul_smul, hx, ← hr,
          inv_smul_smul, inv_smul_smul]⟩
    · rintro ⟨u, hu, hx⟩
      exact ⟨h * (g * u), by
        rw [map_mul, map_mul]
        exact J.mul_mem hh (J.mul_mem hg hu), by
        rw [map_mul, map_mul, mul_smul, mul_smul, hx, hr]⟩

theorem TwistRelation.exists_normalization (h : TwistRelation deg φ ψ r c d e)
    {x : V} {l : unitClosure deg φ (J ⊓ stabilizer G x) →+* CentralLaurentSeries D}
    (hl : IsCharacterTwist deg φ ψ (J ⊓ stabilizer G x) l)
    {s t : U} (hs : deg s ∈ J) (ht : deg t ∈ J)
    (hs' : deg s • r = x) (ht' : deg t • x = c) :
    ∃ b : unitClosure deg φ (J ⊓ stabilizer G x),
      b.val = (φ s : D) * d * (φ t : D) ∧
      l b = twistedUnit deg φ ψ s * e * twistedUnit deg φ ψ t := by
  induction h with
  | zero => exact ⟨0, by simp, by simp⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a, ha, ha'⟩ := h₁
    obtain ⟨b, hb, hb'⟩ := h₂
    exact ⟨a + b, by rw [Subfield.coe_add, ha, hb, mul_add, add_mul],
      by rw [map_add, ha', hb', mul_add, add_mul]⟩
  | @term P k hk a h g hh hg hr hp =>
    have hu : deg (s * h) ∈ J := by rw [map_mul]; exact J.mul_mem hs hh
    have hv : deg (g * t) ∈ J := by rw [map_mul]; exact J.mul_mem hg ht
    have hx : deg (s * h) • (deg g • c) = x := by rw [map_mul, mul_smul, hr, hs']
    have hm : deg (s * h * (g * t)) ∈ J ⊓ stabilizer G x := by
      rw [map_mul]
      exact ⟨J.mul_mem hu hv, by
        change (deg (s * h) * deg (g * t)) • x = x
        rw [mul_smul, map_mul deg g, mul_smul, ht', hx]⟩
    have hc (z : G) (hz : z ∈ P) :
        deg (s * h) * z * (deg (s * h))⁻¹ ∈ J ⊓ stabilizer G x := by
      refine ⟨J.mul_mem (J.mul_mem hu (hk.1 hz)) (J.inv_mem hu), ?_⟩
      have he := mem_stabilizer_iff.mp (hp hz)
      change (deg (s * h) * z * (deg (s * h))⁻¹) • x = x
      rw [mul_smul, mul_smul, ← hx, inv_smul_smul, he]
    let b : unitClosure deg φ (J ⊓ stabilizer G x) :=
      ⟨unitConjugation φ (s * h) a, unitConjugation_mem_of_le deg φ hc a.2⟩
    refine ⟨b * ⟨_, unit_mem_unitClosure deg φ hm⟩, ?_, ?_⟩
    · rw [Subfield.coe_mul]
      change unitConjugation φ (s * h) a * (φ (s * h * (g * t)) : D) = _
      rw [unitConjugation_apply, map_mul φ (s * h), Units.val_mul, mul_assoc,
        Units.inv_mul_cancel_left, map_mul, map_mul, Units.val_mul, Units.val_mul]
      simp only [mul_assoc]
    · have hb := hk.conjugation hl hu hc a
      rw [map_mul, show l b = _ from hb, hl.2 _ hm, twistedUnit_mul hu hv, mul_assoc,
        inv_mul_cancel_left₀ (twistedUnit_ne_zero hu), twistedUnit_mul hs hh,
        twistedUnit_mul hg ht]
      simp only [mul_assoc]

end B0192
