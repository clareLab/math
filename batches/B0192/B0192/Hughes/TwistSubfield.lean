module

public import B0192.Hughes.TwistConjugation

public section

namespace B0192

open SkewLaurentSeries

variable {U G D : Type*} [Group U] [Group G] [DivisionRing D]
  {deg : U →* G} {φ : U →* Dˣ} {P J : Subgroup G}
  {ψ : J →* Multiplicative ℤ} {k : unitClosure deg φ P →+* CentralLaurentSeries D}

theorem IsCharacterTwist.coeff_mem (hk : IsCharacterTwist deg φ ψ P k)
    (a : unitClosure deg φ P) (n : ℤ) : (k a).coeff n ∈ unitClosure deg φ P := by
  let F := unitClosure deg φ P
  let c : ℤ → D := fun _ => 1
  have hc (i j : ℤ) (e : F) :
      F.subtype (((1 : RingAut F) ^ i) e) * c (i + j) =
        c i * ((1 : RingAut D) ^ ((1 : ℕ) * i)) (F.subtype e * c j) := by
    rw [one_zpow, one_zpow, show c i = 1 from rfl, one_mul]
    rfl
  let f := transportHom (σ := 1) (τ := 1) F.subtype c (m := 1) one_pos rfl hc
  have h : ∃ b, f b = k a := by
    induction a using unitClosure_induction with
    | gen u hu =>
      let y : F := ⟨_, unit_mem_unitClosure deg φ hu⟩
      refine ⟨single y (characterExponent ψ (deg u)), ?_⟩
      rw [hk.2 u hu, twistedUnit]
      change transport (τ := 1) F.subtype c (m := 1) one_pos
        (single y _ : CentralLaurentSeries F) = _
      rw [transport_single, Nat.cast_one, one_mul]
      simp [c, y]
    | one => exact ⟨1, by rw [map_one, map_one]⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨b, hb⟩ := h₁
      obtain ⟨d, hd⟩ := h₂
      exact ⟨b + d, by rw [map_add, hb, hd, map_add]⟩
    | mul _ _ h₁ h₂ =>
      obtain ⟨b, hb⟩ := h₁
      obtain ⟨d, hd⟩ := h₂
      exact ⟨b * d, by rw [map_mul, hb, hd, map_mul]⟩
    | neg _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨-b, by rw [map_neg, hb, map_neg]⟩
    | inv _ h =>
      obtain ⟨b, hb⟩ := h
      exact ⟨b⁻¹, by rw [map_inv₀, hb, map_inv₀]⟩
  obtain ⟨b, hb⟩ := h
  rw [← hb]
  change (transport (τ := 1) F.subtype c (m := 1) one_pos b).coeff n ∈ F
  rw [coeff_transport]
  have he := transportCoeff_mul_left F.subtype c (m := 1) one_pos b n
  rw [Nat.cast_one, one_mul] at he
  rw [he, show c n = 1 from rfl, mul_one]
  exact (b.coeff n).2

theorem IsCharacterTwist.eq_one_of_constant
    (hk : IsCharacterTwist deg φ ψ P k) (a : unitClosure deg φ P)
    (ha : ∀ n : ℤ, k a = single a.val n →
      ψ.comp (Subgroup.inclusion hk.1) = 1 ∧ n = 0)
    {g : U} (hg : deg g ∈ J)
    (he : k a * twistedUnit deg φ ψ g = C 1 (a.val * (φ g : D))) :
    ψ.comp (Subgroup.inclusion hk.1) = 1 ∧ ψ ⟨deg g, hg⟩ = 1 := by
  let m := characterExponent ψ (deg g)
  have he' : k a = single a.val (-m) := by
    apply mul_right_cancel₀ (twistedUnit_ne_zero (φ := φ) (ψ := ψ) hg)
    rw [he, twistedUnit, single_mul_single, one_zpow, C_apply]
    unfold m
    rw [neg_add_cancel]
    rfl
  obtain ⟨h, hm⟩ := ha _ he'
  have hm' := neg_eq_zero.mp hm
  unfold m at hm'
  rw [characterExponent_eq _ hg] at hm'
  exact ⟨h, Multiplicative.toAdd.injective hm'⟩

end B0192
