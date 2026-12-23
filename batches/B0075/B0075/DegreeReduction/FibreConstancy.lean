module

public import B0075.DegreeReduction.Completion
public import B0075.DegreeReduction.Fourier
public import B0075.DegreeReduction.Inverse
public import B0075.Gowers.CauchySchwarz

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

theorem conjPow_indicator (j : ℕ) (P : Prop) [Decidable P] :
    conjPow j (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [conjPow_succ, ih]; split_ifs <;> simp

theorem card_support_one (n : ℕ) : #(support (1 : Fin n → Fin 2)) = n := by
  simp [support]

variable {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
  {X : Type*} [Fintype X] [DecidableEq X] (S : Nilspace X)

omit [DecidableEq V] in
theorem norm_sum_indicator_mul_le {k : ℕ} (hk : S.IsStep k) {φ : V → X}
    (hφ : (CubeStructure.degree 1 V).IsMorphism S.toCubeStructure φ) (x₀ : X) {d : ℕ}
    (hd : k + 1 ≤ d) (u w : V → UnitAddCircle) (hw : IsNonclassicalPoly (d - 1) w) {τ : ℝ}
    (hτ : 0 ≤ τ)
    (hu : ‖gowersNormPow d (fun y => (AddCircle.toCircle (((-1 : ℤ) ^ (k + 1)) • u y) : ℂ))‖ <
      τ ^ (2 ^ d)) :
    ‖∑ z, (if φ z = x₀ then (1 : ℂ) else 0) * AddCircle.toCircle (u z + w z)‖ ≤
      Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ) := by
  set c : ℤ := (-1) ^ (k + 1)
  have hcc : c * c = 1 := by
    simp only [c]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  let G : ((Fin (k + 1) → Fin 2) → X) → (Fin (k + 1) → Fin 2) → V → ℂ := fun c' ω y =>
    if ω = (1 : Fin (k + 1) → Fin 2) then (AddCircle.toCircle (c • (u y + w y)) : ℂ)
    else if φ y = c' ω then 1 else 0
  have hcube : ∀ (c' : (Fin (k + 1) → Fin 2) → X) (x : V) (h : Fin (k + 1) → V),
      cubeProduct (G c') x h = (∏ ω ∈ univ.erase (1 : Fin (k + 1) → Fin 2),
        (if φ (x + cubeSum ω h) = c' ω then (1 : ℂ) else 0)) *
          AddCircle.toCircle (u (x + cubeSum (1 : Fin (k + 1) → Fin 2) h) +
            w (x + cubeSum (1 : Fin (k + 1) → Fin 2) h)) := by
    intro c' x h
    rw [cubeProduct, ← prod_erase_mul _ _ (mem_univ (1 : Fin (k + 1) → Fin 2))]
    congr 1
    · refine prod_congr rfl fun ω hω => ?_
      simp only [G, (mem_erase.1 hω).1, ↓reduceIte, conjPow_indicator]
    · simp only [G, ↓reduceIte, card_support_one, conjPow_toCircle, smul_smul]
      rw [show (-1 : ℤ) ^ (k + 1) * c = 1 from hcc, one_smul]
  have hd1 : d - 1 + 1 = d := by omega
  have hinner : ∀ c' : (Fin (k + 1) → Fin 2) → X, ‖gowersInner (k + 1) (G c')‖ ≤ τ := by
    intro c'
    have h1 := norm_gowersInner_pow_le k (1 : Fin (k + 1) → Fin 2) (G c') fun ω hω y => by
      simp only [G, hω, ↓reduceIte]
      split_ifs <;> simp
    have h2 : G c' (1 : Fin (k + 1) → Fin 2) =
        fun y => (AddCircle.toCircle (c • u y) : ℂ) *
          conj (AddCircle.toCircle (-(c • w y)) : ℂ) := by
      funext y
      simp only [G, ↓reduceIte, smul_add]
      rw [← coe_toCircle_sub, sub_neg_eq_add]
    have hneg : IsNonclassicalPoly (d - 1) (fun y => -(c • w y)) := by
      have := hw.zsmul (-c)
      simpa only [neg_smul] using this
    have h3 : gowersNormPow d (G c' (1 : Fin (k + 1) → Fin 2)) =
        gowersNormPow d (fun y => (AddCircle.toCircle (c • u y) : ℂ)) := by
      rw [h2, ← hd1]
      exact gowersNormPow_mul_conj_toCircle _ _ hneg
    have h4 := norm_gowersNormPow_pow_le (k + 1) (d - (k + 1)) (G c' (1 : Fin (k + 1) → Fin 2))
    rw [show k + 1 + (d - (k + 1)) = d by omega, h3] at h4
    have h6 : ‖gowersInner (k + 1) (G c')‖ ^ (2 ^ d) =
        (‖gowersInner (k + 1) (G c')‖ ^ 2 ^ (k + 1)) ^ (2 ^ (d - (k + 1))) := by
      rw [← pow_mul, ← pow_add, show k + 1 + (d - (k + 1)) = d by omega]
    have h7 := pow_le_pow_left₀ (by positivity) h1 (2 ^ (d - (k + 1)))
    have h5 : ‖gowersInner (k + 1) (G c')‖ ^ (2 ^ d) < τ ^ (2 ^ d) := by
      rw [h6]
      exact lt_of_le_of_lt (h7.trans h4) hu
    by_contra hlt
    push Not at hlt
    exact absurd h5 (not_lt.2 (pow_le_pow_left₀ hτ hlt.le _))
  have hsum : ∑ z, (if φ z = x₀ then (1 : ℂ) else 0) * AddCircle.toCircle (u z + w z) =
      Fintype.card V * ∑ c' ∈ completions S (k + 1) x₀, gowersInner (k + 1) (G c') := by
    rw [sum_eq_card_mul_expect_cube (s := k + 1)]
    congr 1
    simp only [gowersInner, hcube]
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun h _ => ?_
    rw [indicator_eq_sum_completions S hk hφ x₀ x h, sum_mul]
  rw [hsum, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ‖∑ c' ∈ completions S (k + 1) x₀, gowersInner (k + 1) (G c')‖ ≤
        ∑ c' ∈ completions S (k + 1) x₀, ‖gowersInner (k + 1) (G c')‖ := norm_sum_le _ _
    _ ≤ ∑ _c' ∈ completions S (k + 1) x₀, τ := sum_le_sum fun c' _ => hinner c'
    _ = (completions S (k + 1) x₀).card * τ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card X ^ (2 ^ (k + 1)) * τ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ
      exact_mod_cast card_completions_le S (k + 1) x₀

omit [DecidableEq V] in
theorem eq_of_small_gowersNormPow {k : ℕ} (hk : S.IsStep k) {φ : V → X}
    (hφ : (CubeStructure.degree 1 V).IsMorphism S.toCubeStructure φ) {Q : ℕ} [NeZero Q]
    {b ℓ d : ℕ} (hd : k + 1 ≤ d) (P : V → Fin b → ZMod Q)
    (L : V → Fin ℓ → ZMod Q) (hL : ∀ i, IsNonclassicalPoly (d - 1) (fun z => L z i))
    (K : AddSubgroup (Fin b → ZMod Q)) (β : (Fin ℓ → ZMod Q) → Fin b → ZMod Q)
    (Φ : (Fin b → ZMod Q) → (Fin ℓ → ZMod Q) → X) (hΦ : ∀ z, φ z = Φ (P z) (L z))
    (hK : ∀ z, P z - β (L z) ∈ K) (M : ℕ)
    (hM : ∀ z, Fintype.card V ≤ M * #(univ.filter fun z' => L z' = L z)) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ * M * (Fintype.card X : ℝ) ^ (2 ^ (k + 1) + 1) * (Q : ℝ) ^ b < 1)
    (hsmall : ∀ a, (∃ x ∈ K, character a x ≠ 0) →
      ‖gowersNormPow d (fun z => (AddCircle.toCircle (character a (P z)) : ℂ))‖ < τ ^ (2 ^ d))
    (z₁ z₂ : V) (hz : L z₁ = L z₂) : φ z₁ = φ z₂ := by
  classical
  set l := L z₁
  set Ω := univ.filter fun z => L z = l
  obtain ⟨x₀, -, hx₀⟩ := exists_max_image univ (fun x => #(Ω.filter fun z => φ z = x))
    ⟨φ z₁, mem_univ _⟩
  set E := Ω.filter fun z => φ z = x₀
  have hΩ : Fintype.card V ≤ M * Ω.card := hM z₁
  have hΩE : Ω.card ≤ Fintype.card X * E.card := by
    rw [card_eq_sum_card_fiberwise (f := φ) (t := univ) fun z _ => mem_univ _]
    calc ∑ x ∈ univ, #(Ω.filter fun z => φ z = x) ≤ ∑ _x ∈ (univ : Finset X), E.card :=
          sum_le_sum fun x hx => hx₀ x hx
      _ = Fintype.card X * E.card := by rw [sum_const, card_univ, smul_eq_mul]
  have hEpos : 0 < E.card := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos
    by_contra h0
    push Not at h0
    have : E.card = 0 := by omega
    rw [this, mul_zero] at hΩE
    have : Ω.card = 0 := by omega
    rw [this, mul_zero] at hΩ
    omega
  set c : ℤ := (-1) ^ (k + 1)
  have hcbad : ∀ a, (∃ x ∈ K, character a x ≠ 0) → ∃ x ∈ K, character (c • a) x ≠ 0 := by
    rintro a ⟨x, hx, hax⟩
    refine ⟨x, hx, fun h => hax ?_⟩
    rw [character_zsmul] at h
    exact zsmul_neg_one_pow_eq_zero h
  have hcorr : ∀ a, (∃ x ∈ K, character a x ≠ 0) →
      ‖∑ z ∈ E, (AddCircle.toCircle (character a (P z)) : ℂ)‖ ≤
        Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ) := by
    intro a ha
    have hu : ‖gowersNormPow d (fun y => (AddCircle.toCircle (c • character a (P y)) : ℂ))‖ <
        τ ^ (2 ^ d) := by
      have h1 := hsmall (c • a) (hcbad a ha)
      simpa only [character_zsmul] using h1
    have hexp : ∑ z ∈ E, (AddCircle.toCircle (character a (P z)) : ℂ) =
        (Fintype.card (Fin ℓ → ZMod Q) : ℂ)⁻¹ * ∑ a' : Fin ℓ → ZMod Q,
          (AddCircle.toCircle (-character a' l) : ℂ) * ∑ z, (if φ z = x₀ then (1 : ℂ) else 0) *
            AddCircle.toCircle (character a (P z) + character a' (L z)) := by
      have h1 : ∑ z ∈ E, (AddCircle.toCircle (character a (P z)) : ℂ) =
          ∑ z, (if L z = l then (1 : ℂ) else 0) * ((if φ z = x₀ then (1 : ℂ) else 0) *
            AddCircle.toCircle (character a (P z))) := by
        rw [← sum_filter_add_sum_filter_not univ (fun z => L z = l)]
        rw [show (∑ z ∈ univ.filter fun z => ¬ L z = l, (if L z = l then (1 : ℂ) else 0) *
            ((if φ z = x₀ then (1 : ℂ) else 0) * AddCircle.toCircle (character a (P z)))) = 0
          from sum_eq_zero fun z hz => by simp [(mem_filter.1 hz).2]]
        rw [add_zero, ← sum_filter_add_sum_filter_not (univ.filter fun z => L z = l)
          (fun z => φ z = x₀)]
        rw [show (∑ z ∈ (univ.filter fun z => L z = l).filter fun z => ¬ φ z = x₀,
            (if L z = l then (1 : ℂ) else 0) * ((if φ z = x₀ then (1 : ℂ) else 0) *
              AddCircle.toCircle (character a (P z)))) = 0
          from sum_eq_zero fun z hz => by simp [(mem_filter.1 hz).2]]
        rw [add_zero]
        refine sum_congr rfl fun z hz => ?_
        have hz' := mem_filter.1 hz
        simp [(mem_filter.1 hz'.1).2, hz'.2]
      rw [h1]
      simp only [indicator_eq_sum_character, sum_mul, mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun a' _ => ?_
      refine sum_congr rfl fun z _ => ?_
      rw [character_sub, sub_eq_add_neg, coe_toCircle_add, coe_toCircle_add]
      ring
    rw [hexp, norm_mul, norm_inv, Complex.norm_natCast]
    have hC : (0 : ℝ) < Fintype.card (Fin ℓ → ZMod Q) := by exact_mod_cast Fintype.card_pos
    rw [inv_mul_le_iff₀ hC]
    calc ‖∑ a' : Fin ℓ → ZMod Q, (AddCircle.toCircle (-character a' l) : ℂ) *
          ∑ z, (if φ z = x₀ then (1 : ℂ) else 0) *
            AddCircle.toCircle (character a (P z) + character a' (L z))‖ ≤
        ∑ a' : Fin ℓ → ZMod Q, ‖(AddCircle.toCircle (-character a' l) : ℂ) *
          ∑ z, (if φ z = x₀ then (1 : ℂ) else 0) *
            AddCircle.toCircle (character a (P z) + character a' (L z))‖ := norm_sum_le _ _
      _ ≤ ∑ _a' : Fin ℓ → ZMod Q, Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ) :=
          sum_le_sum fun a' _ => by
            rw [norm_mul, norm_toCircle, one_mul]
            exact norm_sum_indicator_mul_le S hk hφ x₀ hd _ _
              (isNonclassicalPoly_character hL a') hτ0 hu
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hhit : ∀ b', b' - β l ∈ K → ∃ z ∈ E, P z = b' := by
    intro b' hb'
    by_contra hno
    push Not at hno
    have hkey : ∑ z ∈ E, (if P z = b' then (1 : ℂ) else 0) = 0 :=
      sum_eq_zero fun z hz => by simp [hno z hz]
    simp only [indicator_eq_sum_character, ← mul_sum] at hkey
    have hB : (Fintype.card (Fin b → ZMod Q) : ℂ)⁻¹ ≠ 0 := by
      exact inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    rw [mul_eq_zero, or_iff_right hB, Finset.sum_comm] at hkey
    rw [← sum_filter_add_sum_filter_not univ (fun a => ∀ x ∈ K, character a x = 0)] at hkey
    have hmemK : ∀ z ∈ E, P z - b' ∈ K := by
      intro z hz
      have hzl : L z = l := (mem_filter.1 (mem_filter.1 hz).1).2
      have h1 := hK z
      rw [hzl] at h1
      have h2 := K.sub_mem h1 hb'
      rwa [sub_sub_sub_cancel_right] at h2
    have hgood : ∀ a ∈ univ.filter (fun a => ∀ x ∈ K, character a x = 0),
        ∑ z ∈ E, (AddCircle.toCircle (character a (P z - b')) : ℂ) = E.card := by
      intro a ha
      have ha' := (mem_filter.1 ha).2
      rw [sum_congr rfl fun z hz => by rw [ha' _ (hmemK z hz), coe_toCircle_zero], sum_const,
        nsmul_eq_mul, mul_one]
    have hbadb : ∀ a ∈ univ.filter (fun a => ¬ ∀ x ∈ K, character a x = 0),
        ‖∑ z ∈ E, (AddCircle.toCircle (character a (P z - b')) : ℂ)‖ ≤
          Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ) := by
      intro a ha
      have ha' := (mem_filter.1 ha).2
      push Not at ha'
      have h1 : ∑ z ∈ E, (AddCircle.toCircle (character a (P z - b')) : ℂ) =
          (∑ z ∈ E, (AddCircle.toCircle (character a (P z)) : ℂ)) *
            conj (AddCircle.toCircle (character a b') : ℂ) := by
        rw [sum_mul]
        refine sum_congr rfl fun z _ => ?_
        rw [character_sub, coe_toCircle_sub]
      rw [h1, norm_mul, Complex.norm_conj, norm_toCircle, mul_one]
      exact hcorr a ha'
    rw [sum_congr rfl hgood, sum_const, nsmul_eq_mul] at hkey
    have h0good : (0 : Fin b → ZMod Q) ∈ univ.filter (fun a => ∀ x ∈ K, character a x = 0) :=
      mem_filter.2 ⟨mem_univ _, fun x _ => by simp [character, map_zero]⟩
    have hgood1 : 1 ≤ (univ.filter (fun a : Fin b → ZMod Q => ∀ x ∈ K, character a x = 0)).card :=
      card_pos.2 ⟨0, h0good⟩
    have hbadcard : (univ.filter (fun a : Fin b → ZMod Q =>
        ¬ ∀ x ∈ K, character a x = 0)).card ≤ Fintype.card (Fin b → ZMod Q) := card_filter_le _ _
    have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hkey)
    rw [norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hnorm
    have hbsum := (norm_sum_le _ _).trans (sum_le_sum hbadb)
    rw [sum_const, nsmul_eq_mul, ← hnorm] at hbsum
    have hcardB : (Fintype.card (Fin b → ZMod Q) : ℝ) = (Q : ℝ) ^ b := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      rfl
    have hgood1' : (1 : ℝ) ≤ (univ.filter (fun a : Fin b → ZMod Q =>
        ∀ x ∈ K, character a x = 0)).card := by exact_mod_cast hgood1
    have hbadcard' : ((univ.filter (fun a : Fin b → ZMod Q =>
        ¬ ∀ x ∈ K, character a x = 0)).card : ℝ) ≤ (Q : ℝ) ^ b := by
      rw [← hcardB]
      exact_mod_cast hbadcard
    have hE : (E.card : ℝ) ≤ (Q : ℝ) ^ b *
        (Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ)) := by
      have hR : 0 ≤ (Fintype.card V : ℝ) * (Fintype.card X ^ (2 ^ (k + 1)) * τ) := by positivity
      nlinarith
    have hV : (Fintype.card V : ℝ) ≤ M * Fintype.card X * E.card := by
      have h1 : (Fintype.card V : ℝ) ≤ M * Ω.card := by exact_mod_cast hΩ
      have h2 : (Ω.card : ℝ) ≤ Fintype.card X * E.card := by exact_mod_cast hΩE
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    have hEpos' : (0 : ℝ) < E.card := by exact_mod_cast hEpos
    have hX0 : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
    have hfinal : (Q : ℝ) ^ b * (Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ)) ≤
        (τ * M * (Fintype.card X : ℝ) ^ (2 ^ (k + 1) + 1) * (Q : ℝ) ^ b) * E.card := by
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) ^ b := by positivity
      have hXp : (0 : ℝ) ≤ (Fintype.card X : ℝ) ^ (2 ^ (k + 1)) := by positivity
      calc (Q : ℝ) ^ b * (Fintype.card V * (Fintype.card X ^ (2 ^ (k + 1)) * τ)) ≤
            (Q : ℝ) ^ b * ((M * Fintype.card X * E.card) * (Fintype.card X ^ (2 ^ (k + 1)) * τ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hV (by positivity)) hQ0
        _ = _ := by ring
    nlinarith
  have hconst : ∀ z, L z = l → φ z = x₀ := by
    intro z hzl
    have h1 := hK z
    rw [hzl] at h1
    obtain ⟨z', hz'E, hz'P⟩ := hhit (P z) h1
    have hz'Ω := mem_filter.1 hz'E
    have hz'l : L z' = l := (mem_filter.1 hz'Ω.1).2
    rw [hΦ z, ← hz'P, hzl, ← hz'l, ← hΦ z']
    exact hz'Ω.2
  rw [hconst z₁ rfl, hconst z₂ hz.symm]

end

end B0075
