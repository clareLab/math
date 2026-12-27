module

public import B0105.Gowers.Small
public import B0105.Gowers.Fourier
public import B0105.Statements.Main
public import B0055.Bounds

@[expose] public section

namespace B0105

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add
  mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff

open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

def PhaseApproximation (s D C : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
    IsNonclassicalPoly D P →
    ∃ (J : Type) (_ : Fintype J) (a : J → ℂ) (Q : J → (Fin n → ZMod p) → UnitAddCircle),
      (∀ j, IsNonclassicalPoly s (Q j)) ∧ ∑ j, ‖a j‖ ≤ (p : ℝ) ^ polyBound C r ∧
      IsGowersSmall (s + 1) ((p : ℝ) ^ r)⁻¹
        (fun x => (AddCircle.toCircle (P x) : ℂ) - ∑ j, a j * AddCircle.toCircle (Q j x))

theorem phaseApproximation_of_le {s D : ℕ} (h : D ≤ s) : PhaseApproximation s D 0 := by
  intro p _ n r P hP
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => P, fun _ => hP.mono h, ?_, ?_⟩
  · simp [polyBound]
  · exact (isGowersSmall_zero (s + 1) fun x => by simp).mono (by positivity)

theorem isGowersSmall_of_norm_gowersAvg_lt {G : Type*} [AddCommGroup G] [Fintype G]
    {s D : ℕ} (hsD : s ≤ D) (p r : ℕ) (f : G → ℂ)
    (h : ‖gowersAvg (D + 1) f‖ < ((p : ℝ) ^ (2 ^ (D + 1) * r))⁻¹) :
    IsGowersSmall (s + 1) ((p : ℝ) ^ r)⁻¹ f := by
  refine isGowersSmall_of_norm_gowersAvg_le (by positivity) ?_
  have h1 : ‖gowersAvg (s + 1) f‖ ^ 2 ^ (D - s) ≤ ‖gowersAvg (D + 1) f‖ := by
    have := norm_gowersAvg_pow_le (s + 1) (D - s) f
    rwa [show s + 1 + (D - s) = D + 1 by omega] at this
  have h2 : ((((p : ℝ) ^ r)⁻¹) ^ 2 ^ (s + 1)) ^ 2 ^ (D - s) =
      ((p : ℝ) ^ (2 ^ (D + 1) * r))⁻¹ := by
    rw [← pow_mul, ← pow_add, show s + 1 + (D - s) = D + 1 by omega, inv_pow, ← pow_mul,
      mul_comm]
  have h3 : ‖gowersAvg (s + 1) f‖ ^ 2 ^ (D - s) <
      ((((p : ℝ) ^ r)⁻¹) ^ 2 ^ (s + 1)) ^ 2 ^ (D - s) := by
    rw [h2]
    exact h1.trans_lt h
  exact ((pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity)
    (pow_ne_zero _ two_ne_zero)).1 h3).le

theorem eq_sum_fourier {N m : ℕ} [NeZero N] (g : (Fin m → ZMod N) → ℂ) (y : Fin m → ZMod N) :
    g y = ∑ a, ((Fintype.card (Fin m → ZMod N) : ℂ)⁻¹ *
      ∑ y', g y' * conj (AddCircle.toCircle (character a y') : ℂ)) *
        AddCircle.toCircle (character a y) := by
  have h1 : g y = ∑ y', g y' * (if y = y' then (1 : ℂ) else 0) := by
    simp [mul_ite]
  rw [h1]
  simp only [indicator_eq_sum_character, character_sub, coe_toCircle_sub, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun y' _ => by ring

theorem norm_fourierCoeff_le {N m : ℕ} [NeZero N] (g : (Fin m → ZMod N) → ℂ)
    (hg : ∀ y, ‖g y‖ ≤ 1) (a : Fin m → ZMod N) :
    ‖(Fintype.card (Fin m → ZMod N) : ℂ)⁻¹ *
      ∑ y', g y' * conj (AddCircle.toCircle (character a y') : ℂ)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hc : (0 : ℝ) < Fintype.card (Fin m → ZMod N) := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hc, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y', ‖g y' * conj (AddCircle.toCircle (character a y') : ℂ)‖ ≤
        ∑ _y' : Fin m → ZMod N, (1 : ℝ) := sum_le_sum fun y' _ => by
          rw [norm_mul, Complex.norm_conj, norm_toCircle, mul_one]
          exact hg y'
    _ = Fintype.card (Fin m → ZMod N) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem exponent_bound (D CG C' : ℕ) : ∃ C, ∀ r m : ℕ,
    m ≤ polyBound CG (2 ^ (D + 1) * r) → D * m + polyBound C' (r + D * m) ≤ polyBound C r := by
  let C₁ := 2 ^ (D + 1)
  let C₃ := CG * (1 + C₁) ^ CG + C₁ * CG
  let C₄ := D * C₃ + D + C₃
  let C₆ := C' * (1 + (1 + C₄)) ^ C' + (1 + C₄) * C'
  refine ⟨C₄ + C₆, fun r m hm => ?_⟩
  have h1 : 2 ^ (D + 1) * r ≤ polyBound C₁ r :=
    Nat.mul_le_mul_left _ (le_trans (Nat.le_add_left r 1)
      (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) (1 + r)))
  have hm3 : m ≤ polyBound C₃ r :=
    hm.trans ((polyBound_mono le_rfl h1).trans (polyBound_comp (C₂ := CG) le_rfl))
  have h4 : D * m ≤ polyBound C₄ r := polyBound_mul (le_polyBound_const D r) hm3
  have hr : r ≤ polyBound 1 r := by
    unfold polyBound
    rw [pow_one, one_mul]
    omega
  have h5 : r + D * m ≤ polyBound (1 + C₄) r := polyBound_add hr h4
  have h6 : polyBound C' (r + D * m) ≤ polyBound C₆ r := polyBound_comp (C₂ := C') h5
  exact polyBound_add h4 h6

theorem phaseApproximation_succ {s D C' CG : ℕ} (hsD : s ≤ D)
    (hC' : PhaseApproximation s D C')
    (hG : ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (P : (Fin n → ZMod p) → UnitAddCircle),
      IsNonclassicalPoly (D + 1) P →
      ((p : ℝ) ^ r)⁻¹ ≤ ‖gowersAvg (D + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖ →
      ∃ (m : ℕ) (Q : Fin m → (Fin n → ZMod p) → UnitAddCircle)
        (F : (Fin m → UnitAddCircle) → UnitAddCircle),
        m ≤ CG * (1 + r) ^ CG ∧ (∀ i, IsNonclassicalPoly D (Q i)) ∧
          ∀ x, P x = F fun i => Q i x) :
    ∃ C, PhaseApproximation s (D + 1) C := by
  obtain ⟨C, hC⟩ := exponent_bound D CG C'
  refine ⟨C, fun p hp n r P hP => ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  rcases lt_or_ge ‖gowersAvg (D + 1) (fun x => (AddCircle.toCircle (P x) : ℂ))‖
      ((p : ℝ) ^ (2 ^ (D + 1) * r))⁻¹ with hA | hB
  · refine ⟨Empty, inferInstance, fun _ => 0, fun j => j.elim, fun j => j.elim, ?_, ?_⟩
    · rw [univ_eq_empty, sum_empty]
      positivity
    · convert isGowersSmall_of_norm_gowersAvg_lt hsD p r _ hA using 1
      funext x
      simp
  obtain ⟨m, Q, F, hm, hQ, hPQ⟩ := hG p n (2 ^ (D + 1) * r) P hP hB
  have : NeZero (p ^ D) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hQ0 : ∀ i, ∃ Q' : (Fin n → ZMod p) → ZMod (p ^ D), IsNonclassicalPoly D Q' ∧
      ∀ x, Q i x = Q i 0 + toCircle (p ^ D) (Q' x) := by
    intro i
    have hd : IsNonclassicalPoly D (fun x => Q i x - Q i 0) :=
      (hQ i).sub (isNonclassicalPoly_const D (Q i 0))
    obtain ⟨Q', hQ', hQx⟩ := exists_zmod_of_isNonclassicalPoly hd (sub_self _) le_rfl
    exact ⟨Q', hQ', fun x => eq_add_of_sub_eq' (hQx x)⟩
  choose Q' hQ'D hQ'x using hQ0
  let g : (Fin m → ZMod (p ^ D)) → ℂ := fun y =>
    (AddCircle.toCircle (F fun i => Q i 0 + toCircle (p ^ D) (y i)) : ℂ)
  let c : (Fin m → ZMod (p ^ D)) → ℂ := fun a =>
    (Fintype.card (Fin m → ZMod (p ^ D)) : ℂ)⁻¹ *
      ∑ y', g y' * conj (AddCircle.toCircle (character a y') : ℂ)
  let R : (Fin m → ZMod (p ^ D)) → (Fin n → ZMod p) → UnitAddCircle := fun a x =>
    character a fun i => Q' i x
  have hR : ∀ a, IsNonclassicalPoly D (R a) := fun a =>
    isNonclassicalPoly_character (fun i => hQ'D i) a
  have hc : ∀ a, ‖c a‖ ≤ 1 := norm_fourierCoeff_le g (fun y => by simp [g])
  have hPR : ∀ x, (AddCircle.toCircle (P x) : ℂ) = ∑ a, c a * AddCircle.toCircle (R a x) := by
    intro x
    have h1 : (fun i => Q i 0 + toCircle (p ^ D) (Q' i x)) = fun i => Q i x :=
      funext fun i => (hQ'x i x).symm
    have h2 : (AddCircle.toCircle (P x) : ℂ) = g fun i => Q' i x := by
      show _ = (AddCircle.toCircle (F fun i => Q i 0 + toCircle (p ^ D) (Q' i x)) : ℂ)
      rw [h1, ← hPQ x]
    exact h2.trans (eq_sum_fourier g _)
  have hcard : (Fintype.card (Fin m → ZMod (p ^ D)) : ℝ) = (p : ℝ) ^ (D * m) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, Nat.cast_pow]
  choose J hJ b Qa hQa hb hsmall using fun a => hC' p n (r + D * m) (R a) (hR a)
  let _ : ∀ a, Fintype (J a) := hJ
  have hexp := hC r m hm
  refine ⟨Σ a, J a, inferInstance, fun t => c t.1 * b t.1 t.2, fun t => Qa t.1 t.2,
    fun t => hQa t.1 t.2, ?_, ?_⟩
  · calc ∑ t : Σ a, J a, ‖c t.1 * b t.1 t.2‖ = ∑ a, ∑ j, ‖c a‖ * ‖b a j‖ := by
          rw [Fintype.sum_sigma]
          simp only [norm_mul]
      _ ≤ ∑ a : Fin m → ZMod (p ^ D), (p : ℝ) ^ polyBound C' (r + D * m) := by
          refine sum_le_sum fun a _ => ?_
          rw [← mul_sum]
          calc ‖c a‖ * ∑ j, ‖b a j‖ ≤ 1 * ∑ j, ‖b a j‖ :=
                mul_le_mul_of_nonneg_right (hc a) (sum_nonneg fun j _ => norm_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hb a
      _ = (p : ℝ) ^ (D * m + polyBound C' (r + D * m)) := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard, pow_add]
      _ ≤ (p : ℝ) ^ polyBound C r := pow_le_pow_right₀ hp1 hexp
  · have hfun : ∀ x, (AddCircle.toCircle (P x) : ℂ) -
        ∑ t : Σ a, J a, c t.1 * b t.1 t.2 * AddCircle.toCircle (Qa t.1 t.2 x) =
        ∑ a, c a * ((AddCircle.toCircle (R a x) : ℂ) -
          ∑ j, b a j * AddCircle.toCircle (Qa a j x)) := by
      intro x
      rw [hPR x, Fintype.sum_sigma, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sub, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      ring
    have hsum := IsGowersSmall.sum (s := s + 1) univ c
      (fun a x => (AddCircle.toCircle (R a x) : ℂ) -
        ∑ j, b a j * AddCircle.toCircle (Qa a j x))
      (fun _ => ((p : ℝ) ^ (r + D * m))⁻¹) (fun a _ => hsmall a) hfun
    refine hsum.mono ?_
    calc ∑ a, ‖c a‖ * ((p : ℝ) ^ (r + D * m))⁻¹ ≤
          ∑ _a : Fin m → ZMod (p ^ D), 1 * ((p : ℝ) ^ (r + D * m))⁻¹ :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc a) (by positivity)
      _ = ((p : ℝ) ^ r)⁻¹ := by
          rw [sum_const, card_univ, nsmul_eq_mul, hcard, one_mul, pow_add, mul_inv,
            ← mul_assoc, mul_comm ((p : ℝ) ^ (D * m)), mul_assoc,
            mul_inv_cancel₀ (pow_pos hp0 _).ne', mul_one]

theorem exists_phaseApproximation (hG : Statements.GowersNormRankBound) (s : ℕ) :
    ∀ D, ∃ C, PhaseApproximation s D C
  | 0 => ⟨0, phaseApproximation_of_le (Nat.zero_le s)⟩
  | D + 1 => by
    rcases le_or_gt (D + 1) s with h | h
    · exact ⟨0, phaseApproximation_of_le h⟩
    · obtain ⟨C', hC'⟩ := exists_phaseApproximation hG s D
      obtain ⟨CG, hCG⟩ := hG D
      exact phaseApproximation_succ (by omega) hC' hCG

end

end B0105
