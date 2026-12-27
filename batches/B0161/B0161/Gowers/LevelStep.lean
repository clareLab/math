module

public import B0161.Gowers.TopDegree
public import B0105.Gowers.Small

@[expose] public section

namespace B0161

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff
open Finset Function
open scoped BigOperators ComplexConjugate

noncomputable section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]

theorem toCircle_eq_sum_lowerDegreeTerm {k : ℕ} {R : V → UnitAddCircle}
    (hR : IsNonclassicalPoly (k + 1) R) (hp : k + 1 < p)
    (h0 : gowersAvg (k + 1) (fun y => (AddCircle.toCircle (R y) : ℂ)) ≠ 0) (x : V) :
    (AddCircle.toCircle (R x) : ℂ) = ∑ q : (Fin k → V) × V,
      (gowersAvg (k + 1) (fun y => (AddCircle.toCircle (R y) : ℂ)) *
        (Fintype.card ((Fin k → V) × V) : ℂ))⁻¹ *
          (AddCircle.toCircle (lowerDegreeTerm p k R q x) : ℂ) := by
  have h := gowersAvg_mul_toCircle_eq_expect hR hp x
  have hN : ((Fintype.card ((Fin k → V) × V) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Finset.expect_eq_sum_div_card, card_univ, eq_div_iff hN] at h
  rw [← Finset.mul_sum, ← h, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero h0 hN)]
  ring

theorem norm_gowersAvg_ge_of_gowersInner {s D : ℕ} (hsD : s ≤ D)
    (F : (Fin (s + 1) → Bool) → V → ℂ) (hF : ∀ ω x, ‖F ω x‖ ≤ 1) (ω : Fin (s + 1) → Bool)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ ‖gowersInner (s + 1) F‖) :
    η ^ 2 ^ (D + 1) ≤ ‖gowersAvg (D + 1) (F ω)‖ := by
  have h1 := norm_gowersInner_pow_le s ω F (fun ω' _ x => hF ω' x)
  have h2 := B0105.norm_gowersAvg_pow_le (s + 1) (D - s) (F ω)
  rw [show s + 1 + (D - s) = D + 1 by omega] at h2
  calc η ^ 2 ^ (D + 1) = (η ^ 2 ^ (s + 1)) ^ 2 ^ (D - s) := by
        rw [← pow_mul, ← pow_add, show s + 1 + (D - s) = D + 1 by omega]
    _ ≤ (‖gowersInner (s + 1) F‖ ^ 2 ^ (s + 1)) ^ 2 ^ (D - s) :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hη0 hη _) _
    _ ≤ ‖gowersAvg (s + 1) (F ω)‖ ^ 2 ^ (D - s) := pow_le_pow_left₀ (by positivity) h1 _
    _ ≤ _ := h2

theorem exists_level_step {s D : ℕ} (P : V → UnitAddCircle)
    (R : (Fin (s + 1) → Bool) → V → UnitAddCircle) (hR0 : R (fun _ => false) = P)
    (hR : ∀ ω, ω ≠ (fun _ => false) → IsNonclassicalPoly (D + 1) (R ω)) (hsD : s ≤ D)
    (hDp : D + 1 < p) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ ‖gowersInner (s + 1) (fun ω y => (AddCircle.toCircle (R ω y) : ℂ))‖) :
    ∃ R' : (Fin (s + 1) → Bool) → V → UnitAddCircle, R' (fun _ => false) = P ∧
      (∀ ω, ω ≠ (fun _ => false) → IsNonclassicalPoly D (R' ω)) ∧
      η * (η ^ 2 ^ (D + 1)) ^ (2 ^ (s + 1) - 1) ≤
        ‖gowersInner (s + 1) (fun ω y => (AddCircle.toCircle (R' ω y) : ℂ))‖ := by
  classical
  set ω0 : Fin (s + 1) → Bool := fun _ => false with hω0
  set F : (Fin (s + 1) → Bool) → V → ℂ := fun ω y => (AddCircle.toCircle (R ω y) : ℂ) with hFdef
  have hF1 : ∀ ω x, ‖F ω x‖ ≤ 1 := fun ω x => by simp [F]
  set a : ℝ := η ^ 2 ^ (D + 1) with ha
  have ha0 : 0 < a := pow_pos hη0 _
  have hga : ∀ ω, a ≤ ‖gowersAvg (D + 1) (F ω)‖ := fun ω =>
    norm_gowersAvg_ge_of_gowersInner hsD F hF1 ω hη0.le hη
  have hg0 : ∀ ω, gowersAvg (D + 1) (F ω) ≠ 0 := fun ω h => by
    have := hga ω
    rw [h, norm_zero] at this
    linarith
  let J := (Fin D → V) × V
  let c : (Fin (s + 1) → Bool) → J → ℂ := fun ω _ =>
    if ω = ω0 then 0 else (gowersAvg (D + 1) (F ω) * (Fintype.card J : ℂ))⁻¹
  let φ : (Fin (s + 1) → Bool) → J → V → ℂ := fun ω q x =>
    (AddCircle.toCircle (lowerDegreeTerm p D (R ω) q x) : ℂ)
  have hW : ∀ ω, ∑ q, ‖c ω q‖ ≤ a⁻¹ := by
    intro ω
    by_cases hω : ω = ω0
    · simp only [c, ite_eq_left hω, norm_zero, sum_const_zero]
      exact (inv_pos.2 ha0).le
    · simp only [c, ite_eq_right hω]
      rw [sum_const, card_univ, nsmul_eq_mul, norm_inv, norm_mul, Complex.norm_natCast]
      have hN : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hgn : ‖gowersAvg (D + 1) (F ω)‖ ≠ 0 := norm_ne_zero_iff.2 (hg0 ω)
      calc _ = ‖gowersAvg (D + 1) (F ω)‖⁻¹ := by field_simp
        _ ≤ a⁻¹ := inv_anti₀ ha0 (hga ω)
  have hFexp : ∀ ω ∈ univ.erase ω0, ∀ x, F ω x = ∑ q, c ω q * φ ω q x := by
    intro ω hω x
    have hω' : ω ≠ ω0 := (mem_erase.1 hω).1
    simp only [c, φ, ite_eq_right hω']
    exact toCircle_eq_sum_lowerDegreeTerm (hR ω hω') hDp (hg0 ω) x
  obtain ⟨Φ, hΦS, hΦF, hΦ⟩ := B0105.exists_le_norm_gowersInner_choice c φ (fun _ => a⁻¹) hW
    (fun _ => inv_pos.2 ha0) (univ.erase ω0) F hFexp η hη0 hη
  have hR' : ∀ ω, ∃ R'' : V → UnitAddCircle, (ω ≠ ω0 → IsNonclassicalPoly D R'') ∧
      (ω = ω0 → R'' = P) ∧ ∀ x, Φ ω x = (AddCircle.toCircle (R'' x) : ℂ) := by
    intro ω
    by_cases h : ω = ω0
    · refine ⟨P, fun h' => absurd h h', fun _ => rfl, fun x => ?_⟩
      rw [h, hΦF _ (notMem_erase _ _), ← hR0]
    · obtain ⟨j, hj⟩ := hΦS ω (mem_erase.2 ⟨h, mem_univ _⟩)
      exact ⟨lowerDegreeTerm p D (R ω) j,
        fun _ => isNonclassicalPoly_lowerDegreeTerm (hR ω h) hDp j, fun h' => absurd h' h,
        fun x => congrFun hj x⟩
  choose Rv hRvdeg hRv0 hRvΦ using hR'
  have hΦR : Φ = fun ω x => (AddCircle.toCircle (Rv ω x) : ℂ) :=
    funext fun ω => funext fun x => hRvΦ ω x
  refine ⟨Rv, hRv0 ω0 rfl, hRvdeg, ?_⟩
  rw [← hΦR]
  have hcard : #(univ.erase ω0) = 2 ^ (s + 1) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  simp only [prod_const, hcard, inv_pow] at hΦ
  have hA : 0 < a ^ (2 ^ (s + 1) - 1) := pow_pos ha0 _
  calc η * a ^ (2 ^ (s + 1) - 1) = a ^ (2 ^ (s + 1) - 1) * η := mul_comm _ _
    _ ≤ a ^ (2 ^ (s + 1) - 1) * ((a ^ (2 ^ (s + 1) - 1))⁻¹ * ‖gowersInner (s + 1) Φ‖) :=
        mul_le_mul_of_nonneg_left hΦ hA.le
    _ = _ := mul_inv_cancel_left₀ hA.ne' _

end

end B0161
