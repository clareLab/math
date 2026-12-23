module

public import B0075.Gowers.Cube

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem norm_gowersInner_sq_le (t : ℕ) (F : (Fin (t + 1) → Fin 2) → G → ℂ) (e : Fin 2)
    (hF : ∀ e', e' ≠ e → ∀ ω x, ‖F (Fin.cons e' ω) x‖ ≤ 1) :
    ‖gowersInner (t + 1) F‖ ^ 2 ≤
      𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons e ω)) x h‖ ^ 2 := by
  rw [gowersInner_succ_eq_expect]
  set a : Fin 2 → (Fin t → G) → ℂ := fun j h => 𝔼 x, cubeProduct (fun ω => F (Fin.cons j ω)) x h
  have ha : ∀ e', e' ≠ e → ∀ h, ‖a e' h‖ ≤ 1 := fun e' he h =>
    norm_expect_le_one _ fun x => norm_cubeProduct_le_one _ (fun ω y => hF e' he ω y) x h
  have key : ‖𝔼 h, a 0 h * conj (a 1 h)‖ ≤ 𝔼 h, ‖a e h‖ := by
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun h _ => ?_)
    rw [norm_mul, Complex.norm_conj]
    rcases fin_two_cases e with rfl | rfl
    · exact mul_le_of_le_one_right (norm_nonneg _) (ha 1 (by decide) h)
    · exact mul_le_of_le_one_left (norm_nonneg _) (ha 0 (by decide) h)
  calc ‖𝔼 h, a 0 h * conj (a 1 h)‖ ^ 2 ≤ (𝔼 h, ‖a e h‖) ^ 2 := by
        gcongr
    _ ≤ 𝔼 h, ‖a e h‖ ^ 2 := sq_expect_le_expect_sq _

theorem expect_norm_sq_eq_expect_gowersInner (t : ℕ) (F : (Fin (t + 1) → Fin 2) → G → ℂ)
    (e : Fin 2) :
    ((𝔼 h : Fin t → G, ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons e ω)) x h‖ ^ 2 : ℝ) : ℂ) =
      𝔼 a, gowersInner t
        (fun ω y => F (Fin.cons e ω) y * conj (F (Fin.cons e ω) (y + a))) := by
  have h := gowersInner_succ (G := G) t (fun ω => F (Fin.cons e (Fin.tail ω)))
  rw [gowersInner_succ_eq_expect] at h
  simp only [Fin.tail_cons] at h
  rw [← h, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun h _ => ?_
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem norm_gowersInner_pow_le (t : ℕ) (ω₀ : Fin (t + 1) → Fin 2)
    (F : (Fin (t + 1) → Fin 2) → G → ℂ) (hF : ∀ ω, ω ≠ ω₀ → ∀ x, ‖F ω x‖ ≤ 1) :
    ‖gowersInner (t + 1) F‖ ^ 2 ^ (t + 1) ≤ ‖gowersNormPow (t + 1) (F ω₀)‖ := by
  induction t with
  | zero =>
    obtain ⟨e, ω', rfl⟩ : ∃ e ω', ω₀ = Fin.cons e ω' :=
      ⟨ω₀ 0, Fin.tail ω₀, (Fin.cons_self_tail ω₀).symm⟩
    have hb : ∀ e', e' ≠ e → ∀ ω x, ‖F (Fin.cons e' ω) x‖ ≤ 1 := fun e' he ω x =>
      hF _ (fun h => he (by simpa using congrFun h 0)) x
    have h1 := norm_gowersInner_sq_le 0 F e hb
    rw [norm_gowersNormPow le_rfl, gowersNormPow_succ_eq, Complex.ofReal_re]
    simp only [zero_add, pow_one]
    refine h1.trans (le_of_eq ?_)
    refine Finset.expect_congr rfl fun h _ => ?_
    congr 3
    funext x
    rw [cubeProduct_fin_zero _ ω', cubeProduct_fin_zero _ ω']
  | succ t ih =>
    obtain ⟨e, ω', rfl⟩ : ∃ e ω', ω₀ = Fin.cons e ω' :=
      ⟨ω₀ 0, Fin.tail ω₀, (Fin.cons_self_tail ω₀).symm⟩
    have hb : ∀ e', e' ≠ e → ∀ ω x, ‖F (Fin.cons e' ω) x‖ ≤ 1 := fun e' he ω x =>
      hF _ (fun h => he (by simpa using congrFun h 0)) x
    set X : ℝ := 𝔼 h : Fin (t + 1) → G,
      ‖𝔼 x, cubeProduct (fun ω => F (Fin.cons e ω)) x h‖ ^ 2 with hX
    have h1 : ‖gowersInner (t + 1 + 1) F‖ ^ 2 ≤ X := norm_gowersInner_sq_le (t + 1) F e hb
    set Y : G → ℂ := fun a => gowersInner (t + 1)
      (fun ω y => F (Fin.cons e ω) y * conj (F (Fin.cons e ω) (y + a))) with hY
    have h2 : X ≤ 𝔼 a, ‖Y a‖ := by
      have hX0 : 0 ≤ X := Finset.expect_nonneg fun _ _ => sq_nonneg _
      have h := expect_norm_sq_eq_expect_gowersInner (t + 1) F e
      calc X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
        _ = ‖𝔼 a, Y a‖ := by rw [hX, h]
        _ ≤ 𝔼 a, ‖Y a‖ := RCLike.norm_expect_le (K := ℝ)
    have h3 : ∀ a, ‖Y a‖ ^ 2 ^ (t + 1) ≤
        (gowersNormPow (t + 1) (mulDeriv a (F (Fin.cons e ω')))).re := by
      intro a
      rw [← norm_gowersNormPow (Nat.le_add_left 1 t)]
      refine ih ω' _ (fun ω hω y => ?_)
      have hne : (Fin.cons e ω : Fin (t + 1 + 1) → Fin 2) ≠ Fin.cons e ω' := fun h => by
        have h' := congrArg Fin.tail h
        simp only [Fin.tail_cons] at h'
        exact hω h'
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF _ hne y)).trans (hF _ hne _)
    calc ‖gowersInner (t + 1 + 1) F‖ ^ 2 ^ (t + 1 + 1)
        = (‖gowersInner (t + 1 + 1) F‖ ^ 2) ^ 2 ^ (t + 1) := by
          rw [← pow_mul, ← pow_succ']
      _ ≤ X ^ 2 ^ (t + 1) := by gcongr
      _ ≤ (𝔼 a, ‖Y a‖) ^ 2 ^ (t + 1) := by gcongr
      _ ≤ 𝔼 a, ‖Y a‖ ^ 2 ^ (t + 1) :=
          pow_expect_le_expect_pow _ (fun _ => norm_nonneg _) _
      _ ≤ 𝔼 a, (gowersNormPow (t + 1) (mulDeriv a (F (Fin.cons e ω')))).re :=
          Finset.expect_le_expect fun a _ => h3 a
      _ = ‖gowersNormPow (t + 1 + 1) (F (Fin.cons e ω'))‖ := by
          rw [norm_gowersNormPow (Nat.le_add_left 1 _), gowersNormPow_succ, Complex.re_expect]

end

end B0075
