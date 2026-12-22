module

public import B0039.Comparison.Realization

@[expose] public section

namespace B0039

noncomputable section

section Variance

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

theorem incrEnergy_nonneg {X : Type*} [PseudoMetricSpace X] {p : (Fin m → LampVal k) → ℝ}
    (hp : ∀ z, 0 ≤ p z) (f : (Fin m → LampVal k) → X) : 0 ≤ incrEnergy p f := by
  have hQ := nQ_pos m k
  exact Finset.sum_nonneg fun s _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun z _ => mul_nonneg (hp z) (sq_nonneg _))

theorem lampVar_nonneg {X : Type*} [PseudoMetricSpace X] (f : (Fin m → LampVal k) → X) :
    0 ≤ lampVar f := by
  have hQ := nQ_pos m k
  exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ =>
    mul_nonneg (by positivity) (sq_nonneg _)

theorem lampVar_le_incrEnergy {π : Ω → ℝ} (hπ : IsLaw π) {P D : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hD : IsStoch D) (hPπ : IsStat π P) (hDπ : IsStat π D)
    (hsym : ∀ x y, π x * D x y = π y * D y x) {β : ℝ} (hβ1 : 1 ≤ β)
    (hcomp : ∀ (X : HadamardSpace) (f : Ω → X), kEnergy π D f ≤ β * kEnergy π P f)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (κ : (Fin r → Ω) → LampVal k) (G : Finset (Fin r → Ω))
    (hG : ∀ u ∈ G, ∀ z : LampVal k, 1 / qq k ≤
      4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0))
    (hGm : 1 / 2 ≤ ∑ u ∈ G, resLaw π u) (X : HadamardSpace) (f : (Fin m → LampVal k) → X) :
    lampVar f ≤
      5952 * incrEnergy (incr (cesaro (lampKernel P κ) (2 * ⌈(m : ℝ) * r * β⌉₊)) π) f := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmr : (0 : ℝ) < m * r * β := by
    have h1 : (0 : ℝ) < m * r := by nlinarith
    nlinarith
  have hs₀ : 1 ≤ ⌈(m : ℝ) * r * β⌉₊ := Nat.ceil_pos.2 hmr
  have : Nonempty X := ⟨f 0⟩
  have hsm := smoothing_pair (isStoch_lampKernel hP (by omega) hm κ) (π := lNu π)
    (fun p => div_nonneg (resLaw_nonneg hπ.1 _) (nQ_pos m k).le)
    (isStat_lampKernel hπ.2 hPπ (by omega) hm κ) hs₀ (D := resampleCoupling π G)
    (resampleCoupling_nonneg hπ.1 G)
    (resampleCoupling_margL π G) (resampleCoupling_margR π G) (β := 60 * m * r * β) (by positivity)
    (fun y => energy_resampleCoupling_le hπ hP hD hDπ hsym hβ1 hcomp hr hm κ G hG X y)
    (fun p => f p.2)
  rw [kEnergy_transInv (transInv_cesaro (transInv_lampKernel P κ) _) π f,
    energy_resampleCoupling_const] at hsm
  have hceil := Nat.le_ceil ((m : ℝ) * r * β)
  have hratio : 60 * (m : ℝ) * r * β / (2 * (⌈(m : ℝ) * r * β⌉₊ : ℝ)) ≤ 30 := by
    have hpos : (0 : ℝ) < 2 * (⌈(m : ℝ) * r * β⌉₊ : ℝ) := by
      have : (1 : ℝ) ≤ (⌈(m : ℝ) * r * β⌉₊ : ℝ) := by exact_mod_cast hs₀
      linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have hVar0 := lampVar_nonneg f
  have hIncr0 : 0 ≤ incrEnergy (incr (cesaro (lampKernel P κ) (2 * ⌈(m : ℝ) * r * β⌉₊)) π) f :=
    incrEnergy_nonneg (isLaw_incr (isStoch_cesaro (isStoch_lampKernel hP (by omega) hm κ)
      (t := 2 * ⌈(m : ℝ) * r * β⌉₊) (by omega)) hπ).1 f
  have h1 := mul_le_mul_of_nonneg_right hGm hVar0
  have h2 : 96 * (1 + 60 * (m : ℝ) * r * β / (2 * (⌈(m : ℝ) * r * β⌉₊ : ℝ))) *
      incrEnergy (incr (cesaro (lampKernel P κ) (2 * ⌈(m : ℝ) * r * β⌉₊)) π) f ≤
      96 * 31 * incrEnergy (incr (cesaro (lampKernel P κ) (2 * ⌈(m : ℝ) * r * β⌉₊)) π) f := by
    refine mul_le_mul_of_nonneg_right ?_ hIncr0
    linarith
  linarith

end Variance

end

end B0039
