module

public import B0154.Info.Basic

@[expose] public section

namespace B0154

open Finset Real Classical

noncomputable section

variable {Ω S T T' : Type} [Fintype Ω] {d : ℕ}

theorem law_eq_sum_ite (μ : Ω → ℝ) (f : Ω → S) (s : S) :
    law μ f s = ∑ ω, μ ω * if f ω = s then 1 else 0 := by
  unfold law
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_filter]

theorem law_const {μ : Ω → ℝ} (hμ : IsLaw μ) (c : S) : law μ (fun _ => c) c = 1 := by
  rw [law_eq_sum_ite]
  simp [hμ.2]

theorem entropy_const {μ : Ω → ℝ} (hμ : IsLaw μ) (c : S) : entropy μ (fun _ => c) = 0 := by
  rw [entropy_eq hμ.1]
  simp [law_const hμ c]

theorem IsUniformIndep.sum_eq {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) {U : Ω → (Fin d → ZMod 2)}
    {W : Ω → T} (h : IsUniformIndep μ U W) (F : (Fin d → ZMod 2) → T → ℝ) :
    ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d) := by
  have h1 := sum_mul_comp hμ (fun ω => (U ω, W ω)) (fun p => F p.1 p.2)
  have h2 := sum_mul_comp hμ W (fun w => (∑ u, F u w) / 2 ^ d)
  simp only at h1 h2
  rw [h1, h2]
  have hs : supportImage μ (fun ω => (U ω, W ω)) = univ ×ˢ supportImage μ W := by
    ext ⟨u, w⟩
    simp only [mem_product, mem_univ, true_and]
    constructor
    · intro hp
      obtain ⟨ω, hω, he⟩ := mem_supportImage.1 hp
      simp only [Prod.mk.injEq] at he
      exact mem_supportImage.2 ⟨ω, hω, he.2⟩
    · intro hw
      by_contra hc
      have h0 := law_eq_zero_of_notMem hμ hc
      rw [h u w] at h0
      have := law_pos_of_mem hμ hw
      have : (0 : ℝ) < law μ W w / 2 ^ d := by positivity
      linarith
  rw [hs, sum_product_right]
  dsimp only
  refine sum_congr rfl fun w _ => ?_
  rw [mul_div_assoc', mul_sum, sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [h u w]
  ring

theorem isUniformIndep_of_sum_eq {μ : Ω → ℝ} {U : Ω → (Fin d → ZMod 2)} {W : Ω → T}
    (h : ∀ F : (Fin d → ZMod 2) → T → ℝ,
      ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d))
    (φ : T → T') : IsUniformIndep μ U (fun ω => φ (W ω)) := by
  intro u t
  rw [law_eq_sum_ite, law_eq_sum_ite]
  have e := h (fun u' w => if (u', φ w) = (u, t) then 1 else 0)
  calc _ = ∑ ω, μ ω * ((∑ u', if (u', φ (W ω)) = (u, t) then (1 : ℝ) else 0) / 2 ^ d) := by
        convert e
    _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun ω _ => ?_
        by_cases hc : φ (W ω) = t <;> simp [hc, div_eq_mul_inv]

theorem sum_eq_of_add {μ : Ω → ℝ} {U : Ω → (Fin d → ZMod 2)} {W : Ω → T}
    (h : ∀ F : (Fin d → ZMod 2) → T → ℝ,
      ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d))
    (e : T → (Fin d → ZMod 2)) (F : (Fin d → ZMod 2) → T → ℝ) :
    ∑ ω, μ ω * F (U ω + e (W ω)) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d) := by
  rw [h (fun u w => F (u + e w) w)]
  refine sum_congr rfl fun ω _ => ?_
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight (e (W ω))) _ _ fun u => rfl

theorem entropy_pair_of_isUniformIndep {μ : Ω → ℝ} (hμ : IsLaw μ) {U : Ω → (Fin d → ZMod 2)}
    {W : Ω → T} (h : IsUniformIndep μ U W) :
    entropy μ (fun ω => (U ω, W ω)) = d * log 2 + entropy μ W := by
  rw [entropy_eq hμ.1, entropy_eq hμ.1]
  have e : ∀ ω, μ ω * -log (law μ (fun ω => (U ω, W ω)) (U ω, W ω)) =
      μ ω * (d * log 2) + μ ω * -log (law μ W (W ω)) := by
    intro ω
    rcases (hμ.1 ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [h (U ω) (W ω), Real.log_div (law_pos hμ.1 W h0).ne' (by positivity), Real.log_pow]
      ring
  simp only [e]
  rw [sum_add_distrib, ← sum_mul, hμ.2, one_mul]

theorem entropy_of_isUniformIndep {μ : Ω → ℝ} (hμ : IsLaw μ) {U : Ω → (Fin d → ZMod 2)}
    {W : Ω → T} (h : ∀ F : (Fin d → ZMod 2) → T → ℝ,
      ∑ ω, μ ω * F (U ω) (W ω) = ∑ ω, μ ω * ((∑ u, F u (W ω)) / 2 ^ d)) :
    entropy μ U = d * log 2 := by
  have h1 := entropy_pair_of_isUniformIndep hμ (isUniformIndep_of_sum_eq h fun _ => ())
  beta_reduce at h1
  rw [entropy_const hμ, add_zero] at h1
  rw [← h1]
  exact entropy_congr hμ.1 fun ω ω' _ _ => by simp

theorem entropy_eq_of_isUniformIndep {μ : Ω → ℝ} (hμ : IsLaw μ) {U : Ω → (Fin d → ZMod 2)}
    {g : Ω → T} (hg : IsUniformIndep μ U g) {f : Ω → S}
    (h : ∀ ω ω', 0 < μ ω → 0 < μ ω' → (f ω = f ω' ↔ U ω = U ω' ∧ g ω = g ω')) :
    entropy μ f = d * log 2 + entropy μ g := by
  rw [← entropy_pair_of_isUniformIndep hμ hg]
  exact entropy_congr hμ.1 fun ω ω' h1 h2 => by rw [h ω ω' h1 h2, Prod.mk.injEq]

end

end B0154
