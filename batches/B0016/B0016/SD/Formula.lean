module

public import B0016.Defs.Formula
public import B0016.SD.PolarSize

@[expose] public section

namespace B0016

open B0016.Statements

noncomputable def tvS (A : Approximator) (σ : Word) (P : Sampler × Sampler) : ℝ :=
  tv A (fixS σ P.1) (fixS σ P.2)

theorem tvS_nonneg (A : Approximator) (σ : Word) (P : Sampler × Sampler) : 0 ≤ tvS A σ P :=
  tv_nonneg A _ _

theorem tvS_le_one (A : Approximator) (σ : Word) {k : ℕ} {P : Sampler × Sampler}
    (hP : Regular k P) : tvS A σ P ≤ 1 := by
  unfold tvS
  rw [tv_eq_tvd A (fixS σ P.1) (fixS σ P.2) P.1.out.length rfl hP.2.2.2.2.symm]
  exact tvd_le_one (isDistr_distrOf A _ _ rfl) (isDistr_distrOf A _ _ hP.2.2.2.2.symm)

theorem Fml.sd_lit_true (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (i : ℕ) : (Fml.lit i true).sd k T L = T (L i) := rfl

theorem Fml.sd_lit_false (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (i : ℕ) : (Fml.lit i false).sd k T L = T (swapS (L i)) := rfl

theorem Fml.sd_or (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (a b : Fml) :
    (Fml.or a b).sd k T L = orS k (a.sd k T L) (b.sd k T L) := rfl

theorem Fml.sd_and (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (a b : Fml) :
    (Fml.and a b).sd k T L = andS k (a.sd k T L) (b.sd k T L) := rfl

theorem regular_fml_sd (k : ℕ) (T : Sampler × Sampler → Sampler × Sampler)
    (L : ℕ → Sampler × Sampler) (f : Fml)
    (hreg : ∀ i ∈ f.leaves, Regular k (T (L i)) ∧ Regular k (T (swapS (L i)))) :
    Regular k (f.sd k T L) := by
  induction f with
  | lit i b =>
    have h := hreg i (by simp [Fml.leaves])
    cases b
    · exact h.2
    · exact h.1
  | or a b iha ihb =>
    rw [Fml.sd_or]
    exact regular_orS (iha fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (ihb fun i hi => hreg i (by simp [Fml.leaves, hi]))
  | and a b iha ihb =>
    rw [Fml.sd_and]
    exact regular_andS (iha fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (ihb fun i hi => hreg i (by simp [Fml.leaves, hi]))

theorem fml_sd (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (T : Sampler × Sampler → Sampler × Sampler) (L : ℕ → Sampler × Sampler) (ε : ℝ)
    (hε : 0 ≤ ε) (v : ℕ → Bool) (f : Fml)
    (hreg : ∀ i ∈ f.leaves, Regular k (T (L i)) ∧ Regular k (T (swapS (L i))))
    (hgap : ∀ i ∈ f.leaves,
      (v i = true → 1 - ε ≤ tvS A σ (T (L i)) ∧ tvS A σ (T (swapS (L i))) ≤ ε) ∧
        (v i = false → tvS A σ (T (L i)) ≤ ε ∧ 1 - ε ≤ tvS A σ (T (swapS (L i))))) :
    (f.eval v = true → 1 - f.leaves.length * ε ≤ tvS A σ (f.sd k T L)) ∧
      (f.eval v = false → tvS A σ (f.sd k T L) ≤ f.leaves.length * ε) := by
  induction f with
  | lit i b =>
    have h := hgap i (by simp [Fml.leaves])
    have e : ((Fml.lit i b).leaves.length : ℝ) = 1 := by simp [Fml.leaves]
    rw [e, one_mul]
    cases b <;> cases hv : v i
    · simp only [Fml.eval, hv, Fml.sd_lit_false]
      exact ⟨fun _ => (h.2 hv).2, fun h' => absurd h' (by decide)⟩
    · simp only [Fml.eval, hv, Fml.sd_lit_false]
      exact ⟨fun h' => absurd h' (by decide), fun _ => (h.1 hv).2⟩
    · simp only [Fml.eval, hv, Fml.sd_lit_true]
      exact ⟨fun h' => absurd h' (by decide), fun _ => (h.2 hv).1⟩
    · simp only [Fml.eval, hv, Fml.sd_lit_true]
      exact ⟨fun _ => (h.1 hv).1, fun h' => absurd h' (by decide)⟩
  | or a b iha ihb =>
    have ra := regular_fml_sd k T L a fun i hi => hreg i (by simp [Fml.leaves, hi])
    have rb := regular_fml_sd k T L b fun i hi => hreg i (by simp [Fml.leaves, hi])
    obtain ⟨a₁, a₂⟩ := iha (fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (fun i hi => hgap i (by simp [Fml.leaves, hi]))
    obtain ⟨b₁, b₂⟩ := ihb (fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (fun i hi => hgap i (by simp [Fml.leaves, hi]))
    have hle := tv_orS_le A k σ hσ _ _ ra rb
    have hge := tv_orS_ge A k σ hσ _ _ ra rb
    rw [Fml.sd_or]
    simp only [tvS] at a₁ a₂ b₁ b₂ ⊢
    have e : ((Fml.or a b).leaves.length : ℝ) = a.leaves.length + b.leaves.length := by
      simp [Fml.leaves]
    rw [e]
    have na : 0 ≤ (a.leaves.length : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    have nb : 0 ≤ (b.leaves.length : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Fml.eval, Bool.or_eq_true] at h
      rcases h with h | h
      · have := a₁ h
        have := le_max_left (tv A (fixS σ (a.sd k T L).1) (fixS σ (a.sd k T L).2))
          (tv A (fixS σ (b.sd k T L).1) (fixS σ (b.sd k T L).2))
        nlinarith
      · have := b₁ h
        have := le_max_right (tv A (fixS σ (a.sd k T L).1) (fixS σ (a.sd k T L).2))
          (tv A (fixS σ (b.sd k T L).1) (fixS σ (b.sd k T L).2))
        nlinarith
    · simp only [Fml.eval, Bool.or_eq_false_iff] at h
      have := a₂ h.1
      have := b₂ h.2
      nlinarith
  | and a b iha ihb =>
    have ra := regular_fml_sd k T L a fun i hi => hreg i (by simp [Fml.leaves, hi])
    have rb := regular_fml_sd k T L b fun i hi => hreg i (by simp [Fml.leaves, hi])
    obtain ⟨a₁, a₂⟩ := iha (fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (fun i hi => hgap i (by simp [Fml.leaves, hi]))
    obtain ⟨b₁, b₂⟩ := ihb (fun i hi => hreg i (by simp [Fml.leaves, hi]))
      (fun i hi => hgap i (by simp [Fml.leaves, hi]))
    have hx₀ := tvS_nonneg A σ (a.sd k T L)
    have hy₀ := tvS_nonneg A σ (b.sd k T L)
    have hx₁ := tvS_le_one A σ ra
    have hy₁ := tvS_le_one A σ rb
    have heq : tvS A σ ((Fml.and a b).sd k T L) =
        tvS A σ (a.sd k T L) * tvS A σ (b.sd k T L) :=
      tv_andS A k σ hσ _ _ ra rb
    rw [heq]
    have e : ((Fml.and a b).leaves.length : ℝ) = a.leaves.length + b.leaves.length := by
      simp [Fml.leaves]
    rw [e]
    have na : 0 ≤ (a.leaves.length : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    have nb : 0 ≤ (b.leaves.length : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Fml.eval, Bool.and_eq_true] at h
      have := a₁ h.1
      have := b₁ h.2
      nlinarith [mul_nonneg (sub_nonneg.2 hx₁) (sub_nonneg.2 hy₁)]
    · simp only [Fml.eval, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · have := a₂ h
        nlinarith [mul_le_mul_of_nonneg_left hy₁ hx₀]
      · have := b₂ h
        nlinarith [mul_le_mul_of_nonneg_right hx₁ hy₀]

end B0016
