module

public import B0199.Cohomology.DualComparison

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Filter Topology Matrix IntegralRepresentation

variable {p : ℕ} [Fact p.Prime]

theorem le_of_forall_rpow_le {a b C : ℝ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → (p : ℝ) ^ ((n : ℝ) * a) ≤ C * (p : ℝ) ^ ((n : ℝ) * b)) : a ≤ b := by
  by_contra hab
  push Not at hab
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hq : (1 : ℝ) < (p : ℝ) ^ (a - b) := Real.one_lt_rpow hp1 (by linarith)
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt C hq
  set n := max N n₀
  have h1 := h n (le_max_left _ _)
  have hpos : 0 < (p : ℝ) ^ ((n : ℝ) * b) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : (p : ℝ) ^ ((n : ℝ) * a) = ((p : ℝ) ^ (a - b)) ^ n * (p : ℝ) ^ ((n : ℝ) * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, ← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [h2] at h1
  have h3 : ((p : ℝ) ^ (a - b)) ^ n ≤ C := le_of_mul_le_mul_right h1 hpos
  have h4 : ((p : ℝ) ^ (a - b)) ^ n₀ ≤ ((p : ℝ) ^ (a - b)) ^ n :=
    pow_le_pow_right₀ hq.le (le_max_right _ _)
  linarith

omit [Fact p.Prime] in
theorem natCast_pow_eq_rpow (x : ℕ) : ((p ^ x : ℕ) : ℝ) = (p : ℝ) ^ (x : ℝ) := by
  rw [Real.rpow_natCast]
  push_cast
  rfl

omit [Fact p.Prime] in
theorem prod_le_pow_sum {ι : Type} (s : Finset ι) (f g : ι → ℕ) (h : ∀ i ∈ s, f i ≤ p ^ g i) :
    ∏ i ∈ s, f i ≤ p ^ ∑ i ∈ s, g i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod h

omit [Fact p.Prime] in
theorem pow_sum_le_prod {ι : Type} (s : Finset ι) (f g : ι → ℕ) (h : ∀ i ∈ s, p ^ g i ≤ f i) :
    p ^ ∑ i ∈ s, g i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod h

omit [Fact p.Prime] in
theorem one_le_prod {ι : Type} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i :=
  Finset.one_le_prod h

variable {F L : Type} [Field F] [Field L] [Algebra F L] {m : ℕ}

theorem one_le_card_invariants {σ : IntegralRepresentation p Gal(L/F) m}
    (hσ : ContinuousIntegral σ) (n : ℕ) (H : Subgroup Gal(L/F)) :
    1 ≤ Nat.card ((levelModule σ hσ n).invariants H) := by
  have : Finite ((levelModule σ hσ n).invariants H) := Subtype.finite
  have : Nonempty ((levelModule σ hσ n).invariants H) := ⟨⟨0, fun g _ => smul_zero g⟩⟩
  exact Nat.one_le_iff_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩)

theorem exists_rpow_bound {a b c e₀ B₀ K : ℕ} {K₂ ε : ℝ} (X : ℕ → ℕ)
    (h₁ : ∀ t : ℕ, p ^ (t * a) ≤ K * X t * p ^ (e₀ + t * b))
    (h₂ : ∀ t : ℕ, (X t : ℝ) ≤ K₂ * (p : ℝ) ^ (((B₀ + t : ℕ) : ℝ) * (c + ε))) :
    ∃ C : ℝ, ∀ t : ℕ, (p : ℝ) ^ ((t : ℝ) * a) ≤ C * (p : ℝ) ^ ((t : ℝ) * (b + c + ε)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨K * K₂ * (p : ℝ) ^ (e₀ : ℝ) * (p : ℝ) ^ ((B₀ : ℝ) * (c + ε)), fun t => ?_⟩
  have h1 : ((p ^ (t * a) : ℕ) : ℝ) ≤ K * X t * ((p ^ (e₀ + t * b) : ℕ) : ℝ) := by
    exact_mod_cast h₁ t
  rw [natCast_pow_eq_rpow, natCast_pow_eq_rpow] at h1
  have h2 : (K : ℝ) * X t * (p : ℝ) ^ (((e₀ + t * b : ℕ)) : ℝ) ≤
      K * (K₂ * (p : ℝ) ^ (((B₀ + t : ℕ) : ℝ) * (c + ε))) * (p : ℝ) ^ (((e₀ + t * b : ℕ)) : ℝ) := by
    gcongr
    exact h₂ t
  have hta : ((t * a : ℕ) : ℝ) = (t : ℝ) * a := by push_cast; ring
  rw [← hta]
  refine (h1.trans h2).trans (le_of_eq ?_)
  have e : ∀ x y : ℝ, (p : ℝ) ^ x * (p : ℝ) ^ y = (p : ℝ) ^ (x + y) := fun x y =>
    (Real.rpow_add hp0 x y).symm
  push_cast
  calc (K : ℝ) * (K₂ * (p : ℝ) ^ (((B₀ : ℝ) + t) * (c + ε))) * (p : ℝ) ^ ((e₀ : ℝ) + t * b) =
        K * K₂ * ((p : ℝ) ^ (((B₀ : ℝ) + t) * (c + ε)) * (p : ℝ) ^ ((e₀ : ℝ) + t * b)) := by ring
    _ = K * K₂ * (p : ℝ) ^ ((e₀ : ℝ) + (B₀ : ℝ) * (c + ε) + (t : ℝ) * (b + c + ε)) := by
        rw [e]
        congr 2
        ring
    _ = K * K₂ * (p : ℝ) ^ (e₀ : ℝ) * (p : ℝ) ^ ((B₀ : ℝ) * (c + ε)) *
          (p : ℝ) ^ ((t : ℝ) * (b + c + ε)) := by
        rw [Real.rpow_add hp0, Real.rpow_add hp0]
        ring

end B0199.Cyclic
