module

public import HNS.Mass
public import HNS.OrderLemma
public import Mathlib.Tactic.Push

/-!
# The finite-order lemma, numeric form

`mass_twist_le` is the counting core of the lemma.  The data are natural numbers
attached to the points of a finite weighted set: `ka`, `kb` (the 2-adic
valuations of the orders of the marks `a`, `b`), `kab m`, `kba m` (those of
`a b^{-(m+1)}`, `b a^{-(m+1)}`) and `kja` (that of `j a`).  The hypotheses are

* the pointwise exclusivity statements supplied by `k2_shear_exclusive`;
* three shears in each direction, a dilation and a twist, each an almost
  measure-preserving partial injection relating these numbers.

The conclusion is `mass μ J ≤ 162 ε` for any predicate `J` that can only hold
where `ka` or `kja` is positive.
-/

@[expose] public section

namespace HNS

/-- Clamp an integer to `[-4, 4]`. -/
def clamp4 (s : ℤ) : ℤ := if s ≤ -4 then -4 else if 4 ≤ s then 4 else s

theorem clamp4_ge (s : ℤ) : -4 ≤ clamp4 s := by
  unfold clamp4; split_ifs <;> omega

theorem clamp4_le (s : ℤ) : clamp4 s ≤ 4 := by
  unfold clamp4; split_ifs <;> omega

theorem clamp4_mono {s t : ℤ} (h : s ≤ t) : clamp4 s ≤ clamp4 t := by
  unfold clamp4; split_ifs <;> omega

theorem clamp4_succ_le {s t : ℤ} (h1 : -2 < s) (h2 : s < 2) (h : s + 1 ≤ t) :
    clamp4 s + 1 ≤ clamp4 t := by
  unfold clamp4; split_ifs <;> omega

variable {Ω : Type*} [Fintype Ω]

theorem mass_congr {μ : Ω → ℝ} {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) :
    mass μ P = mass μ Q := by
  have : P = Q := funext fun ω ↦ propext (h ω)
  rw [this]

theorem mass_add_mass_not (μ : Ω → ℝ) (P : Ω → Prop) :
    mass μ P + mass μ (fun ω ↦ ¬ P ω) = mass μ (fun _ ↦ True) := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hP : P ω
  · rw [ite_eq_left hP, ite_eq_right (not_not.mpr hP), ite_eq_left trivial, add_zero]
  · rw [ite_eq_right hP, ite_eq_left hP, ite_eq_left trivial, zero_add]

/-- **The finite-order lemma, numeric form.** -/
theorem mass_twist_le {μ : Ω → ℝ} {ε : ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (ka kb kja : Ω → ℕ) (kab kba : Fin 3 → Ω → ℕ) (J : Ω → Prop)
    (hexa0 : ∀ ω m, ka ω + 2 ≤ kb ω → ¬ (kab m ω + 2 ≤ kb ω))
    (hexa1 : ∀ ω m m', m ≠ m' → kab m ω + 2 ≤ kb ω → ¬ (kab m' ω + 2 ≤ kb ω))
    (hexb0 : ∀ ω m, kb ω + 2 ≤ ka ω → ¬ (kba m ω + 2 ≤ ka ω))
    (hexb1 : ∀ ω m m', m ≠ m' → kba m ω + 2 ≤ ka ω → ¬ (kba m' ω + 2 ≤ ka ω))
    (hJ : ∀ ω, J ω → 0 < ka ω ∨ 0 < kja ω)
    (S1 : Fin 3 → NearMP μ ε)
    (hS1 : ∀ m ω, (S1 m).dom ω →
      ka ω = kab m ((S1 m).φ ω) ∧ kb ω = kb ((S1 m).φ ω))
    (S2 : Fin 3 → NearMP μ ε)
    (hS2 : ∀ m ω, (S2 m).dom ω →
      kb ω = kba m ((S2 m).φ ω) ∧ ka ω = ka ((S2 m).φ ω))
    (D : NearMP μ ε)
    (hD : ∀ ω, D.dom ω → ka (D.φ ω) = ka ω - 1 ∧ kb ω = kb (D.φ ω) - 1)
    (X : NearMP μ ε) (hX : ∀ ω, X.dom ω → ka ω = kja (X.φ ω)) :
    mass μ J ≤ 162 * ε := by
  have hε : 0 ≤ ε := le_trans (mass_nonneg hμ _) D.off
  -- Step 1: the shear bounds.
  have hE : 4 * mass μ (fun ω ↦ ka ω + 2 ≤ kb ω) ≤ mass μ (fun ω ↦ 0 < kb ω) + 6 * ε := by
    have h4 := mass_four_le hμ
      (P₀ := fun ω ↦ ka ω + 2 ≤ kb ω) (P₁ := fun ω ↦ kab 0 ω + 2 ≤ kb ω)
      (P₂ := fun ω ↦ kab 1 ω + 2 ≤ kb ω) (P₃ := fun ω ↦ kab 2 ω + 2 ≤ kb ω)
      (Q := fun ω ↦ 0 < kb ω)
      (fun ω h ↦ by omega) (fun ω h ↦ by omega) (fun ω h ↦ by omega) (fun ω h ↦ by omega)
      (fun ω ↦ hexa0 ω 0) (fun ω ↦ hexa0 ω 1) (fun ω ↦ hexa0 ω 2)
      (fun ω ↦ hexa1 ω 0 1 (by decide)) (fun ω ↦ hexa1 ω 0 2 (by decide))
      (fun ω ↦ hexa1 ω 1 2 (by decide))
    have t : ∀ m : Fin 3, mass μ (fun ω ↦ ka ω + 2 ≤ kb ω) ≤
        mass μ (fun ω ↦ kab m ω + 2 ≤ kb ω) + 2 * ε := by
      intro m
      apply (S1 m).mass_le hμ
      intro ω hd hω
      obtain ⟨h1, h2⟩ := hS1 m ω hd
      omega
    have t0 := t 0
    have t1 := t 1
    have t2 := t 2
    linarith
  have hF : 4 * mass μ (fun ω ↦ kb ω + 2 ≤ ka ω) ≤ mass μ (fun ω ↦ 0 < ka ω) + 6 * ε := by
    have h4 := mass_four_le hμ
      (P₀ := fun ω ↦ kb ω + 2 ≤ ka ω) (P₁ := fun ω ↦ kba 0 ω + 2 ≤ ka ω)
      (P₂ := fun ω ↦ kba 1 ω + 2 ≤ ka ω) (P₃ := fun ω ↦ kba 2 ω + 2 ≤ ka ω)
      (Q := fun ω ↦ 0 < ka ω)
      (fun ω h ↦ by omega) (fun ω h ↦ by omega) (fun ω h ↦ by omega) (fun ω h ↦ by omega)
      (fun ω ↦ hexb0 ω 0) (fun ω ↦ hexb0 ω 1) (fun ω ↦ hexb0 ω 2)
      (fun ω ↦ hexb1 ω 0 1 (by decide)) (fun ω ↦ hexb1 ω 0 2 (by decide))
      (fun ω ↦ hexb1 ω 1 2 (by decide))
    have t : ∀ m : Fin 3, mass μ (fun ω ↦ kb ω + 2 ≤ ka ω) ≤
        mass μ (fun ω ↦ kba m ω + 2 ≤ ka ω) + 2 * ε := by
      intro m
      apply (S2 m).mass_le hμ
      intro ω hd hω
      obtain ⟨h1, h2⟩ := hS2 m ω hd
      omega
    have t0 := t 0
    have t1 := t 1
    have t2 := t 2
    linarith
  -- Step 2: the dilation drift.
  let G : Ω → ℝ := fun ω ↦ ((clamp4 ((kb ω : ℤ) - ka ω) : ℤ) : ℝ) + 4
  have hG0 : ∀ ω, 0 ≤ G ω := by
    intro ω
    have h := clamp4_ge ((kb ω : ℤ) - ka ω)
    have h' : ((-4 : ℤ) : ℝ) ≤ ((clamp4 ((kb ω : ℤ) - ka ω) : ℤ) : ℝ) := by exact_mod_cast h
    simp only [G]
    push_cast at h'
    linarith
  have hG8 : ∀ ω, G ω ≤ 8 := by
    intro ω
    have h := clamp4_le ((kb ω : ℤ) - ka ω)
    have h' : ((clamp4 ((kb ω : ℤ) - ka ω) : ℤ) : ℝ) ≤ ((4 : ℤ) : ℝ) := by exact_mod_cast h
    simp only [G]
    push_cast at h'
    linarith
  have hmono : ∀ ω, D.dom ω → G ω ≤ G (D.φ ω) := by
    intro ω hd
    obtain ⟨h1, h2⟩ := hD ω hd
    have h : clamp4 ((kb ω : ℤ) - ka ω) ≤ clamp4 ((kb (D.φ ω) : ℤ) - ka (D.φ ω)) :=
      clamp4_mono (by omega)
    have h' : ((clamp4 ((kb ω : ℤ) - ka ω) : ℤ) : ℝ) ≤
        ((clamp4 ((kb (D.φ ω) : ℤ) - ka (D.φ ω)) : ℤ) : ℝ) := by exact_mod_cast h
    simp only [G]
    linarith
  have hstep : ∀ ω, D.dom ω →
      (¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω)) →
        G ω + 1 ≤ G (D.φ ω) := by
    intro ω hd hR
    obtain ⟨h1, h2⟩ := hD ω hd
    have h : clamp4 ((kb ω : ℤ) - ka ω) + 1 ≤ clamp4 ((kb (D.φ ω) : ℤ) - ka (D.φ ω)) :=
      clamp4_succ_le (by omega) (by omega) (by omega)
    have h' : ((clamp4 ((kb ω : ℤ) - ka ω) + 1 : ℤ) : ℝ) ≤
        ((clamp4 ((kb (D.φ ω) : ℤ) - ka (D.φ ω)) : ℤ) : ℝ) := by exact_mod_cast h
    simp only [G]
    push_cast at h'
    linarith
  have hR := D.mass_drift_le hμ G 8 (by norm_num) hG0 hG8 hmono
    (R := fun ω ↦ ¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω)) hstep
  -- Step 3: `a` and `b` have odd order almost everywhere.
  have hp1 : mass μ (fun ω ↦ 0 < ka ω) ≤
      mass μ (fun ω ↦ ka ω + 2 ≤ kb ω) + (mass μ (fun ω ↦ kb ω + 2 ≤ ka ω) +
        mass μ (fun ω ↦ ¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧
          (0 < ka ω ∨ 0 < kb ω))) := by
    refine le_trans (mass_le_add hμ (Q := fun ω ↦ ka ω + 2 ≤ kb ω)
      (R := fun ω ↦ kb ω + 2 ≤ ka ω ∨ (¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧
        (0 < ka ω ∨ 0 < kb ω))) ?_) ?_
    · intro ω h
      by_cases h1 : ka ω + 2 ≤ kb ω
      · exact Or.inl h1
      · by_cases h2 : kb ω + 2 ≤ ka ω
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, Or.inl h⟩)
    · have := mass_le_add hμ (P := fun ω ↦ kb ω + 2 ≤ ka ω ∨
        (¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω)))
        (Q := fun ω ↦ kb ω + 2 ≤ ka ω)
        (R := fun ω ↦ ¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω))
        (fun ω h ↦ h)
      linarith
  have hp2 : mass μ (fun ω ↦ 0 < kb ω) ≤
      mass μ (fun ω ↦ ka ω + 2 ≤ kb ω) + (mass μ (fun ω ↦ kb ω + 2 ≤ ka ω) +
        mass μ (fun ω ↦ ¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧
          (0 < ka ω ∨ 0 < kb ω))) := by
    refine le_trans (mass_le_add hμ (Q := fun ω ↦ ka ω + 2 ≤ kb ω)
      (R := fun ω ↦ kb ω + 2 ≤ ka ω ∨ (¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧
        (0 < ka ω ∨ 0 < kb ω))) ?_) ?_
    · intro ω h
      by_cases h1 : ka ω + 2 ≤ kb ω
      · exact Or.inl h1
      · by_cases h2 : kb ω + 2 ≤ ka ω
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2, Or.inr h⟩)
    · have := mass_le_add hμ (P := fun ω ↦ kb ω + 2 ≤ ka ω ∨
        (¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω)))
        (Q := fun ω ↦ kb ω + 2 ≤ ka ω)
        (R := fun ω ↦ ¬ (ka ω + 2 ≤ kb ω) ∧ ¬ (kb ω + 2 ≤ ka ω) ∧ (0 < ka ω ∨ 0 < kb ω))
        (fun ω h ↦ h)
      linarith
  have hp1' : mass μ (fun ω ↦ 0 < ka ω) ≤ 80 * ε := by
    have h0 := mass_nonneg hμ (fun ω ↦ 0 < kb ω)
    have h17 : (2 * (8 : ℝ) + 1) * ε = 17 * ε := by ring
    rw [h17] at hR
    linarith
  -- Step 4: the twist.
  have hX1 : mass μ (fun ω ↦ ka ω = 0) ≤ mass μ (fun ω ↦ kja ω = 0) + 2 * ε := by
    apply X.mass_le hμ
    intro ω hd hω
    have := hX ω hd
    omega
  have hkja : mass μ (fun ω ↦ 0 < kja ω) ≤ mass μ (fun ω ↦ 0 < ka ω) + 2 * ε := by
    have e1 := mass_add_mass_not μ (fun ω ↦ ka ω = 0)
    have e2 := mass_add_mass_not μ (fun ω ↦ kja ω = 0)
    have c1 : mass μ (fun ω ↦ ¬ ka ω = 0) = mass μ (fun ω ↦ 0 < ka ω) :=
      mass_congr fun ω ↦ by omega
    have c2 : mass μ (fun ω ↦ ¬ kja ω = 0) = mass μ (fun ω ↦ 0 < kja ω) :=
      mass_congr fun ω ↦ by omega
    linarith
  have hJm : mass μ J ≤ mass μ (fun ω ↦ 0 < ka ω) + mass μ (fun ω ↦ 0 < kja ω) :=
    mass_le_add hμ hJ
  linarith

end HNS
