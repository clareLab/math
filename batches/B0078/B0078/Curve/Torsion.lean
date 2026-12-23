module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

open WeierstrassCurve WeierstrassCurve.Affine

namespace B0078

noncomputable section

namespace Torsion

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

local notation "ρ" => (5 : ℚ)⁻¹

lemma pn_nonneg (q : ℚ) : 0 ≤ padicNorm 5 q := padicNorm.nonneg q

lemma pn_mul (q r : ℚ) : padicNorm 5 (q * r) = padicNorm 5 q * padicNorm 5 r := padicNorm.mul q r

lemma pn_div (q r : ℚ) : padicNorm 5 (q / r) = padicNorm 5 q / padicNorm 5 r := padicNorm.div q r

lemma pn_pow (q : ℚ) (n : ℕ) : padicNorm 5 (q ^ n) = padicNorm 5 q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pn_mul, ih, pow_succ]

lemma pn_neg (q : ℚ) : padicNorm 5 (-q) = padicNorm 5 q := padicNorm.neg q

lemma pn_eq_zero {q : ℚ} : padicNorm 5 q = 0 ↔ q = 0 :=
  ⟨padicNorm.zero_of_padicNorm_eq_zero, fun h => by simp [h]⟩

lemma pn_nat {n : ℕ} (h : ¬ 5 ∣ n) : padicNorm 5 n = 1 := (padicNorm.nat_eq_one_iff n).mpr h

lemma pn_two : padicNorm 5 2 = 1 := by exact_mod_cast pn_nat (n := 2) (by norm_num)

lemma pn_six : padicNorm 5 6 = 1 := by exact_mod_cast pn_nat (n := 6) (by norm_num)

lemma pn_five : padicNorm 5 5 = ρ := by
  have := padicNorm.padicNorm_p_of_prime (p := 5)
  exact_mod_cast this

lemma pn_add_of_lt {q r : ℚ} (h : padicNorm 5 r < padicNorm 5 q) : padicNorm 5 (q + r) = padicNorm 5
    q := by
  rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le]

lemma pn_one_add {ε : ℚ} (h : padicNorm 5 ε < 1) : padicNorm 5 (1 + ε) = 1 := by
  have := pn_add_of_lt (q := 1) (r := ε) (by rwa [padicNorm.one])
  rwa [padicNorm.one] at this

lemma rho_pos : 0 < ρ := by norm_num

lemma rho_pow_le {m n : ℕ} (h : m ≤ n) : ρ ^ n ≤ ρ ^ m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma rho_pow_lt {m n : ℕ} (h : m < n) : ρ ^ n < ρ ^ m :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

lemma rho_pow_lt_one {n : ℕ} (hn : 1 ≤ n) : ρ ^ n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

lemma five_pow_mul_rho_pow (n : ℕ) : (5 : ℚ) ^ n * ρ ^ n = 1 := by
  rw [← mul_pow]; norm_num

def WQ₀ : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, -2⟩

@[simp] lemma WQ₀_a₁ : WQ₀.a₁ = 0 := rfl
@[simp] lemma WQ₀_a₂ : WQ₀.a₂ = 0 := rfl
@[simp] lemma WQ₀_a₃ : WQ₀.a₃ = 0 := rfl
@[simp] lemma WQ₀_a₄ : WQ₀.a₄ = 0 := rfl
@[simp] lemma WQ₀_a₆ : WQ₀.a₆ = -2 := rfl

abbrev WQ : WeierstrassCurve.Affine ℚ := WQ₀⁄ℚ

@[simp] lemma WQ_a₁ : WQ.a₁ = 0 := by simp [WQ, WQ₀]
@[simp] lemma WQ_a₂ : WQ.a₂ = 0 := by simp [WQ, WQ₀]
@[simp] lemma WQ_a₃ : WQ.a₃ = 0 := by simp [WQ, WQ₀]
@[simp] lemma WQ_a₄ : WQ.a₄ = 0 := by simp [WQ, WQ₀]
@[simp] lemma WQ_a₆ : WQ.a₆ = -2 := by simp [WQ, WQ₀]

lemma WQ_equation {x y : ℚ} (h : WQ.Equation x y) : y ^ 2 = x ^ 3 - 2 := by
  rw [equation_iff] at h
  simpa [sub_eq_add_neg] using h

lemma WQ_negY (x y : ℚ) : WQ.negY x y = -y := by simp [negY]

structure NearInfinity (ν : ℕ) (x y : ℚ) : Prop where
  eqn : y ^ 2 = x ^ 3 - 2
  big : (5 : ℚ) ^ (2 * ν) ≤ padicNorm 5 x

section NearInfinity

variable {ν : ℕ} (hν : 1 ≤ ν) {x y : ℚ} (h : NearInfinity ν x y)
include hν h

lemma NearInfinity.one_lt : 1 < padicNorm 5 x := by
  refine lt_of_lt_of_le ?_ h.big
  exact one_lt_pow₀ (by norm_num) (by omega)

lemma NearInfinity.norm_y_sq : padicNorm 5 y ^ 2 = padicNorm 5 x ^ 3 := by
  have h1 : padicNorm 5 (x ^ 3 + (-2)) = padicNorm 5 (x ^ 3) := by
    apply pn_add_of_lt
    rw [pn_neg, pn_two, pn_pow]
    exact one_lt_pow₀ (h.one_lt hν) (by norm_num)
  rw [← pn_pow, h.eqn, sub_eq_add_neg, h1, pn_pow]

lemma NearInfinity.y_ne_zero : y ≠ 0 := by
  intro hy
  have := h.norm_y_sq hν
  rw [hy, padicNorm.zero] at this
  have h2 : 0 < padicNorm 5 x ^ 3 := pow_pos (lt_trans one_pos (h.one_lt hν)) 3
  rw [← this] at h2
  norm_num at h2

lemma NearInfinity.x_ne_zero : x ≠ 0 := by
  intro hx
  have := h.one_lt hν
  rw [hx, padicNorm.zero] at this
  norm_num at this

lemma NearInfinity.norm_t : padicNorm 5 (x / y) ≤ ρ ^ ν := by
  have hx := h.one_lt hν
  have hpos : 0 < padicNorm 5 x := lt_trans one_pos hx
  apply le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg rho_pos.le _)
  have e : padicNorm 5 (x / y) ^ 2 = (padicNorm 5 x)⁻¹ := by
    rw [pn_div, div_pow, h.norm_y_sq hν]
    field_simp
  rw [e, ← pow_mul, mul_comm]
  have h5 : (5 : ℚ) ^ (2 * ν) * ρ ^ (2 * ν) = 1 := five_pow_mul_rho_pow _
  have h5' : 0 < (5 : ℚ) ^ (2 * ν) := pow_pos (by norm_num) _
  rw [inv_le_comm₀ hpos (pow_pos rho_pos _)]
  calc (ρ ^ (2 * ν))⁻¹ = (5 : ℚ) ^ (2 * ν) := by
        rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (pow_pos rho_pos _).ne']; exact h5
    _ ≤ padicNorm 5 x := h.big

lemma NearInfinity.norm_s : padicNorm 5 (1 / y) ≤ ρ ^ (3 * ν) := by
  have hx := h.one_lt hν
  have hpos : 0 < padicNorm 5 x := lt_trans one_pos hx
  apply le_of_pow_le_pow_left₀ two_ne_zero (pow_nonneg rho_pos.le _)
  have e : padicNorm 5 (1 / y) ^ 2 = (padicNorm 5 x ^ 3)⁻¹ := by
    rw [pn_div, padicNorm.one, div_pow, one_pow, h.norm_y_sq hν, one_div]
  rw [e, ← pow_mul]
  have hc : ((5 : ℚ) ^ (2 * ν)) ^ 3 ≤ padicNorm 5 x ^ 3 :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) _) h.big 3
  rw [inv_le_comm₀ (pow_pos hpos 3) (pow_pos rho_pos _)]
  calc (ρ ^ (3 * ν * 2))⁻¹ = ((5 : ℚ) ^ (2 * ν)) ^ 3 := by
        rw [← pow_mul, show 2 * ν * 3 = 3 * ν * 2 by ring, eq_comm,
          ← mul_eq_one_iff_eq_inv₀ (pow_pos rho_pos _).ne']
        exact five_pow_mul_rho_pow _
    _ ≤ padicNorm 5 x ^ 3 := hc

lemma NearInfinity.ts_eq : 1 / y = (x / y) ^ 3 - 2 * (1 / y) ^ 3 := by
  have hy := h.y_ne_zero hν
  rw [div_pow, div_pow, one_pow, mul_one_div, div_sub_div_same, ← h.eqn]
  field_simp

end NearInfinity

lemma vieta {x₁ x₂ ℓ c : ℚ} (hR2 : (ℓ * x₁ + c) ^ 2 = x₁ ^ 3 - 2)
    (hR1 : ℓ ^ 2 * (x₁ + x₂) + 2 * ℓ * c = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) :
    (ℓ * x₁ + c) * (ℓ * x₂ + c) * (ℓ * (ℓ ^ 2 - x₁ - x₂) + c) = c ^ 3 + 2 * ℓ ^ 3 ∧
    x₁ * (ℓ * x₂ + c) * (ℓ * (ℓ ^ 2 - x₁ - x₂) + c) +
      x₂ * (ℓ * x₁ + c) * (ℓ * (ℓ ^ 2 - x₁ - x₂) + c) +
      (ℓ ^ 2 - x₁ - x₂) * (ℓ * x₁ + c) * (ℓ * x₂ + c) = 6 * ℓ ^ 2 := by
  have e₂ : x₁ * x₂ + (ℓ ^ 2 - x₁ - x₂) * (x₁ + x₂) = -2 * ℓ * c := by linear_combination hR1
  have e₃ : x₁ * x₂ * (ℓ ^ 2 - x₁ - x₂) = c ^ 2 + 2 := by linear_combination x₁ * hR1 - hR2
  constructor
  · linear_combination ℓ ^ 3 * e₃ + ℓ ^ 2 * c * e₂
  · linear_combination 3 * ℓ ^ 2 * e₃ + 2 * ℓ * c * e₂

lemma delta_norm {ν : ℕ} (hν : 1 ≤ ν) {s₁ s₂ : ℚ} (ns₁ : padicNorm 5 s₁ ≤ ρ ^ (3 * ν))
    (ns₂ : padicNorm 5 s₂ ≤ ρ ^ (3 * ν)) :
    padicNorm 5 (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) = 1 := by
  apply pn_one_add
  refine lt_of_le_of_lt ?_ (rho_pow_lt_one (n := 6 * ν) (by omega))
  rw [pn_mul, pn_two, one_mul]
  have b1 : padicNorm 5 (s₁ ^ 2) ≤ ρ ^ (6 * ν) := by
    rw [pn_pow, show 6 * ν = 3 * ν * 2 by ring, pow_mul]
    exact pow_le_pow_left₀ (pn_nonneg _) ns₁ 2
  have b2 : padicNorm 5 (s₁ * s₂) ≤ ρ ^ (6 * ν) := by
    rw [pn_mul, show 6 * ν = 3 * ν + 3 * ν by ring, pow_add]
    exact mul_le_mul ns₁ ns₂ (pn_nonneg _) (pow_nonneg rho_pos.le _)
  have b3 : padicNorm 5 (s₂ ^ 2) ≤ ρ ^ (6 * ν) := by
    rw [pn_pow, show 6 * ν = 3 * ν * 2 by ring, pow_mul]
    exact pow_le_pow_left₀ (pn_nonneg _) ns₂ 2
  exact (padicNorm.nonarchimedean (p := 5)).trans (max_le ((padicNorm.nonarchimedean (p := 5)).trans
      (max_le b1 b2)) b3)

lemma ts_line {ν : ℕ} (hν : 1 ≤ ν) {t₁ s₁ t₂ s₂ α γ : ℚ} (nt₁ : padicNorm 5 t₁ ≤ ρ ^ ν)
    (nt₂ : padicNorm 5 t₂ ≤ ρ ^ ν) (ns₁ : padicNorm 5 s₁ ≤ ρ ^ (3 * ν))
    (ns₂ : padicNorm 5 s₂ ≤ ρ ^ (3 * ν)) (E₁ : s₁ = t₁ ^ 3 - 2 * s₁ ^ 3)
    (E₂ : s₂ = t₂ ^ 3 - 2 * s₂ ^ 3)
    (hα : α * (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) = t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2)
    (hγ : γ = s₁ - α * t₁) :
    padicNorm 5 α ≤ ρ ^ (2 * ν) ∧ padicNorm 5 γ ≤ ρ ^ (3 * ν) ∧ s₂ = α * t₂ + γ := by
  have nδ := delta_norm hν ns₁ ns₂
  have hδ0 : (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) ≠ 0 := fun h0 => by
    rw [h0, padicNorm.zero] at nδ; norm_num at nδ
  have nνν : padicNorm 5 (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2) ≤ ρ ^ (2 * ν) := by
    have b1 : padicNorm 5 (t₁ ^ 2) ≤ ρ ^ (2 * ν) := by
      rw [pn_pow, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pn_nonneg _) nt₁ 2
    have b2 : padicNorm 5 (t₁ * t₂) ≤ ρ ^ (2 * ν) := by
      rw [pn_mul, two_mul, pow_add]
      exact mul_le_mul nt₁ nt₂ (pn_nonneg _) (pow_nonneg rho_pos.le _)
    have b3 : padicNorm 5 (t₂ ^ 2) ≤ ρ ^ (2 * ν) := by
      rw [pn_pow, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (pn_nonneg _) nt₂ 2
    exact (padicNorm.nonarchimedean (p := 5)).trans (max_le ((padicNorm.nonarchimedean (p :=
        5)).trans (max_le b1 b2)) b3)
  have nα : padicNorm 5 α ≤ ρ ^ (2 * ν) := by
    have := congrArg (padicNorm 5) hα
    rw [pn_mul, nδ, mul_one] at this
    rw [this]; exact nνν
  refine ⟨nα, ?_, ?_⟩
  · rw [hγ]
    refine (padicNorm.sub (p := 5)).trans (max_le ns₁ ?_)
    rw [pn_mul, show 3 * ν = 2 * ν + ν by ring, pow_add]
    exact mul_le_mul nα nt₁ (pn_nonneg _) (pow_nonneg rho_pos.le _)
  · have h1 : (s₂ - s₁) * (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
        (t₂ - t₁) * α * (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) := by
      linear_combination E₂ - E₁ - (t₂ - t₁) * hα
    have h2 : s₂ - s₁ = (t₂ - t₁) * α := mul_right_cancel₀ hδ0 h1
    rw [hγ]; linear_combination h2

lemma xy_line {x y t s α γ : ℚ} (ht : t * y = x) (hs : s * y = 1) (hl : s = α * t + γ) :
    γ * y + α * x = 1 := by
  linear_combination -y * hl + hs - α * ht

theorem add_estimate {ν : ℕ} (hν : 1 ≤ ν) {x₁ y₁ x₂ y₂ ℓ : ℚ} (h₁ : NearInfinity ν x₁ y₁)
    (h₂ : NearInfinity ν x₂ y₂)
    (hℓ : (x₁ ≠ x₂ ∧ ℓ * (x₁ - x₂) = y₁ - y₂) ∨ (x₁ = x₂ ∧ y₁ = y₂ ∧ ℓ * (2 * y₁) = 3 * x₁ ^ 2))
    (h₃ : (-(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁)) ^ 2 = (ℓ ^ 2 - x₁ - x₂) ^ 3 - 2) :
    NearInfinity ν (ℓ ^ 2 - x₁ - x₂) (-(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁)) ∧
      padicNorm 5 ((ℓ ^ 2 - x₁ - x₂) / (-(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁)) - x₁ / y₁ - x₂ / y₂) ≤
        ρ ^ (5 * ν) := by
  have hy₁ := h₁.y_ne_zero hν
  have hy₂ := h₂.y_ne_zero hν
  obtain ⟨t₁, s₁, ht₁, hs₁, nt₁, ns₁, E₁, ht₁'⟩ : ∃ t s : ℚ, t * y₁ = x₁ ∧ s * y₁ = 1 ∧
      padicNorm 5 t ≤ ρ ^ ν ∧ padicNorm 5 s ≤ ρ ^ (3 * ν) ∧ s = t ^ 3 - 2 * s ^ 3 ∧ t = x₁ / y₁ :=
    ⟨x₁ / y₁, 1 / y₁, div_mul_cancel₀ _ hy₁, one_div_mul_cancel hy₁, h₁.norm_t hν, h₁.norm_s hν,
      h₁.ts_eq hν, rfl⟩
  obtain ⟨t₂, s₂, ht₂, hs₂, nt₂, ns₂, E₂, ht₂'⟩ : ∃ t s : ℚ, t * y₂ = x₂ ∧ s * y₂ = 1 ∧
      padicNorm 5 t ≤ ρ ^ ν ∧ padicNorm 5 s ≤ ρ ^ (3 * ν) ∧ s = t ^ 3 - 2 * s ^ 3 ∧ t = x₂ / y₂ :=
    ⟨x₂ / y₂, 1 / y₂, div_mul_cancel₀ _ hy₂, one_div_mul_cancel hy₂, h₂.norm_t hν, h₂.norm_s hν,
      h₂.ts_eq hν, rfl⟩
  have nδ := delta_norm hν ns₁ ns₂
  have hδ0 : (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) ≠ 0 := fun h0 => by
    rw [h0, padicNorm.zero] at nδ; norm_num at nδ
  obtain ⟨α, hα⟩ : ∃ α : ℚ, α * (1 + 2 * (s₁ ^ 2 + s₁ * s₂ + s₂ ^ 2)) =
      t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 := ⟨_, div_mul_cancel₀ _ hδ0⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℚ, γ = s₁ - α * t₁ := ⟨_, rfl⟩
  obtain ⟨nα, nγ, hl₂⟩ := ts_line hν nt₁ nt₂ ns₁ ns₂ E₁ E₂ hα hγ
  have L₁ : γ * y₁ + α * x₁ = 1 := xy_line ht₁ hs₁ (by rw [hγ]; ring)
  have L₂ : γ * y₂ + α * x₂ = 1 := xy_line ht₂ hs₂ hl₂
  obtain ⟨hγ0, hℓγ, hY₂, hR1⟩ : γ ≠ 0 ∧ ℓ * γ = -α ∧ y₂ = ℓ * x₂ + (y₁ - ℓ * x₁) ∧
      ℓ ^ 2 * (x₁ + x₂) + 2 * ℓ * (y₁ - ℓ * x₁) = x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 := by
    rcases hℓ with ⟨hne, hℓ'⟩ | ⟨hxe, hye, hℓ'⟩
    · have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
      have h1 : (ℓ * γ + α) * (x₁ - x₂) = 0 := by linear_combination γ * hℓ' + L₁ - L₂
      have hℓγ' : ℓ * γ = -α := by
        have := (mul_eq_zero.mp h1).resolve_right hsub
        linear_combination this
      have hY₂' : y₂ = ℓ * x₂ + (y₁ - ℓ * x₁) := by linear_combination hℓ'
      refine ⟨fun h0 => ?_, hℓγ', hY₂', ?_⟩
      · rw [h0, mul_zero] at hℓγ'
        have hα0 : α = 0 := by linear_combination hℓγ'
        rw [h0, hα0] at L₁
        norm_num at L₁
      · have h2 : (x₁ - x₂) * (ℓ ^ 2 * (x₁ + x₂) + 2 * ℓ * (y₁ - ℓ * x₁) -
            (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) = 0 := by
          linear_combination h₁.eqn - h₂.eqn + (ℓ * x₂ + (y₁ - ℓ * x₁) + y₂) * hY₂'
        have := (mul_eq_zero.mp h2).resolve_left hsub
        linear_combination this
    · subst hxe hye
      have ht : t₂ = t₁ := mul_right_cancel₀ hy₁ (by rw [ht₁, ht₂])
      have hs : s₂ = s₁ := mul_right_cancel₀ hy₁ (by rw [hs₁, hs₂])
      subst ht hs
      have hα' : α * (y₁ ^ 2 + 6) = 3 * x₁ ^ 2 := by
        linear_combination y₁ ^ 2 * hα - 6 * α * (s₂ * y₁ + 1) * hs₁ + 3 * (t₂ * y₁ + x₁) * ht₁
      have heq := h₁.eqn
      have hγ0 : γ ≠ 0 := by
        intro h0
        have h2 : 2 * y₁ ^ 2 = 0 := by
          linear_combination -x₁ * hα' + (y₁ ^ 2 + 6) * L₁ + 3 * heq - (y₁ ^ 2 + 6) * y₁ * h0
        exact hy₁ (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination h2 / 2))
      refine ⟨hγ0, ?_, by ring, by linear_combination hℓ'⟩
      have h2y : 2 * y₁ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hy₁)
      apply mul_right_cancel₀ h2y
      linear_combination γ * y₁ * hℓ' + 3 * x₁ ^ 2 * L₁ - hα' + 3 * α * heq
  have hcγ : (y₁ - ℓ * x₁) * γ = 1 := by linear_combination L₁ - x₁ * hℓγ
  obtain ⟨hA, hB⟩ := vieta (x₁ := x₁) (x₂ := x₂) (ℓ := ℓ) (c := y₁ - ℓ * x₁)
    (by rw [show ℓ * x₁ + (y₁ - ℓ * x₁) = y₁ by ring]; exact h₁.eqn) hR1
  rw [← hY₂, show ℓ * x₁ + (y₁ - ℓ * x₁) = y₁ by ring] at hA hB
  set x₃ := ℓ ^ 2 - x₁ - x₂ with hx₃
  set y₃ := -(ℓ * (x₃ - x₁) + y₁) with hy₃
  have hY₃ : ℓ * x₃ + (y₁ - ℓ * x₁) = -y₃ := by rw [hy₃]; ring
  rw [hY₃] at hA hB
  have nα3 : padicNorm 5 (2 * α ^ 3) < 1 := by
    rw [pn_mul, pn_two, one_mul, pn_pow]
    refine lt_of_le_of_lt (pow_le_pow_left₀ (pn_nonneg _) nα 3) ?_
    rw [← pow_mul]; exact rho_pow_lt_one (by omega)
  have nQ : padicNorm 5 (1 - 2 * α ^ 3) = 1 := by
    rw [sub_eq_add_neg]; apply pn_one_add; rwa [pn_neg]
  have hQ0 : 1 - 2 * α ^ 3 ≠ 0 := fun h0 => by rw [h0, padicNorm.zero] at nQ; norm_num at nQ
  have hAγ : y₁ * y₂ * -y₃ * γ ^ 3 = 1 - 2 * α ^ 3 := by
    rw [hA]; linear_combination ((y₁ - ℓ * x₁) ^ 2 * γ ^ 2 + (y₁ - ℓ * x₁) * γ + 1) * hcγ +
      (2 * (ℓ ^ 2 * γ ^ 2 - ℓ * γ * α + α ^ 2)) * hℓγ
  have hy₃0 : y₃ ≠ 0 := by
    intro h0
    rw [h0, neg_zero, mul_zero, zero_mul] at hAγ
    exact hQ0 hAγ.symm
  have hT : x₃ / y₃ - x₁ / y₁ - x₂ / y₂ = -(6 * α ^ 2 * γ) / (1 - 2 * α ^ 3) := by
    rw [div_sub_div _ _ hy₃0 hy₁, div_sub_div _ _ (mul_ne_zero hy₃0 hy₁) hy₂,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hy₃0 hy₁) hy₂) hQ0,
      show α = -(ℓ * γ) by linear_combination hℓγ]
    linear_combination (1 + 2 * ℓ ^ 3 * γ ^ 3) * hB - 6 * ℓ ^ 2 * γ ^ 3 * hA -
      6 * ℓ ^ 2 * (((y₁ - ℓ * x₁) * γ) ^ 2 + (y₁ - ℓ * x₁) * γ + 1) * hcγ
  have nE : padicNorm 5 (-(6 * α ^ 2 * γ) / (1 - 2 * α ^ 3)) ≤ ρ ^ (7 * ν) := by
    rw [pn_div, nQ, div_one, pn_neg, pn_mul, pn_mul, pn_six, one_mul, pn_pow,
      show 7 * ν = 2 * ν * 2 + 3 * ν by ring, pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (pn_nonneg _) nα 2) nγ (pn_nonneg _)
      (pow_nonneg (pow_nonneg rho_pos.le _) _)
  refine ⟨⟨h₃, ?_⟩, ?_⟩
  · have hT₃ : padicNorm 5 (x₃ / y₃) ≤ ρ ^ ν := by
      have e : x₃ / y₃ = t₁ + t₂ + -(6 * α ^ 2 * γ) / (1 - 2 * α ^ 3) := by
        rw [← hT, ht₁', ht₂']; ring
      rw [e]
      refine (padicNorm.nonarchimedean (p := 5)).trans
        (max_le ((padicNorm.nonarchimedean (p := 5)).trans (max_le nt₁ nt₂))
        (nE.trans (rho_pow_le (by omega))))
    have hγy : γ * y₃ = α * x₃ - 1 := by
      rw [hy₃]; linear_combination -x₃ * hℓγ - hcγ
    have hS : 1 / y₃ = α * (x₃ / y₃) - γ := by
      have key : (α * (x₃ / y₃) - γ) * y₃ = 1 := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hy₃0]; linear_combination -hγy
      exact (eq_one_div_of_mul_eq_one_left key).symm
    have nS : padicNorm 5 (1 / y₃) ≤ ρ ^ (3 * ν) := by
      rw [hS]
      refine (padicNorm.sub (p := 5)).trans (max_le ?_ nγ)
      rw [pn_mul, show 3 * ν = 2 * ν + ν by ring, pow_add]
      exact mul_le_mul nα hT₃ (pn_nonneg _) (pow_nonneg rho_pos.le _)
    have hy3big : (5 : ℚ) ^ (3 * ν) ≤ padicNorm 5 y₃ := by
      rw [pn_div, padicNorm.one] at nS
      have hpos : 0 < padicNorm 5 y₃ := by
        rcases (pn_nonneg y₃).lt_or_eq with h | h
        · exact h
        · exact absurd (pn_eq_zero.mp h.symm) hy₃0
      rw [one_div, inv_le_comm₀ hpos (pow_pos rho_pos _)] at nS
      calc (5 : ℚ) ^ (3 * ν) = (ρ ^ (3 * ν))⁻¹ := by
            rw [inv_pow, inv_inv]
        _ ≤ padicNorm 5 y₃ := nS
    by_contra hlt
    push Not at hlt
    have h1 : padicNorm 5 (x₃ ^ 3 - 2) < (5 : ℚ) ^ (6 * ν) := by
      refine lt_of_le_of_lt (padicNorm.sub (p := 5)) (max_lt ?_ ?_)
      · rw [pn_pow, show 6 * ν = 2 * ν * 3 by ring, pow_mul]
        exact pow_lt_pow_left₀ hlt (pn_nonneg _) (by norm_num)
      · rw [pn_two]; exact one_lt_pow₀ (by norm_num) (by omega)
    have h2 : (5 : ℚ) ^ (6 * ν) ≤ padicNorm 5 (x₃ ^ 3 - 2) := by
      rw [← h₃, pn_pow, show 6 * ν = 3 * ν * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hy3big 2
    linarith
  · rw [hT]; exact nE.trans (rho_pow_le (by omega))

def InFiltration (ν : ℕ) : WQ.Point → Prop
  | .zero => True
  | .some x _ _ => (5 : ℚ) ^ (2 * ν) ≤ padicNorm 5 x

def formalParam : WQ.Point → ℚ
  | .zero => 0
  | .some x y _ => x / y

lemma InFiltration_zero (ν : ℕ) : InFiltration ν 0 := trivial

lemma formalParam_zero : formalParam 0 = 0 := rfl

lemma NearInfinity.norm_t_sq {ν : ℕ} (hν : 1 ≤ ν) {x y : ℚ} (h : NearInfinity ν x y) :
    padicNorm 5 (x / y) ^ 2 * padicNorm 5 x = 1 := by
  have hpos : 0 < padicNorm 5 x := lt_trans one_pos (h.one_lt hν)
  have hy2 := h.norm_y_sq hν
  have hy0 : padicNorm 5 y ≠ 0 := fun h0 => by
    rw [h0] at hy2; exact (pow_pos hpos 3).ne' (by rw [← hy2]; ring)
  rw [pn_div, div_pow, hy2]
  field_simp

theorem InFiltration_add {ν : ℕ} (hν : 1 ≤ ν) {P Q : WQ.Point} (hP : InFiltration ν P)
    (hQ : InFiltration ν Q) : InFiltration ν (P + Q) ∧
      padicNorm 5 (formalParam (P + Q) - formalParam P - formalParam Q) ≤ ρ ^ (5 * ν) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · show InFiltration ν (0 + Q) ∧
      padicNorm 5 (formalParam (0 + Q) - formalParam 0 - formalParam Q) ≤ ρ ^ (5 * ν)
    rw [zero_add, formalParam_zero, sub_zero, sub_self, padicNorm.zero]
    exact ⟨hQ, pow_nonneg rho_pos.le _⟩
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · show InFiltration ν (_ + 0) ∧
      padicNorm 5 (formalParam (_ + 0) - _ - formalParam 0) ≤ ρ ^ (5 * ν)
    rw [add_zero, formalParam_zero, sub_zero, sub_self, padicNorm.zero]
    exact ⟨hP, pow_nonneg rho_pos.le _⟩
  have e₁ := WQ_equation h₁.1
  have e₂ := WQ_equation h₂.1
  have S₁ : NearInfinity ν x₁ y₁ := ⟨e₁, hP⟩
  have S₂ : NearInfinity ν x₂ y₂ := ⟨e₂, hQ⟩
  have hy₁ := S₁.y_ne_zero hν
  by_cases hxy : x₁ = x₂ ∧ y₁ = WQ.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨trivial, ?_⟩
    have hy : y₁ = -y₂ := by rw [hxy.2, WQ_negY]
    show padicNorm 5 (0 - x₁ / y₁ - x₂ / y₂) ≤ _
    rw [hy, ← hxy.1, div_neg, sub_neg_eq_add, zero_add, sub_self, padicNorm.zero]
    exact pow_nonneg rho_pos.le _
  rw [Point.add_some hxy]
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = WQ.slope x₁ x₂ y₁ y₂ := ⟨_, rfl⟩
  have hℓ : (x₁ ≠ x₂ ∧ ℓ * (x₁ - x₂) = y₁ - y₂) ∨
      (x₁ = x₂ ∧ y₁ = y₂ ∧ ℓ * (2 * y₁) = 3 * x₁ ^ 2) := by
    by_cases hx : x₁ = x₂
    · right
      have hy : y₁ ≠ WQ.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
      have hy' : y₁ = y₂ := by
        have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by
          rw [← hx] at e₂; linear_combination e₁ - e₂
        rcases mul_eq_zero.mp h0 with h | h
        · linear_combination h
        · exact absurd (by rw [WQ_negY]; linear_combination h) hy
      refine ⟨hx, hy', ?_⟩
      have hden : y₁ - WQ.negY x₁ y₁ = 2 * y₁ := by rw [WQ_negY]; ring
      have hnum : 3 * x₁ ^ 2 + 2 * WQ.a₂ * x₁ + WQ.a₄ - WQ.a₁ * y₁ = 3 * x₁ ^ 2 := by simp
      rw [hℓdef, slope_of_Y_ne hx hy, hden, hnum,
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy₁)]
    · left
      refine ⟨hx, ?_⟩
      rw [hℓdef, slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  have hX : WQ.addX x₁ x₂ (WQ.slope x₁ x₂ y₁ y₂) = ℓ ^ 2 - x₁ - x₂ := by
    rw [← hℓdef]; simp [addX]
  have hY : WQ.addY x₁ x₂ y₁ (WQ.slope x₁ x₂ y₁ y₂) = -(ℓ * ((ℓ ^ 2 - x₁ - x₂) - x₁) + y₁) := by
    rw [← hℓdef]; simp only [addY, negY, negAddY, addX, WQ_a₁, WQ_a₂, WQ_a₃]; ring
  have h₃ := WQ_equation (nonsingular_add h₁ h₂ hxy).1
  rw [hX, hY] at h₃
  obtain ⟨hS, hT⟩ := add_estimate hν S₁ S₂ hℓ h₃
  refine ⟨?_, ?_⟩
  · show (5 : ℚ) ^ (2 * ν) ≤ padicNorm 5 (WQ.addX x₁ x₂ (WQ.slope x₁ x₂ y₁ y₂))
    rw [hX]; exact hS.big
  · show padicNorm 5 (WQ.addX x₁ x₂ (WQ.slope x₁ x₂ y₁ y₂) /
      WQ.addY x₁ x₂ y₁ (WQ.slope x₁ x₂ y₁ y₂) - x₁ / y₁ - x₂ / y₂) ≤ _
    rw [hX, hY]; exact hT

lemma InFiltration_nsmul {μ : ℕ} (hμ : 1 ≤ μ) {Q : WQ.Point} (hQ : InFiltration μ Q) (j : ℕ) :
    InFiltration μ (j • Q) ∧
      padicNorm 5 (formalParam (j • Q) - j * formalParam Q) ≤ ρ ^ (5 * μ) := by
  induction j with
  | zero =>
    rw [zero_nsmul, formalParam_zero, Nat.cast_zero, zero_mul, sub_zero, padicNorm.zero]
    exact ⟨InFiltration_zero μ, pow_nonneg rho_pos.le _⟩
  | succ j ih =>
    rw [succ_nsmul]
    obtain ⟨h1, h2⟩ := InFiltration_add hμ ih.1 hQ
    refine ⟨h1, ?_⟩
    have e : formalParam (j • Q + Q) - ((j + 1 : ℕ) : ℚ) * formalParam Q =
        (formalParam (j • Q + Q) - formalParam (j • Q) - formalParam Q) +
          (formalParam (j • Q) - j * formalParam Q) := by
      push_cast; ring
    rw [e]
    exact (padicNorm.nonarchimedean (p := 5)).trans (max_le h2 ih.2)

lemma level_of_InFiltration {Q : WQ.Point} (hQ : InFiltration 1 Q) (hQ0 : Q ≠ 0) :
    ∃ μ : ℕ, 1 ≤ μ ∧ InFiltration μ Q ∧ padicNorm 5 (formalParam Q) = ρ ^ μ := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact absurd rfl hQ0
  have S : NearInfinity 1 x y := ⟨WQ_equation h.1, hQ⟩
  have hx0 := S.x_ne_zero le_rfl
  have hy0 := S.y_ne_zero le_rfl
  have ht0 : x / y ≠ 0 := div_ne_zero hx0 hy0
  have hnt := S.norm_t le_rfl
  rw [pow_one] at hnt
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = padicValRat 5 (x / y) := ⟨_, rfl⟩
  have heq : padicNorm 5 (x / y) = (5 : ℚ) ^ (-v) := by
    rw [padicNorm.eq_zpow_of_ne_zero ht0, ← hv]; norm_num
  have hv1 : 1 ≤ v := by
    rw [heq] at hnt
    have : (5 : ℚ) ^ (-v) ≤ (5 : ℚ) ^ (-(1 : ℤ)) := by rw [zpow_neg_one]; exact hnt
    have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 5)).mp this
    omega
  refine ⟨v.toNat, by omega, ?_, ?_⟩
  · have hsq := S.norm_t_sq le_rfl
    have hval : padicNorm 5 (x / y) = ρ ^ v.toNat := by
      rw [heq, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega)]
    show (5 : ℚ) ^ (2 * v.toNat) ≤ padicNorm 5 x
    rw [hval] at hsq
    have : padicNorm 5 x = (5 : ℚ) ^ (2 * v.toNat) := by
      rw [eq_inv_of_mul_eq_one_right hsq]
      rw [← pow_mul, inv_pow, inv_inv, mul_comm]
    exact this.ge
  · show padicNorm 5 (x / y) = ρ ^ v.toNat
    rw [heq, inv_pow, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega)]

lemma pn_eq_of_close {a b : ℚ} {r ε : ℚ} (ha : padicNorm 5 a = r) (hab : padicNorm 5 (b - a) ≤ ε)
    (hεr : ε < r) : padicNorm 5 b = r := by
  have : b = a + (b - a) := by ring
  rw [this, pn_add_of_lt (by rw [ha]; exact lt_of_le_of_lt hab hεr), ha]

lemma formalParam_nsmul_coprime {μ : ℕ} (hμ : 1 ≤ μ) {Q : WQ.Point} (hQ : InFiltration μ Q)
    (hQt : padicNorm 5 (formalParam Q) = ρ ^ μ) {m : ℕ} (hm : ¬ 5 ∣ m) :
    padicNorm 5 (formalParam (m • Q)) = ρ ^ μ := by
  have h1 := (InFiltration_nsmul hμ hQ m).2
  have h2 : padicNorm 5 ((m : ℚ) * formalParam Q) = ρ ^ μ := by rw [pn_mul, pn_nat hm, hQt, one_mul]
  exact pn_eq_of_close h2 h1 (rho_pow_lt (by omega))

lemma formalParam_five_nsmul {μ : ℕ} (hμ : 1 ≤ μ) {Q : WQ.Point} (hQ : InFiltration μ Q)
    (hQt : padicNorm 5 (formalParam Q) = ρ ^ μ) :
    InFiltration (μ + 1) (5 • Q) ∧ padicNorm 5 (formalParam (5 • Q)) = ρ ^ (μ + 1) := by
  obtain ⟨h1, h2⟩ := InFiltration_nsmul hμ hQ 5
  have h3 : padicNorm 5 (((5 : ℕ) : ℚ) * formalParam Q) = ρ ^ (μ + 1) := by
    rw [pn_mul, Nat.cast_ofNat, pn_five, hQt, pow_succ, mul_comm]
  have ht := pn_eq_of_close h3 h2 (rho_pow_lt (by omega))
  refine ⟨?_, ht⟩
  rcases h5 : 5 • Q with _ | ⟨x, y, h⟩
  · exfalso
    rw [h5, ← Point.zero_def, formalParam_zero, padicNorm.zero] at ht
    exact (pow_pos rho_pos _).ne' ht.symm
  · rw [h5] at h1 ht
    have S : NearInfinity μ x y := ⟨WQ_equation h.1, h1⟩
    have hsq := S.norm_t_sq hμ
    change padicNorm 5 (x / y) = ρ ^ (μ + 1) at ht
    rw [ht] at hsq
    show (5 : ℚ) ^ (2 * (μ + 1)) ≤ padicNorm 5 x
    have : padicNorm 5 x = (5 : ℚ) ^ (2 * (μ + 1)) := by
      rw [eq_inv_of_mul_eq_one_right hsq]
      rw [← pow_mul, inv_pow, inv_inv, mul_comm]
    exact this.ge

theorem nsmul_ne_zero_of_InFiltration {Q : WQ.Point} (hQ : InFiltration 1 Q) (hQ0 : Q ≠ 0)
    {k : ℕ} (hk : k ≠ 0) : k • Q ≠ 0 := by
  obtain ⟨μ, hμ, hQμ, hQt⟩ := level_of_InFiltration hQ hQ0
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk 5 (by norm_num)
  have key : ∀ e : ℕ, InFiltration (μ + e) ((5 ^ e) • Q) ∧
      padicNorm 5 (formalParam ((5 ^ e) • Q)) = ρ ^ (μ + e) := by
    intro e
    induction e with
    | zero =>
      simp only [pow_zero, one_smul, add_zero]
      exact ⟨hQμ, hQt⟩
    | succ e ih =>
      rw [pow_succ, mul_comm, ← smul_smul]
      have := formalParam_five_nsmul (by omega) ih.1 ih.2
      rwa [show μ + (e + 1) = μ + e + 1 by ring]
  obtain ⟨h1, h2⟩ := key e
  rw [mul_comm, ← smul_smul]
  intro h0
  have := formalParam_nsmul_coprime (by omega) h1 h2 hm
  rw [h0, formalParam_zero, padicNorm.zero] at this
  exact (pow_pos rho_pos _).ne' this.symm

lemma pQ_nonsingular : WQ.Nonsingular 3 5 := by
  rw [nonsingular_iff, equation_iff]
  refine ⟨by simp; norm_num, Or.inr (by simp; norm_num)⟩

def pQ : WQ.Point := .some 3 5 pQ_nonsingular

lemma two_pQ : InFiltration 1 (2 • pQ) ∧ 2 • pQ ≠ 0 := by
  have hy : (5 : ℚ) ≠ WQ.negY 3 5 := by rw [WQ_negY]; norm_num
  rw [two_nsmul, pQ, Point.add_self_of_Y_ne hy]
  refine ⟨?_, Point.some_ne_zero _⟩
  show (5 : ℚ) ^ (2 * 1) ≤ padicNorm 5 (WQ.addX 3 3 (WQ.slope 3 3 5 5))
  have hX : WQ.addX 3 3 (WQ.slope 3 3 5 5) = 129 / 100 := by
    rw [slope_of_Y_ne rfl hy, WQ_negY]
    simp [addX]
    norm_num
  rw [hX, pn_div]
  have h129 : padicNorm 5 (129 : ℚ) = 1 := by exact_mod_cast pn_nat (n := 129) (by norm_num)
  have h4 : padicNorm 5 (4 : ℚ) = 1 := by exact_mod_cast pn_nat (n := 4) (by norm_num)
  have h100 : padicNorm 5 (100 : ℚ) = ρ ^ 2 := by
    rw [show (100 : ℚ) = 4 * 5 * 5 by norm_num, pn_mul, pn_mul, pn_five, h4]; ring
  rw [h129, h100]
  norm_num

theorem pQ_nsmul_ne_zero {k : ℕ} (hk : 1 ≤ k) : k • pQ ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := two_pQ
  apply nsmul_ne_zero_of_InFiltration h1 h2 (k := k) (by omega)
  rw [smul_comm, h, nsmul_zero]

theorem nsmul_ne_zero_of_baseChange (W' : WeierstrassCurve.Affine ℂ) (hW : WQ₀⁄ℂ = W')
    (h : W'.Nonsingular 3 5) {k : ℕ} (hk : 1 ≤ k) :
    k • (Point.some 3 5 h : W'.Point) ≠ 0 := by
  subst hW
  intro h0
  have hmap : Point.map (W' := WQ₀) (Algebra.ofId ℚ ℂ) pQ = Point.some 3 5 h := by
    rw [pQ, Point.map_some, Point.some.injEq]
    exact ⟨map_ofNat _ 3, map_ofNat _ 5⟩
  rw [← hmap, ← map_nsmul] at h0
  exact pQ_nsmul_ne_zero hk
    (Point.map_injective (W' := WQ₀) (Algebra.ofId ℚ ℂ) (h0.trans (map_zero _).symm))

end Torsion

end

end B0078
