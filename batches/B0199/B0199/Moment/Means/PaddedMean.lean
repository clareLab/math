module

public import B0198.Sums.Cubes
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open Filter Topology B0198.Sums
open scoped BigOperators

theorem root_le_of_pow_le {m B : ℝ} {n : ℕ} (hm : 0 ≤ m) (hn : n ≠ 0) (h : m ^ n ≤ B) :
    m ≤ B ^ (n⁻¹ : ℝ) :=
  calc m = (m ^ n) ^ (n⁻¹ : ℝ) := (Real.pow_rpow_inv_natCast hm hn).symm
    _ ≤ B ^ (n⁻¹ : ℝ) := Real.rpow_le_rpow (pow_nonneg hm n) h (by positivity)

theorem coloured_mean_root {k : ℕ} {m N T c K : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hc : 0 ≤ c) (h₁ : m ^ (2 ^ (k + 2)) ≤ N ^ 3 * (T + c)) (h₂ : T ^ (2 ^ k) ≤ K) :
    m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
      (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := by
  have hR : (2 ^ (k + 2) : ℕ) ≠ 0 := by positivity
  have hS : (2 ^ k : ℕ) ≠ 0 := by positivity
  have hRr : (((2 ^ (k + 2) : ℕ) : ℝ))⁻¹ = ((2 : ℝ) ^ (k + 2))⁻¹ := by push_cast; rfl
  have hSr : (((2 ^ k : ℕ) : ℝ))⁻¹ = ((2 : ℝ) ^ k)⁻¹ := by push_cast; rfl
  have step₁ := root_le_of_pow_le hm hR h₁
  rw [hRr, Real.mul_rpow (by positivity) (add_nonneg hT hc)] at step₁
  have hN3 : (N ^ 3) ^ ((2 : ℝ) ^ (k + 2))⁻¹ = N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) := by
    rw [Real.rpow_mul hN]
    norm_cast
  rw [hN3] at step₁
  have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 2))⁻¹ := by positivity
  have hp1 : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have step₂ := Real.rpow_add_le_add_rpow hT hc hp0 hp1
  have hTK : T ≤ K ^ ((2 : ℝ) ^ k)⁻¹ := by
    have := root_le_of_pow_le hT hS h₂
    rwa [hSr] at this
  have hK : 0 ≤ K := (pow_nonneg hT _).trans h₂
  have step₃ : T ^ ((2 : ℝ) ^ (k + 2))⁻¹ ≤ K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) := by
    calc T ^ ((2 : ℝ) ^ (k + 2))⁻¹ ≤ (K ^ ((2 : ℝ) ^ k)⁻¹) ^ ((2 : ℝ) ^ (k + 2))⁻¹ :=
          Real.rpow_le_rpow hT hTK hp0
      _ = K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) := by
          rw [← Real.rpow_mul hK, ← mul_inv, ← pow_add]
          congr 3
          ring
  calc m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) * (T + c) ^ ((2 : ℝ) ^ (k + 2))⁻¹ := step₁
    _ ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
        (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := by
      exact mul_le_mul_of_nonneg_left (step₂.trans (add_le_add step₃ le_rfl))
        (Real.rpow_nonneg hN _)

theorem rpow_inv_le_of_decay {x A E r s : ℝ} (hx : 0 ≤ x) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hr : 1 ≤ r) (hrs : r ≤ s) (h : x ≤ A * Real.exp (-E)) :
    x ^ r⁻¹ ≤ A * Real.exp (-E / s) := by
  have hr0 : 0 < r := by linarith
  have hp : (0 : ℝ) ≤ r⁻¹ := by positivity
  calc x ^ r⁻¹ ≤ (A * Real.exp (-E)) ^ r⁻¹ := Real.rpow_le_rpow hx h hp
    _ = A ^ r⁻¹ * Real.exp (-E / r) := by
      rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, div_eq_mul_inv]
    _ ≤ A * Real.exp (-E / s) := by
      apply mul_le_mul _ _ (Real.exp_pos _).le (by linarith)
      · calc A ^ r⁻¹ ≤ A ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hA (inv_le_one_of_one_le₀ hr)
          _ = A := Real.rpow_one A
      · apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hE hr0 hrs

theorem mean_decay {k : ℕ} {m N T c K A E B : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hc : 0 ≤ c) (hA : 1 ≤ A) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (h₁ : m ^ (2 ^ (k + 2)) ≤ N ^ 3 * (T + c)) (h₂ : T ^ (2 ^ k) ≤ K)
    (hK : K ≤ A * Real.exp (-E)) (hcA : c ≤ A * Real.exp (-E)) (hNB : N ≤ Real.exp B) :
    m ≤ 2 * A * Real.exp (3 * B) * Real.exp (-E / 2 ^ (2 * k + 2)) := by
  have hroot := coloured_mean_root hm hN hT hc h₁ h₂
  have hK0 : 0 ≤ K := (pow_nonneg hT _).trans h₂
  have hQ : (1 : ℝ) ≤ 2 ^ (2 * k + 2) := one_le_pow₀ (by norm_num)
  have hr : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ (by norm_num)
  have hrQ : (2 : ℝ) ^ (k + 2) ≤ 2 ^ (2 * k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have e₁ := rpow_inv_le_of_decay hK0 hA hE hQ le_rfl hK
  have e₂ := rpow_inv_le_of_decay hc hA hE hr hrQ hcA
  have e₃ : N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) ≤ Real.exp (3 * B) := by
    have hp : (0 : ℝ) ≤ 3 * ((2 : ℝ) ^ (k + 2))⁻¹ := by positivity
    calc N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) ≤ (Real.exp B) ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) :=
          Real.rpow_le_rpow hN hNB hp
      _ = Real.exp (B * (3 * ((2 : ℝ) ^ (k + 2))⁻¹)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (3 * B) := by
        apply Real.exp_le_exp.mpr
        have h3 : 3 * ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 3 := by
          have : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
          linarith
        nlinarith
  calc m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
        (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := hroot
    _ ≤ Real.exp (3 * B) * (A * Real.exp (-E / 2 ^ (2 * k + 2)) +
        A * Real.exp (-E / 2 ^ (2 * k + 2))) :=
      mul_le_mul e₃ (add_le_add e₁ e₂)
        (add_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hc _)) (Real.exp_pos _).le
    _ = 2 * A * Real.exp (3 * B) * Real.exp (-E / 2 ^ (2 * k + 2)) := by ring

theorem inverseSizeSum_nonneg (l : List Axis) : 0 ≤ inverseSizeSum l := by
  unfold inverseSizeSum
  exact List.sum_nonneg fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact inv_nonneg.mpr (Nat.cast_nonneg _)

theorem inverseSize_nonneg (A : Type) [Fintype A] : 0 ≤ inverseSize A :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem padded_mean_decay (l : List Axis) (A B C E : Type) [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (D : Points l → A → B → ℂ) (P : Points l → A → B → Prop)
    (c : Points l → Points l → A → C) (d : Points l → Points l → B → E)
    (H : Points l → Points l → A → B → ℂ)
    (u : Points l → Points l → A → B → A → ℂ)
    (v : Points l → Points l → A → B → B → ℂ)
    (K : Points l → Points l → Points l → ℝ)
    (hD : ∀ x a b, ‖D x a b‖ ≤ 1) (hP : ∀ x a b, ¬ P x a b → D x a b = 0)
    (hH : ∀ y x a b, ‖H y x a b‖ ≤ 1)
    (hu : ∀ y x r s a, ‖u y x r s a‖ ≤ 1) (hv : ∀ y x r s b, ‖v y x r s b‖ ≤ 1)
    (hclose : ∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b)
    (hbox : ∀ x y a r b s, apart l x y → a ≠ r → b ≠ s →
      c x y a = c x y r → d x y b = d x y s → boundary l P x y a r b s → P x a b →
      box (derivative l D x y) a r b s = u y x r s a * v y x r s b * H y x a b)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart l x y → apart l z y → apart l x z →
      majorant (derivative l (H y) x z) (K y x z))
    {α ε β : ℝ} (hα : 1 ≤ α) (hε : 0 ≤ ε) (hβ : 0 ≤ β)
    (hcard : (Fintype.card (C × E) : ℝ) ≤ Real.exp β)
    (hmean : (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum l ≤ α * Real.exp (-ε))
    (hsize : inverseSizeSum l + inverseSize A + inverseSize B ≤ α * Real.exp (-ε)) :
    ‖mean l D‖ ≤ 2 * α * Real.exp (3 * β) * Real.exp (-ε / 2 ^ (2 * l.length + 2)) := by
  obtain ⟨T, hT, h₁, h₂⟩ :=
    coloured_cubes l A B C E D P c d H u v K hD hP hH hu hv hclose hbox hK0 hK
  have hc0 : 0 ≤ inverseSizeSum l + inverseSize A + inverseSize B := by
    have := inverseSizeSum_nonneg l
    have := inverseSize_nonneg A
    have := inverseSize_nonneg B
    linarith
  exact mean_decay (norm_nonneg _) (Nat.cast_nonneg _) hT hc0 hα hε hβ
    (h₁.trans_eq (by ring)) h₂ hmean hsize hcard

theorem decay_le_of_gap {α β ε : ℝ} (t : ℕ) (hα : 0 < α)
    (h : Real.log (2 * α) + 3 * β ≤ ε / 2 ^ (2 * t + 3)) :
    2 * α * Real.exp (3 * β) * Real.exp (-ε / 2 ^ (2 * t + 2)) ≤
      Real.exp (-ε / 2 ^ (2 * t + 3)) := by
  have e : 2 * α * Real.exp (3 * β) * Real.exp (-ε / 2 ^ (2 * t + 2)) =
      Real.exp (Real.log (2 * α) + 3 * β + -ε / 2 ^ (2 * t + 2)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  have hrel : ε / 2 ^ (2 * t + 2) = 2 * (ε / 2 ^ (2 * t + 3)) := by
    rw [eq_comm, ← mul_div_assoc, show (2 : ℝ) ^ (2 * t + 3) = 2 * 2 ^ (2 * t + 2) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [e]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  linarith

theorem eventually_exp_gap (t n : ℕ) (C : ℝ) : ∀ᶠ H : ℝ in atTop,
    C * (1 + Real.log (Real.log H)) ^ n ≤
      Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) / 2 ^ (2 * t + 3) := by
  have hb : Tendsto (fun H : ℝ => Real.log (Real.log H)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hu : Tendsto (fun H : ℝ => Real.log (Real.log H) ^ (0.35 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hb
  have he := (Real.tendsto_exp_div_pow_atTop (3 * n)).comp hu
  filter_upwards [hb.eventually_ge_atTop 1,
    he.eventually_ge_atTop (2 ^ n * |C| * 2 ^ (2 * t + 3)), hu.eventually_ge_atTop 1]
    with H h1 h2 h3
  replace h1 : 1 ≤ Real.log (Real.log H) := h1
  replace h3 : 1 ≤ Real.log (Real.log H) ^ (0.35 : ℝ) := h3
  have h2': 2 ^ n * |C| * 2 ^ (2 * t + 3) ≤ Real.exp (Real.log (Real.log H) ^ (0.35 : ℝ)) /
      (Real.log (Real.log H) ^ (0.35 : ℝ)) ^ (3 * n) := h2
  generalize Real.log (Real.log H) = b at h1 h2' h3 ⊢
  generalize hu' : b ^ (0.35 : ℝ) = u at h2' h3 ⊢
  have hu0 : 0 < u ^ (3 * n) := pow_pos (by linarith) _
  have hbu : b ^ n ≤ u ^ (3 * n) := by
    have e1 : u ^ (3 * n) = b ^ ((0.35 : ℝ) * ((3 * n : ℕ) : ℝ)) := by
      rw [← hu', Real.rpow_mul (by linarith), Real.rpow_natCast]
    have e2 : b ^ n = b ^ ((n : ℕ) : ℝ) := (Real.rpow_natCast b n).symm
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_exponent_le h1
      (by push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hexp : 2 ^ n * |C| * 2 ^ (2 * t + 3) * u ^ (3 * n) ≤ Real.exp u := by
    rwa [le_div_iff₀ hu0] at h2'
  have h4 : C * (1 + b) ^ n ≤ 2 ^ n * |C| * u ^ (3 * n) := by
    have h5 : (1 + b) ^ n ≤ 2 ^ n * b ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) n
    calc C * (1 + b) ^ n ≤ |C| * (1 + b) ^ n :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (by linarith) n)
      _ ≤ |C| * (2 ^ n * b ^ n) := mul_le_mul_of_nonneg_left h5 (abs_nonneg C)
      _ ≤ |C| * (2 ^ n * u ^ (3 * n)) := by gcongr
      _ = 2 ^ n * |C| * u ^ (3 * n) := by ring
  rw [le_div_iff₀ (by positivity)]
  calc C * (1 + b) ^ n * 2 ^ (2 * t + 3) ≤ (2 ^ n * |C| * u ^ (3 * n)) * 2 ^ (2 * t + 3) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 2 ^ n * |C| * 2 ^ (2 * t + 3) * u ^ (3 * n) := by ring
    _ ≤ Real.exp u := hexp

end B0199.Moment.Means
