module

public import B0167.Graph.DirichletEigenvalue
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

def OneParticleProfile : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ w : Matrix (Fin n) (Fin n) ℝ, IsWeight w → IsConnectedWeight w →
    truncatedProfile w 1 * oneParticleConstant w ≤ 98304 ∧
      1 ≤ 10 ^ 21 * truncatedProfile w 1 * oneParticleConstant w

noncomputable section

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ}

theorem ent_uniform (h : Fin n → ℝ) :
    ent (fun _ : Fin n => (n : ℝ)⁻¹) h =
      (n : ℝ)⁻¹ * ∑ x, h x * log (h x) -
        ((n : ℝ)⁻¹ * ∑ x, h x) * log ((n : ℝ)⁻¹ * ∑ x, h x) := by
  unfold ent
  simp only [Finset.mul_sum]

theorem ent_uniform_sq (g : Fin n → ℝ) :
    ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) =
      (n : ℝ)⁻¹ * ∑ x, g x ^ 2 * log (g x ^ 2) -
        ((n : ℝ)⁻¹ * ∑ x, g x ^ 2) * log ((n : ℝ)⁻¹ * ∑ x, g x ^ 2) := by
  unfold ent
  simp only [Finset.mul_sum]

theorem sum_sq_mul_log_le {g : Fin n → ℝ} {U : Finset (Fin n)} (hU : ∀ x ∉ U, g x = 0)
    (hg : g ≠ 0) :
    (∑ x, g x ^ 2) * log ((∑ x, g x ^ 2) / U.card) ≤ ∑ x, g x ^ 2 * log (g x ^ 2) := by
  have hS : 0 < ∑ x, g x ^ 2 := sum_sq_pos hg
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hg
  have hx₀U : x₀ ∈ U := by
    by_contra h
    exact hx₀ (hU x₀ h)
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀U⟩
  have key : ∀ x, g x ^ 2 * log ((∑ x, g x ^ 2) / U.card) - g x ^ 2 * log (g x ^ 2) ≤
      (if x ∈ U then (∑ x, g x ^ 2) / U.card else 0) - g x ^ 2 := by
    intro x
    by_cases hx : g x = 0
    · have h0 : (0 : ℝ) ≤ if x ∈ U then (∑ x, g x ^ 2) / U.card else 0 := by
        split_ifs
        · positivity
        · exact le_rfl
      rw [hx]
      simpa using h0
    · have hxU : x ∈ U := by
        by_contra h
        exact hx (hU x h)
      have hg2 : 0 < g x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx))
      have hg2' : g x ^ 2 ≠ 0 := hg2.ne'
      have hUc' : (U.card : ℝ) ≠ 0 := hUc.ne'
      rw [ite_eq_left hxU]
      have hl := Real.log_le_sub_one_of_pos (div_pos (div_pos hS hUc) hg2)
      rw [Real.log_div (div_pos hS hUc).ne' hg2.ne'] at hl
      have hl' := mul_le_mul_of_nonneg_left hl hg2.le
      calc g x ^ 2 * log ((∑ x, g x ^ 2) / U.card) - g x ^ 2 * log (g x ^ 2)
          = g x ^ 2 * (log ((∑ x, g x ^ 2) / U.card) - log (g x ^ 2)) := by ring
        _ ≤ g x ^ 2 * (((∑ x, g x ^ 2) / U.card) / g x ^ 2 - 1) := hl'
        _ = (∑ x, g x ^ 2) / U.card - g x ^ 2 := by
            field_simp
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ univ) => key x
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul] at hsum
  have e : (U.card : ℝ) * ((∑ x, g x ^ 2) / U.card) = ∑ x, g x ^ 2 :=
    mul_div_cancel₀ _ hUc.ne'
  linarith

theorem mul_log_le_ent {g : Fin n → ℝ} {U : Finset (Fin n)} (hU : ∀ x ∉ U, g x = 0)
    (hg : g ≠ 0) :
    (n : ℝ)⁻¹ * (∑ x, g x ^ 2) * log (n / U.card) ≤
      ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) := by
  have hS : 0 < ∑ x, g x ^ 2 := sum_sq_pos hg
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hg
  have hx₀U : x₀ ∈ U := by
    by_contra h
    exact hx₀ (hU x₀ h)
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀U⟩
  have hn : (0 : ℝ) < n := by
    have := x₀.pos
    exact_mod_cast this
  have h1 := mul_le_mul_of_nonneg_left (sum_sq_mul_log_le hU hg) (inv_nonneg.2 hn.le)
  rw [ent_uniform_sq]
  have hn' : (n : ℝ) ≠ 0 := hn.ne'
  have hS' : ∑ x, g x ^ 2 ≠ 0 := hS.ne'
  have hUc' : (U.card : ℝ) ≠ 0 := hUc.ne'
  have hlog : log (n / U.card) =
      log ((∑ x, g x ^ 2) / U.card) - log ((n : ℝ)⁻¹ * ∑ x, g x ^ 2) := by
    rw [← Real.log_div (div_pos hS hUc).ne' (mul_pos (inv_pos.2 hn) hS).ne']
    congr 1
    field_simp
  rw [hlog]
  have e : (n : ℝ)⁻¹ * (∑ x, g x ^ 2) *
      (log ((∑ x, g x ^ 2) / U.card) - log ((n : ℝ)⁻¹ * ∑ x, g x ^ 2)) =
      (n : ℝ)⁻¹ * ((∑ x, g x ^ 2) * log ((∑ x, g x ^ 2) / U.card)) -
        ((n : ℝ)⁻¹ * ∑ x, g x ^ 2) * log ((n : ℝ)⁻¹ * ∑ x, g x ^ 2) := by ring
  rw [e]
  exact sub_le_sub_right h1 _

theorem sum_sq_sub_eq (g : Fin n → ℝ) (c : ℝ) :
    ∑ x, (g x - c) ^ 2 = ∑ x, g x ^ 2 - 2 * c * ∑ x, g x + n * c ^ 2 := by
  have h : ∀ x, (g x - c) ^ 2 = g x ^ 2 - 2 * c * g x + c ^ 2 := fun x => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_sq_sub_le_two_mul {g : Fin n → ℝ} (hn : 0 < n) (hg : ∀ x, 0 ≤ g x) {A : ℝ}
    (hA : 0 ≤ A) (hA2 : (n : ℝ) * A ^ 2 = ∑ x, g x ^ 2) (c : ℝ) :
    ∑ x, (g x - A) ^ 2 ≤ 2 * ∑ x, (g x - c) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT : 0 ≤ ∑ x, g x := Finset.sum_nonneg fun x _ => hg x
  have hCS : (∑ x, g x) ^ 2 ≤ n * ∑ x, g x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := g)
    simpa using this
  have hTA : ∑ x, g x ≤ n * A := by
    refine (sq_le_sq₀ hT (mul_nonneg hn'.le hA)).1 ?_
    calc (∑ x, g x) ^ 2 ≤ n * ∑ x, g x ^ 2 := hCS
      _ = (n * A) ^ 2 := by rw [← hA2]; ring
  rw [sum_sq_sub_eq, sum_sq_sub_eq, ← hA2]
  have hX : 0 ≤ (n : ℝ) * (2 * A * ∑ x, g x - 4 * c * ∑ x, g x + 2 * n * c ^ 2) := by
    nlinarith [sq_nonneg ((n : ℝ) * c - ∑ x, g x), mul_nonneg hT (sub_nonneg.2 hTA)]
  have hX' : 0 ≤ 2 * A * ∑ x, g x - 4 * c * ∑ x, g x + 2 * n * c ^ 2 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hX) hn'
  nlinarith

theorem exists_median (hn : 0 < n) (g : Fin n → ℝ) :
    ∃ c, 2 * (univ.filter fun x => c < g x).card ≤ n ∧
      2 * (univ.filter fun x => g x < c).card ≤ n := by
  let S := univ.filter fun x => 2 * (univ.filter fun y => g y < g x).card ≤ n
  have hS : S.Nonempty := by
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image univ g ⟨⟨0, hn⟩, mem_univ _⟩
    refine ⟨x₀, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : (univ.filter fun y => g y < g x₀) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y _ => not_lt.2 (hx₀ y (mem_univ y))
    rw [this, Finset.card_empty]
    omega
  obtain ⟨x₁, hx₁S, hx₁⟩ := Finset.exists_max_image S g hS
  refine ⟨g x₁, ?_, (mem_filter.1 hx₁S).2⟩
  by_contra hcon
  push Not at hcon
  have hTle := Finset.card_le_univ (univ.filter fun x => g x₁ < g x)
  rw [Fintype.card_fin] at hTle
  have hT : (univ.filter fun x => g x₁ < g x).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x₂, hx₂T, hx₂⟩ := Finset.exists_min_image _ g hT
  have hlt : (univ.filter fun y => g y < g x₂) ⊆ (univ.filter fun x => g x₁ < g x)ᶜ := by
    intro y hy
    rw [Finset.mem_compl]
    intro hyT
    have h1 := hx₂ y hyT
    have h2 := (mem_filter.1 hy).2
    linarith
  have hcard := Finset.card_le_card hlt
  rw [Finset.card_compl, Fintype.card_fin] at hcard
  have hx₂S : x₂ ∈ S := mem_filter.2 ⟨mem_univ _, by omega⟩
  have h1 := hx₁ x₂ hx₂S
  have h2 : g x₁ < g x₂ := (mem_filter.1 hx₂T).2
  linarith

theorem sq_pos_part_add_sq_neg_part (s t c : ℝ) :
    (max (s - c) 0 - max (t - c) 0) ^ 2 + (max (c - s) 0 - max (c - t) 0) ^ 2 ≤ (s - t) ^ 2 := by
  simp only [max_def]
  split_ifs <;> nlinarith

theorem sq_sub_eq_pos_part_add_neg_part (s c : ℝ) :
    (s - c) ^ 2 = max (s - c) 0 ^ 2 + max (c - s) 0 ^ 2 := by
  simp only [max_def]
  split_ifs <;> nlinarith

theorem log_two_mul_sum_sq_le (hw : IsWeight w) (hc : IsConnectedWeight w) {h : Fin n → ℝ}
    (hcard : 2 * (univ.filter fun x => h x ≠ 0).card ≤ n) :
    log 2 * ∑ x, h x ^ 2 ≤ truncatedProfile w 1 * edgeEnergy w h := by
  have hU : ∀ x ∉ univ.filter (fun x => h x ≠ 0), h x = 0 := fun x hx => by
    simpa using hx
  rcases Nat.eq_zero_or_pos (univ.filter fun x => h x ≠ 0).card with h0 | h1
  · have hz : h = 0 := funext fun x => hU x (by
      rw [Finset.card_eq_zero] at h0
      rw [h0]
      exact Finset.notMem_empty x)
    rw [hz]
    simp [edgeEnergy_zero]
  have key := log_mul_sum_sq_le hw hc (by omega : 1 ≤ n) h1 hcard hU
  have hmax : max ((1 : ℕ) : ℝ) ((univ.filter fun x => h x ≠ 0).card : ℝ) =
      (univ.filter fun x => h x ≠ 0).card := max_eq_right (by exact_mod_cast h1)
  rw [hmax] at key
  have hpos : (0 : ℝ) < (univ.filter fun x => h x ≠ 0).card := by exact_mod_cast h1
  have hl : log 2 ≤ log (n / (univ.filter fun x => h x ≠ 0).card) := by
    refine Real.log_le_log two_pos ?_
    rw [le_div_iff₀ hpos]
    exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_right hl (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans key

theorem sum_range_clamp (b : ℕ → ℝ) (hb : Monotone b) (t : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (min (max t (b i)) (b (i + 1)) - b i) = min (max t (b 0)) (b N) - b 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : b 0 ≤ b N := hb (Nat.zero_le N)
    have h1 : b N ≤ b (N + 1) := hb (Nat.le_succ N)
    simp only [min_def, max_def]
    split_ifs <;> linarith

theorem clamp_sub_le (a b s t : ℝ) (hst : s ≤ t) :
    0 ≤ min (max t a) b - min (max s a) b ∧ min (max t a) b - min (max s a) b ≤ t - s := by
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem sum_sq_le_sq_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (hf i hi)

theorem sum_sq_clamp_sub_le (b : ℕ → ℝ) (hb : Monotone b) (s t : ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((min (max s (b i)) (b (i + 1)) - b i) -
      (min (max t (b i)) (b (i + 1)) - b i)) ^ 2 ≤ (s - t) ^ 2 := by
  wlog hst : t ≤ s generalizing s t
  · have := this t s (not_le.1 hst).le
    calc _ = ∑ i ∈ range N, ((min (max t (b i)) (b (i + 1)) - b i) -
          (min (max s (b i)) (b (i + 1)) - b i)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (t - s) ^ 2 := this
      _ = (s - t) ^ 2 := by ring
  have hnn : ∀ i ∈ range N, 0 ≤ (min (max s (b i)) (b (i + 1)) - b i) -
      (min (max t (b i)) (b (i + 1)) - b i) := fun i _ => by
    have := (clamp_sub_le (b i) (b (i + 1)) t s hst).1
    linarith
  refine (sum_sq_le_sq_sum _ _ hnn).trans ?_
  rw [Finset.sum_sub_distrib, sum_range_clamp b hb, sum_range_clamp b hb]
  have := clamp_sub_le (b 0) (b N) t s hst
  exact (sq_le_sq₀ (by linarith) (by linarith)).2 (by linarith)

theorem sq_mul_log_le_of_le {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) (hx4 : x ≤ 4 * A) :
    x ^ 2 * log (x ^ 2 / A ^ 2) - x ^ 2 + A ^ 2 ≤ 25 * (x - A) ^ 2 := by
  have hA' : A ≠ 0 := hA.ne'
  rcases hx.eq_or_lt with h0 | hpos
  · rw [← h0]
    (norm_num; nlinarith [sq_nonneg A])
  · have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos hpos 2) (pow_pos hA 2))
    have h1 : x ^ 2 * log (x ^ 2 / A ^ 2) ≤ x ^ 2 * (x ^ 2 / A ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hl (sq_nonneg x)
    have h2 : x ^ 2 * (x ^ 2 / A ^ 2 - 1) - x ^ 2 + A ^ 2 = (x ^ 2 - A ^ 2) ^ 2 / A ^ 2 := by
      (field_simp; ring)
    have h3 : (x ^ 2 - A ^ 2) ^ 2 / A ^ 2 ≤ 25 * (x - A) ^ 2 := by
      rw [div_le_iff₀ (pow_pos hA 2)]
      have h4 : (x + A) ^ 2 ≤ 25 * A ^ 2 := by nlinarith
      calc (x ^ 2 - A ^ 2) ^ 2 = (x - A) ^ 2 * (x + A) ^ 2 := by ring
        _ ≤ (x - A) ^ 2 * (25 * A ^ 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = 25 * (x - A) ^ 2 * A ^ 2 := by ring
    linarith

theorem two_pow_add_three (i : ℕ) : (2 : ℝ) ^ (i + 3) = 4 * 2 ^ (i + 1) := by
  rw [show i + 3 = (i + 1) + 2 by ring, pow_add]
  norm_num
  ring

theorem sq_mul_log_le_of_lt {A x : ℝ} (hA : 0 < A) (i : ℕ) (hlo : 2 ^ (i + 2) * A < x)
    (hhi : x ≤ 2 ^ (i + 3) * A) :
    x ^ 2 * log (x ^ 2 / A ^ 2) - x ^ 2 + A ^ 2 ≤
      48 * (2 ^ (i + 1) * A) ^ 2 * (2 * ((i + 1 : ℕ) * log 2)) := by
  have h4 : (4 : ℝ) ≤ 2 ^ (i + 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (i + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hAx : 4 * A < x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4 hA.le) hlo
  have hx : 0 < x := by linarith
  have hxA : 1 ≤ x / A := by rw [one_le_div hA]; linarith
  have hl0 : 0 ≤ log (x / A) := Real.log_nonneg hxA
  have e : log (x ^ 2 / A ^ 2) = 2 * log (x / A) := by
    rw [← div_pow, Real.log_pow, Nat.cast_ofNat]
  have hl : log (x / A) ≤ (i + 3 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    refine Real.log_le_log (div_pos hx hA) ?_
    rw [div_le_iff₀ hA]
    exact hhi
  have hx2 : x ^ 2 ≤ 16 * (2 ^ (i + 1) * A) ^ 2 := by
    have : x ≤ 4 * (2 ^ (i + 1) * A) := by
      rw [two_pow_add_three] at hhi
      linarith
    nlinarith
  have hL : 0 < log 2 := Real.log_pos one_lt_two
  have hY : 0 ≤ (2 ^ (i + 1) * A) ^ 2 := sq_nonneg _
  have hcast : ((i + 3 : ℕ) : ℝ) ≤ 3 * ((i + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [e]
  calc x ^ 2 * (2 * log (x / A)) - x ^ 2 + A ^ 2 ≤ x ^ 2 * (2 * log (x / A)) := by
        nlinarith
    _ ≤ 16 * (2 ^ (i + 1) * A) ^ 2 * (2 * ((i + 3 : ℕ) * log 2)) := by
        apply mul_le_mul hx2 (by linarith) (by linarith) (by positivity)
    _ ≤ 16 * (2 ^ (i + 1) * A) ^ 2 * (2 * (3 * ((i + 1 : ℕ) : ℝ) * log 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = 48 * (2 ^ (i + 1) * A) ^ 2 * (2 * ((i + 1 : ℕ) * log 2)) := by ring

theorem card_mul_sq_le {g : Fin n → ℝ} (_hg : ∀ x, 0 ≤ g x) {A : ℝ} (hA : 0 < A)
    (hA2 : (n : ℝ) * A ^ 2 = ∑ x, g x ^ 2) (i : ℕ) :
    ((univ.filter fun x => 2 ^ (i + 1) * A < g x).card : ℝ) * ((2 : ℝ) ^ (i + 1)) ^ 2 ≤ n := by
  have h1 : ∑ x ∈ univ.filter (fun x => 2 ^ (i + 1) * A < g x), (2 ^ (i + 1) * A) ^ 2 ≤
      ∑ x ∈ univ.filter (fun x => 2 ^ (i + 1) * A < g x), g x ^ 2 :=
    Finset.sum_le_sum fun x hx =>
      pow_le_pow_left₀ (mul_pos (pow_pos two_pos _) hA).le (mem_filter.1 hx).2.le 2
  have h2 : ∑ x ∈ univ.filter (fun x => 2 ^ (i + 1) * A < g x), g x ^ 2 ≤ ∑ x, g x ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : ((univ.filter fun x => 2 ^ (i + 1) * A < g x).card : ℝ) * ((2 : ℝ) ^ (i + 1)) ^ 2 *
      A ^ 2 ≤ n * A ^ 2 := by
    rw [hA2]
    calc _ = ((univ.filter fun x => 2 ^ (i + 1) * A < g x).card : ℝ) *
          (2 ^ (i + 1) * A) ^ 2 := by ring
      _ ≤ _ := h1.trans h2
  exact le_of_mul_le_mul_right h3 (pow_pos hA 2)

theorem ent_sq_le (hn : 2 ≤ n) (hw : IsWeight w) (hc : IsConnectedWeight w) {g : Fin n → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) ≤
      148 * truncatedProfile w 1 * (edgeEnergy w g / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR : 0 ≤ truncatedProfile w 1 := truncatedProfile_nonneg hw hc (by omega) hn
  have hD := edgeEnergy_nonneg hw.2.2 g
  rcases (Finset.sum_nonneg fun x (_ : x ∈ univ) => sq_nonneg (g x)).eq_or_lt with hQ0 | hQpos
  · have hg0 : ∀ x, g x = 0 := fun x => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (g x)).1 hQ0.symm x
        (mem_univ x)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have h0 : ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) = 0 := by
      rw [ent_uniform_sq]
      simp [hg0]
    rw [h0]
    exact mul_nonneg (mul_nonneg (by norm_num) hR) (div_nonneg hD hn0.le)
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  set A := √((∑ x, g x ^ 2) / n) with hAdef
  have hA : 0 < A := Real.sqrt_pos.2 (div_pos hQpos hn0)
  have hA2 : (n : ℝ) * A ^ 2 = ∑ x, g x ^ 2 := by
    rw [hAdef, Real.sq_sqrt (div_nonneg hQpos.le hn0.le)]
    exact mul_div_cancel₀ _ hn0'
  have hsplit : ∀ x, g x ^ 2 * log (g x ^ 2 / A ^ 2) =
      g x ^ 2 * log (g x ^ 2) - g x ^ 2 * log (A ^ 2) := fun x => by
    by_cases hx : g x = 0
    · simp [hx]
    · rw [Real.log_div (pow_ne_zero 2 hx) (pow_pos hA 2).ne']
      ring
  have hent : ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) =
      (n : ℝ)⁻¹ * ∑ x, (g x ^ 2 * log (g x ^ 2 / A ^ 2) - g x ^ 2 + A ^ 2) := by
    simp only [hsplit]
    rw [ent_uniform_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← hA2, inv_mul_cancel_left₀ hn0']
    (field_simp; ring)
  obtain ⟨c, hc1, hc2⟩ := exists_median (by omega) g
  let b : ℕ → ℝ := fun i => 2 ^ (i + 1) * A
  have hb : Monotone b := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hA.le
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((∑ x, g x) / A) (one_lt_two : (1 : ℝ) < 2)
  let h : ℕ → Fin n → ℝ := fun i x => min (max (g x) (b i)) (b (i + 1)) - b i
  let U : ℕ → Finset (Fin n) := fun i => univ.filter fun x => b i < g x
  let l : ℕ → ℝ := fun i => log (n / (U i).card)
  have hl0 : ∀ i, 0 ≤ l i := fun i => by
    rcases Nat.eq_zero_or_pos (U i).card with h0 | h1
    · simp [l, h0]
    · refine Real.log_nonneg ?_
      rw [one_le_div (by exact_mod_cast h1)]
      have := Finset.card_le_univ (U i)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
  have hcardU : ∀ i, ((U i).card : ℝ) * ((2 : ℝ) ^ (i + 1)) ^ 2 ≤ n := fun i =>
    card_mul_sq_le hg hA hA2 i
  have hpt : ∀ x, g x ^ 2 * log (g x ^ 2 / A ^ 2) - g x ^ 2 + A ^ 2 ≤
      25 * (g x - A) ^ 2 + 48 * ∑ i ∈ range (N + 1), h i x ^ 2 * l i := by
    intro x
    have hsum0 : 0 ≤ ∑ i ∈ range (N + 1), h i x ^ 2 * l i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hl0 i)
    by_cases hx4 : g x ≤ 4 * A
    · have := sq_mul_log_le_of_le hA (hg x) hx4
      linarith
    push Not at hx4
    have hP : ∃ i : ℕ, g x ≤ 2 ^ (i + 3) * A := by
      refine ⟨N, ?_⟩
      have h1 : g x ≤ ∑ y, g y := Finset.single_le_sum (fun y _ => hg y) (mem_univ x)
      have h2 : ∑ y, g y < 2 ^ N * A := by
        rw [div_lt_iff₀ hA] at hN
        exact hN
      have h3 : (2 : ℝ) ^ N ≤ 2 ^ (N + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    let i₀ := Nat.find hP
    have hhi : g x ≤ 2 ^ (i₀ + 3) * A := Nat.find_spec hP
    have hlo : 2 ^ (i₀ + 2) * A < g x := by
      rcases Nat.eq_zero_or_pos i₀ with h0 | h0
      · rw [h0]
        norm_num
        linarith
      · have := Nat.find_min hP (show i₀ - 1 < i₀ by omega)
        push Not at this
        rw [show i₀ - 1 + 3 = i₀ + 2 by omega] at this
        exact this
    have hi₀N : i₀ ∈ range (N + 1) := by
      have h1 : i₀ ≤ N := Nat.find_min' hP (by
        have h1 : g x ≤ ∑ y, g y := Finset.single_le_sum (fun y _ => hg y) (mem_univ x)
        have h2 : ∑ y, g y < 2 ^ N * A := by
          rw [div_lt_iff₀ hA] at hN
          exact hN
        have h3 : (2 : ℝ) ^ N ≤ 2 ^ (N + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith)
      rw [Finset.mem_range]
      omega
    have hbi : b (i₀ + 1) ≤ g x := by
      show 2 ^ (i₀ + 1 + 1) * A ≤ g x
      rw [show i₀ + 1 + 1 = i₀ + 2 by omega]
      exact hlo.le
    have hhx : h i₀ x = 2 ^ (i₀ + 1) * A := by
      show min (max (g x) (b i₀)) (b (i₀ + 1)) - b i₀ = 2 ^ (i₀ + 1) * A
      rw [max_eq_left ((hb (Nat.le_succ i₀)).trans hbi), min_eq_right hbi]
      show 2 ^ (i₀ + 1 + 1) * A - 2 ^ (i₀ + 1) * A = 2 ^ (i₀ + 1) * A
      ring
    have hxU : x ∈ U i₀ := mem_filter.2 ⟨mem_univ _, lt_of_lt_of_le (by
      show 2 ^ (i₀ + 1) * A < 2 ^ (i₀ + 1 + 1) * A
      exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) hA) hbi⟩
    have hUpos : (0 : ℝ) < (U i₀).card := by exact_mod_cast Finset.card_pos.2 ⟨x, hxU⟩
    have hli : 2 * ((i₀ + 1 : ℕ) * log 2) ≤ l i₀ := by
      have e1 : 2 * ((i₀ + 1 : ℕ) * log 2) = log (((2 : ℝ) ^ (i₀ + 1)) ^ 2) := by
        rw [Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [e1]
      refine Real.log_le_log (by positivity) ?_
      rw [le_div_iff₀ hUpos, mul_comm]
      exact hcardU i₀
    have hterm := sq_mul_log_le_of_lt hA i₀ hlo hhi
    have hsingle : h i₀ x ^ 2 * l i₀ ≤ ∑ i ∈ range (N + 1), h i x ^ 2 * l i :=
      Finset.single_le_sum (f := fun i => h i x ^ 2 * l i)
        (fun i _ => mul_nonneg (sq_nonneg _) (hl0 i)) hi₀N
    have hmain : 48 * (2 ^ (i₀ + 1) * A) ^ 2 * (2 * ((i₀ + 1 : ℕ) * log 2)) ≤
        48 * (h i₀ x ^ 2 * l i₀) := by
      rw [hhx]
      nlinarith [sq_nonneg (2 ^ (i₀ + 1) * A)]
    nlinarith [sq_nonneg (g x - A)]
  have hlevel : ∀ i, l i * ∑ x, h i x ^ 2 ≤ truncatedProfile w 1 * edgeEnergy w (h i) := by
    intro i
    have hsupp : ∀ x ∉ U i, h i x = 0 := fun x hx => by
      have hx' : g x ≤ b i := by
        simp only [U, mem_filter, mem_univ, true_and, not_lt] at hx
        exact hx
      show min (max (g x) (b i)) (b (i + 1)) - b i = 0
      rw [max_eq_right hx', min_eq_left (hb (Nat.le_succ i)), sub_self]
    rcases Nat.eq_zero_or_pos (U i).card with h0 | h1
    · have hz : h i = 0 := funext fun x => hsupp x (by
        rw [Finset.card_eq_zero] at h0
        rw [h0]
        exact Finset.notMem_empty x)
      rw [hz]
      simp [edgeEnergy_zero]
    · have h2 : 2 * (U i).card ≤ n := by
        have h4 : (4 : ℝ) ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := by
          calc (4 : ℝ) = (2 ^ 1) ^ 2 := by norm_num
            _ ≤ ((2 : ℝ) ^ (i + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num)
                (pow_le_pow_right₀ (by norm_num) (by omega)) 2
        have := hcardU i
        have h5 : (2 : ℝ) * (U i).card ≤ n := by
          nlinarith [(Nat.cast_nonneg (U i).card : (0 : ℝ) ≤ _)]
        exact_mod_cast h5
      have key := log_mul_sum_sq_le hw hc (by omega : 1 ≤ n) h1 h2 hsupp
      have hmax : max ((1 : ℕ) : ℝ) ((U i).card : ℝ) = (U i).card :=
        max_eq_right (by exact_mod_cast h1)
      rw [hmax] at key
      exact key
  have hhigh : ∑ x, ∑ i ∈ range (N + 1), h i x ^ 2 * l i ≤
      truncatedProfile w 1 * edgeEnergy w g := by
    rw [Finset.sum_comm]
    calc ∑ i ∈ range (N + 1), ∑ x, h i x ^ 2 * l i
        = ∑ i ∈ range (N + 1), l i * ∑ x, h i x ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ i ∈ range (N + 1), truncatedProfile w 1 * edgeEnergy w (h i) :=
          Finset.sum_le_sum fun i _ => hlevel i
      _ = truncatedProfile w 1 * ∑ i ∈ range (N + 1), edgeEnergy w (h i) := by
          rw [Finset.mul_sum]
      _ ≤ truncatedProfile w 1 * edgeEnergy w g := by
          refine mul_le_mul_of_nonneg_left ?_ hR
          exact sum_edgeEnergy_le hw.2.2 _ h g fun x y =>
            sum_sq_clamp_sub_le b hb (g x) (g y) (N + 1)
  let gp : Fin n → ℝ := fun x => max (g x - c) 0
  let gm : Fin n → ℝ := fun x => max (c - g x) 0
  have hgp : log 2 * ∑ x, gp x ^ 2 ≤ truncatedProfile w 1 * edgeEnergy w gp := by
    refine log_two_mul_sum_sq_le hw hc (le_trans ?_ hc1)
    refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, gp] at hx ⊢
    by_contra hcx
    push Not at hcx
    exact hx (max_eq_right (by linarith))
  have hgm : log 2 * ∑ x, gm x ^ 2 ≤ truncatedProfile w 1 * edgeEnergy w gm := by
    refine log_two_mul_sum_sq_le hw hc (le_trans ?_ hc2)
    refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and, gm] at hx ⊢
    by_contra hcx
    push Not at hcx
    exact hx (max_eq_right (by linarith))
  have hpm : edgeEnergy w gp + edgeEnergy w gm ≤ edgeEnergy w g := by
    have := sum_edgeEnergy_le hw.2.2 (univ : Finset Bool)
      (fun s => cond s gp gm) g fun x y => by
        rw [Fintype.sum_bool]
        exact sq_pos_part_add_sq_neg_part (g x) (g y) c
    rw [Fintype.sum_bool] at this
    exact this
  have hcsum : ∑ x, (g x - c) ^ 2 = ∑ x, gp x ^ 2 + ∑ x, gm x ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => sq_sub_eq_pos_part_add_neg_part (g x) c
  have hlog2 : (1 : ℝ) / 2 < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlow : ∑ x, (g x - c) ^ 2 ≤ 2 * (truncatedProfile w 1 * edgeEnergy w g) := by
    have hs : 0 ≤ ∑ x, (g x - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : log 2 * ∑ x, (g x - c) ^ 2 ≤ truncatedProfile w 1 * edgeEnergy w g := by
      rw [hcsum, mul_add]
      have := mul_le_mul_of_nonneg_left hpm hR
      linarith
    nlinarith
  have hA' := sum_sq_sub_le_two_mul (by omega) hg hA.le hA2 c
  have htot : ∑ x, (g x ^ 2 * log (g x ^ 2 / A ^ 2) - g x ^ 2 + A ^ 2) ≤
      148 * (truncatedProfile w 1 * edgeEnergy w g) := by
    calc ∑ x, (g x ^ 2 * log (g x ^ 2 / A ^ 2) - g x ^ 2 + A ^ 2)
        ≤ ∑ x, (25 * (g x - A) ^ 2 + 48 * ∑ i ∈ range (N + 1), h i x ^ 2 * l i) :=
          Finset.sum_le_sum fun x _ => hpt x
      _ = 25 * ∑ x, (g x - A) ^ 2 + 48 * ∑ x, ∑ i ∈ range (N + 1), h i x ^ 2 * l i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 148 * (truncatedProfile w 1 * edgeEnergy w g) := by
          nlinarith
  rw [hent]
  calc (n : ℝ)⁻¹ * ∑ x, (g x ^ 2 * log (g x ^ 2 / A ^ 2) - g x ^ 2 + A ^ 2)
      ≤ (n : ℝ)⁻¹ * (148 * (truncatedProfile w 1 * edgeEnergy w g)) :=
        mul_le_mul_of_nonneg_left htot (inv_nonneg.2 hn0.le)
    _ = 148 * truncatedProfile w 1 * (edgeEnergy w g / n) := by
        rw [div_eq_mul_inv]
        ring

theorem oneParticleConstant_eq (w : Matrix (Fin n) (Fin n) ℝ) :
    oneParticleConstant w =
      sInf ((fun f => edgeEnergy w f / n / ent (fun _ : Fin n => (n : ℝ)⁻¹)
        (fun x => f x ^ 2)) '' {f | 0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2)}) :=
  rfl

theorem exists_ent_pos (hn : 2 ≤ n) :
    ∃ f : Fin n → ℝ, 0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2) := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let f : Fin n → ℝ := fun x => if x = x₀ then 1 else 0
  have hf : f ≠ 0 := fun h0 => by
    have := congrFun h0 x₀
    simp [f] at this
  have hU : ∀ x ∉ ({x₀} : Finset (Fin n)), f x = 0 := fun x hx => by
    simp only [Finset.mem_singleton] at hx
    simp [f, hx]
  refine ⟨f, lt_of_lt_of_le ?_ (mul_log_le_ent hU hf)⟩
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hS : 0 < ∑ x, f x ^ 2 := sum_sq_pos hf
  rw [Finset.card_singleton, Nat.cast_one, div_one]
  exact mul_pos (mul_pos (inv_pos.2 (by linarith)) hS) (Real.log_pos hn')

theorem oneParticleConstant_le (hn : 2 ≤ n) (hw : IsWeight w) {f : Fin n → ℝ}
    (hf : 0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2)) :
    oneParticleConstant w ≤
      edgeEnergy w f / n / ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [oneParticleConstant_eq]
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨f', hf', rfl⟩
  exact div_nonneg (div_nonneg (edgeEnergy_nonneg hw.2.2 f') hn0.le) (le_of_lt hf')

theorem le_oneParticleConstant (hn : 2 ≤ n) {c : ℝ}
    (h : ∀ f : Fin n → ℝ, 0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2) →
      c ≤ edgeEnergy w f / n / ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => f x ^ 2)) :
    c ≤ oneParticleConstant w := by
  rw [oneParticleConstant_eq]
  obtain ⟨f₀, hf₀⟩ := exists_ent_pos hn
  refine le_csInf ⟨_, ⟨f₀, hf₀, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

theorem oneParticleConstant_nonneg (hn : 2 ≤ n) (hw : IsWeight w) :
    0 ≤ oneParticleConstant w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact le_oneParticleConstant hn fun f hf =>
    div_nonneg (div_nonneg (edgeEnergy_nonneg hw.2.2 f) hn0.le) hf.le

theorem oneParticleConstant_mul_log_le (hn : 2 ≤ n) (hw : IsWeight w) {U : Finset (Fin n)}
    (h1 : 1 ≤ U.card) (h2 : 2 * U.card ≤ n) :
    oneParticleConstant w * log (n / U.card) ≤ dirichletEigenvalue w U := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  have hUc : (0 : ℝ) < U.card := by exact_mod_cast h1
  have hl : 0 < log (n / U.card) := by
    refine Real.log_pos ?_
    rw [one_lt_div hUc]
    have : (2 : ℝ) * U.card ≤ n := by exact_mod_cast h2
    linarith
  refine le_dirichletEigenvalue hx₀ fun g hg hU => ?_
  have hS := sum_sq_pos hg
  have hent := mul_log_le_ent hU hg
  have hc0 : 0 < (n : ℝ)⁻¹ * (∑ x, g x ^ 2) * log (n / U.card) :=
    mul_pos (mul_pos (inv_pos.2 hn0) hS) hl
  have hentpos : 0 < ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) :=
    lt_of_lt_of_le hc0 hent
  have hρ := oneParticleConstant_le hn hw hentpos
  have hD := edgeEnergy_nonneg hw.2.2 g
  have h3 : edgeEnergy w g / n / ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => g x ^ 2) ≤
      edgeEnergy w g / n / ((n : ℝ)⁻¹ * (∑ x, g x ^ 2) * log (n / U.card)) :=
    div_le_div_of_nonneg_left (div_nonneg hD hn0.le) hc0 hent
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hS' : ∑ x, g x ^ 2 ≠ 0 := hS.ne'
  have hl' : log (n / U.card) ≠ 0 := hl.ne'
  have h4 : edgeEnergy w g / n / ((n : ℝ)⁻¹ * (∑ x, g x ^ 2) * log (n / U.card)) =
      edgeEnergy w g / (∑ x, g x ^ 2) / log (n / U.card) := by
    field_simp
  have h5 := hρ.trans (h3.trans_eq h4)
  rw [le_div_iff₀ hl] at h5
  exact h5

theorem truncatedProfile_one_pos (hn : 2 ≤ n) (hw : IsWeight w) (hc : IsConnectedWeight w) :
    0 < truncatedProfile w 1 := by
  let x₀ : Fin n := ⟨0, by omega⟩
  have h1 : 1 ≤ ({x₀} : Finset (Fin n)).card := by simp only [Finset.card_singleton, le_refl]
  have h2 : 2 * ({x₀} : Finset (Fin n)).card ≤ n := by
    simp only [Finset.card_singleton]
    omega
  obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
  have hlam := dirichletEigenvalue_pos hw hc (mem_singleton_self x₀) hz
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hl : 0 < log ((n : ℝ) / max ((1 : ℕ) : ℝ) (({x₀} : Finset (Fin n)).card : ℝ)) := by
    rw [Finset.card_singleton, Nat.cast_one, max_self, div_one]
    exact Real.log_pos hn'
  exact lt_of_lt_of_le (div_pos hl hlam) (le_truncatedProfile w 1 h1 h2)

theorem truncatedProfile_mul_oneParticleConstant_le_one (hn : 2 ≤ n) (hw : IsWeight w)
    (hc : IsConnectedWeight w) : truncatedProfile w 1 * oneParticleConstant w ≤ 1 := by
  rcases (oneParticleConstant_nonneg hn hw).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    norm_num
  have hR : truncatedProfile w 1 ≤ 1 / oneParticleConstant w := by
    refine truncatedProfile_le w 1 hn fun U h1 h2 => ?_
    obtain ⟨z, hz⟩ := exists_notMem_of_two_mul_card_le h1 h2
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
    have hlam := dirichletEigenvalue_pos hw hc hx₀ hz
    have hmax : max ((1 : ℕ) : ℝ) (U.card : ℝ) = U.card := max_eq_right (by exact_mod_cast h1)
    rw [hmax, div_le_div_iff₀ hlam hpos, one_mul]
    rw [mul_comm]
    exact oneParticleConstant_mul_log_le hn hw h1 h2
  calc truncatedProfile w 1 * oneParticleConstant w
      ≤ 1 / oneParticleConstant w * oneParticleConstant w :=
        mul_le_mul_of_nonneg_right hR hpos.le
    _ = 1 := one_div_mul_cancel hpos.ne'

theorem one_le_mul_truncatedProfile_mul_oneParticleConstant (hn : 2 ≤ n) (hw : IsWeight w)
    (hc : IsConnectedWeight w) : 1 ≤ 148 * truncatedProfile w 1 * oneParticleConstant w := by
  have hR := truncatedProfile_one_pos hn hw hc
  have h : 1 / (148 * truncatedProfile w 1) ≤ oneParticleConstant w := by
    refine le_oneParticleConstant hn fun f hf => ?_
    have e : (fun x => f x ^ 2) = fun x => |f x| ^ 2 := funext fun x => (sq_abs _).symm
    have h1 := ent_sq_le hn hw hc (g := fun x => |f x|) fun x => abs_nonneg _
    have h2 := edgeEnergy_abs_le hw.2.2 f
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [le_div_iff₀ hf, one_div, inv_mul_le_iff₀ (mul_pos (by norm_num) hR)]
    rw [e]
    calc ent (fun _ : Fin n => (n : ℝ)⁻¹) (fun x => |f x| ^ 2)
        ≤ 148 * truncatedProfile w 1 * (edgeEnergy w (fun x => |f x|) / n) := h1
      _ ≤ 148 * truncatedProfile w 1 * (edgeEnergy w f / n) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_pos (by norm_num) hR).le
          exact div_le_div_of_nonneg_right h2 hn0.le
  rw [div_le_iff₀ (mul_pos (by norm_num) hR)] at h
  calc (1 : ℝ) ≤ oneParticleConstant w * (148 * truncatedProfile w 1) := h
    _ = 148 * truncatedProfile w 1 * oneParticleConstant w := by ring

theorem one_particle_profile : OneParticleProfile := by
  intro n hn w hw hc
  have h1 := truncatedProfile_mul_oneParticleConstant_le_one hn hw hc
  have h2 := one_le_mul_truncatedProfile_mul_oneParticleConstant hn hw hc
  have hR := (truncatedProfile_one_pos hn hw hc).le
  have hρ := oneParticleConstant_nonneg hn hw
  refine ⟨by linarith, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hR) hρ

end

end B0167
