module

public import B0167.Exclusion.Selection
public import B0167.Graph.FlatTest
public import B0167.Entropy.Basic

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n s : ℕ}

theorem sum_mul_le_ent_add {Ω : Type} [Fintype Ω] {μ h G : Ω → ℝ} (hμ : IsLaw μ)
    (hh : ∀ ω, 0 ≤ h ω) (hZ : 0 < ∑ ω, μ ω * h ω) :
    ∑ ω, μ ω * h ω * G ω ≤ ent μ h + (∑ ω, μ ω * h ω) * log (∑ ω, μ ω * exp (G ω)) := by
  set Z := ∑ ω, μ ω * h ω with hZdef
  set ν : Ω → ℝ := fun ω => μ ω * h ω / Z with hν
  have hνlaw : IsLaw ν := by
    refine ⟨fun ω => div_nonneg (mul_nonneg (hμ.1 ω) (hh ω)) hZ.le, ?_⟩
    simp only [hν]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hpos : ∀ ω, 0 < ν ω → 0 < exp (G ω) ∧ 0 < μ ω := by
    intro ω hω
    refine ⟨exp_pos _, lt_of_le_of_ne (hμ.1 ω) fun h0 => ?_⟩
    simp only [hν, ← h0, zero_mul, zero_div] at hω
    exact lt_irrefl 0 hω
  have hG := sum_mul_log_le_relEntropy_add hνlaw hμ (fun ω => (exp_pos (G ω)).le) hpos
  simp only [Real.log_exp] at hG
  have hrel : relEntropy ν μ = ent μ h / Z := by
    unfold relEntropy ent
    rw [eq_div_iff hZ.ne', Finset.sum_mul, ← hZdef]
    have e : ∀ ω, ν ω * log (ν ω / μ ω) * Z = μ ω * (h ω * log (h ω)) - μ ω * h ω * log Z := by
      intro ω
      simp only [hν]
      rcases (hμ.1 ω).eq_or_lt with h0 | hμp
      · rw [← h0]
        ring
      rcases (hh ω).eq_or_lt with h1 | hhp
      · rw [← h1]
        ring
      have e1 : μ ω * h ω / Z / μ ω = h ω / Z := by
        field_simp
      rw [e1, Real.log_div hhp.ne' hZ.ne', mul_right_comm, div_mul_cancel₀ _ hZ.ne']
      ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hZdef]
  have hsum : ∑ ω, ν ω * G ω = (∑ ω, μ ω * h ω * G ω) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hν]
    ring
  rw [hrel, hsum] at hG
  have h2 := mul_le_mul_of_nonneg_right hG hZ.le
  rw [add_mul, div_mul_cancel₀ _ hZ.ne', div_mul_cancel₀ _ hZ.ne'] at h2
  linarith

theorem sq_sub_productTest_le (a : Fin s) {v : Fin n → ℝ} (hv : ∀ z, 0 < v z)
    (σ : Fin n → Fin s) {x y : Fin n} (hxy : x ≠ y) :
    (productTest a v σ - productTest a v (σ ∘ Equiv.swap x y)) ^ 2 ≤
      (v x - v y) ^ 2 * ((if σ x = a then productTest a v σ ^ 2 else 0) / v x ^ 2 +
        (if σ y = a then productTest a v σ ^ 2 else 0) / v y ^ 2) := by
  by_cases hx : σ x = a <;> by_cases hy : σ y = a
  · have e : productTest a v (σ ∘ Equiv.swap x y) = productTest a v σ :=
      productTest_comp_swap_of_iff a hv hxy ⟨fun _ => hy, fun _ => hx⟩
    rw [ite_eq_left hx, ite_eq_left hy, e, sub_self, zero_pow two_ne_zero]
    positivity
  · have e := productTest_comp_swap_of_mem a v hxy hx hy
    have h1 : productTest a v σ - productTest a v (σ ∘ Equiv.swap x y) =
        (v x - v y) * productTest a v σ / v x := by
      rw [eq_div_iff (hv x).ne']
      linear_combination (-1 : ℝ) * e
    rw [ite_eq_left hx, ite_eq_right hy, zero_div, add_zero, h1, div_pow, mul_pow, mul_div_assoc]
  · have e := productTest_comp_swap_of_mem a v (Ne.symm hxy) hy hx
    rw [Equiv.swap_comm] at e
    have h1 : productTest a v σ - productTest a v (σ ∘ Equiv.swap x y) =
        (v y - v x) * productTest a v σ / v y := by
      rw [eq_div_iff (hv y).ne']
      linear_combination (-1 : ℝ) * e
    rw [ite_eq_right hx, ite_eq_left hy, zero_div, zero_add, h1, div_pow, mul_pow, mul_div_assoc,
      show (v y - v x) ^ 2 = (v x - v y) ^ 2 by ring]
  · have e : productTest a v (σ ∘ Equiv.swap x y) = productTest a v σ :=
      productTest_comp_swap_of_iff a hv hxy ⟨fun h => absurd h hx, fun h => absurd h hy⟩
    rw [ite_eq_right hx, ite_eq_right hy, e, sub_self, zero_pow two_ne_zero]
    positivity

theorem selection_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hn : 0 < n) (a : Fin s) (hka : 2 * k a ≤ n)
    {u : Fin n → ℝ} (hu : ∀ z, 1 ≤ u z) (x : Fin n) :
    ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) ≤
      2 * K ^ 2 * k a / n * (∑ σ, fieldLaw k A σ * productTest a u σ) * u x := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have h := selection_upper (k := k) hK hA a hu x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : 0 ≤ ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) :=
    Finset.sum_nonneg fun σ _ => by
      split_ifs
      · exact mul_nonneg (fieldLaw_nonneg hA0 σ)
          (productTest_nonneg a (fun z => zero_le_one.trans (hu z)) σ)
      · exact le_rfl
  have hk2 : (2 : ℝ) * k a ≤ n := by exact_mod_cast hka
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn0]
  nlinarith

theorem fieldDirichletForm_productTest_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hn : 0 < n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (a : Fin s) (hka : 2 * k a ≤ n)
    {v : Fin n → ℝ} (hv : ∀ z, 1 ≤ v z) :
    fieldDirichletForm k A w (productTest a v) ≤
      2 * K ^ 2 * k a / n * (∑ σ, fieldLaw k A σ * productTest a v σ ^ 2) * edgeEnergy w v := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hv0 : ∀ z, 0 < v z := fun z => lt_of_lt_of_le one_pos (hv z)
  set u : Fin n → ℝ := fun z => v z ^ 2 with hu
  have hu1 : ∀ z, 1 ≤ u z := fun z => one_le_pow₀ (hv z)
  set Z := ∑ σ, fieldLaw k A σ * productTest a v σ ^ 2 with hZ
  set c := 2 * K ^ 2 * k a / n with hc
  have hc0 : 0 ≤ c := by positivity
  have hsq : ∀ σ, productTest a v σ ^ 2 = productTest a u σ := fun σ => productTest_sq a v σ
  have hZ' : Z = ∑ σ, fieldLaw k A σ * productTest a u σ := by
    simp only [hZ, hsq]
  have hm : ∀ x, ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a v σ ^ 2 else 0) ≤
      c * Z * v x ^ 2 := fun x => by
    simp only [hsq]
    rw [hZ']
    exact selection_le hK hA hn a hka hu1 x
  unfold fieldDirichletForm edgeEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · have hne : x ≠ y := ne_of_lt hxy
    have hinner : ∑ σ, fieldLaw k A σ *
          (productTest a v σ - productTest a v (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y)) ≤
        (v x - v y) ^ 2 *
          ((∑ σ, (if σ x = a then fieldLaw k A σ * productTest a v σ ^ 2 else 0)) / v x ^ 2 +
            (∑ σ, (if σ y = a then fieldLaw k A σ * productTest a v σ ^ 2 else 0)) /
              v y ^ 2) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have hμ := fieldLaw_nonneg (k := k) hA0 σ
      have hAA : 1 ≤ A x (σ x) * A y (σ y) :=
        one_le_mul_of_one_le_of_one_le (hA x _).1 (hA y _).1
      refine (div_le_self (mul_nonneg hμ (sq_nonneg _)) hAA).trans ?_
      have hp := mul_le_mul_of_nonneg_left (sq_sub_productTest_le a hv0 σ hne) hμ
      refine hp.trans (le_of_eq ?_)
      split_ifs <;> ring
    have hx := hm x
    have hy := hm y
    have hvx : 0 < v x ^ 2 := by have := hv0 x; positivity
    have hvy : 0 < v y ^ 2 := by have := hv0 y; positivity
    have h1 : (∑ σ, (if σ x = a then fieldLaw k A σ * productTest a v σ ^ 2 else 0)) / v x ^ 2 ≤
        c * Z := by
      rw [div_le_iff₀ hvx]
      exact hx
    have h2 : (∑ σ, (if σ y = a then fieldLaw k A σ * productTest a v σ ^ 2 else 0)) / v y ^ 2 ≤
        c * Z := by
      rw [div_le_iff₀ hvy]
      exact hy
    have hd := sq_nonneg (v x - v y)
    have hb : (∑ σ, fieldLaw k A σ *
          (productTest a v σ - productTest a v (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y))) / 2 ≤ c * Z * (v x - v y) ^ 2 := by
      rw [div_le_iff₀ two_pos]
      refine hinner.trans ?_
      nlinarith
    calc w x y * ((∑ σ, fieldLaw k A σ *
          (productTest a v σ - productTest a v (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y))) / 2)
        ≤ w x y * (c * Z * (v x - v y) ^ 2) := mul_le_mul_of_nonneg_left hb (hw x y)
      _ = c * Z * (w x y * (v x - v y) ^ 2) := by ring
  · rw [mul_zero]

theorem edgeEnergy_one_add_mul (w : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (t : ℝ) :
    edgeEnergy w (fun x => 1 + t * h x) = t ^ 2 * edgeEnergy w h := by
  unfold edgeEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · ring
  · rw [mul_zero]

theorem sum_mul_card_filter_eq (a : Fin s) (S : Finset (Fin n)) (W : (Fin n → Fin s) → ℝ) :
    ∑ σ, W σ * ((S.filter fun x => σ x = a).card : ℝ) =
      ∑ x ∈ S, ∑ σ, (if σ x = a then W σ else 0) := by
  simp only [Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> ring

end

end B0167
