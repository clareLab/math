module

public import B0167.Exclusion.Variance
public import B0167.Graph.RandomWalk

@[expose] public section

namespace B0167

open Finset Real
open B0118 (IsWeight)

noncomputable section

variable {n s : ℕ}

theorem fieldDirichletForm_nonneg {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hA : ∀ x a, 0 < A x a)
    (f : (Fin n → Fin s) → ℝ) : 0 ≤ fieldDirichletForm k A w f := by
  unfold fieldDirichletForm
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · refine mul_nonneg (hw x y) (div_nonneg (Finset.sum_nonneg fun σ _ => ?_) zero_le_two)
    exact div_nonneg (mul_nonneg (fieldLaw_nonneg hA σ) (sq_nonneg _))
      (mul_pos (hA x _) (hA y _)).le
  · exact le_rfl

theorem exchangeConstant_nonneg {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hA : ∀ x a, 0 < A x a) :
    0 ≤ exchangeConstant k A w := by
  unfold exchangeConstant logSobolevConstant
  refine Real.sInf_nonneg ?_
  rintro _ ⟨f, hf, rfl⟩
  exact div_nonneg (fieldDirichletForm_nonneg hw hA f) (le_of_lt hf)

theorem exchangeConstant_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hA : ∀ x a, 0 < A x a)
    {f : (Fin n → Fin s) → ℝ} (hf : 0 < ent (fieldLaw k A) (fun σ => f σ ^ 2)) :
    exchangeConstant k A w ≤
      fieldDirichletForm k A w f / ent (fieldLaw k A) (fun σ => f σ ^ 2) := by
  unfold exchangeConstant logSobolevConstant
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨f', hf', rfl⟩
  exact div_nonneg (fieldDirichletForm_nonneg hw hA f') (le_of_lt hf')

theorem exchangeConstant_le_div {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hA : ∀ x a, 0 < A x a)
    {f : (Fin n → Fin s) → ℝ} {a b : ℝ} (hb : 0 < b)
    (hE : fieldDirichletForm k A w f ≤ a) (hent : b ≤ ent (fieldLaw k A) (fun σ => f σ ^ 2)) :
    exchangeConstant k A w ≤ a / b := by
  have hpos := lt_of_lt_of_le hb hent
  have hE0 := fieldDirichletForm_nonneg (k := k) hw hA f
  refine (exchangeConstant_le hw hA hpos).trans ?_
  calc fieldDirichletForm k A w f / ent (fieldLaw k A) (fun σ => f σ ^ 2)
      ≤ a / ent (fieldLaw k A) (fun σ => f σ ^ 2) := div_le_div_of_nonneg_right hE hpos.le
    _ ≤ a / b := div_le_div_of_nonneg_left (hE0.trans hE) hb hent

theorem sq_sub_le_mul_log {g A : ℝ} (hg : 0 ≤ g) (hA : 0 < A) :
    (g - A) ^ 2 ≤ g ^ 2 * log (g ^ 2) - g ^ 2 * log (A ^ 2) - g ^ 2 + A ^ 2 := by
  rcases hg.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos hA)
    rw [inv_div, Real.log_div hpos.ne' hA.ne'] at h1
    have h4 : g - A ≤ g * (log g - log A) := by
      have := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne'] at this
    have h5 := mul_le_mul_of_nonneg_left h4 hpos.le
    rw [Real.log_pow, Real.log_pow]
    push_cast
    nlinarith

theorem sum_mul_sq_sub_le_ent {Ω : Type} [Fintype Ω] {p g : Ω → ℝ} (hp : IsLaw p)
    (hg : ∀ ω, 0 ≤ g ω) :
    ∑ ω, p ω * (g ω - √(∑ ω, p ω * g ω ^ 2)) ^ 2 ≤ ent p (fun ω => g ω ^ 2) := by
  set S := ∑ ω, p ω * g ω ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun ω _ => mul_nonneg (hp.1 ω) (sq_nonneg _)
  simp only [ent]
  rw [← hS]
  rcases hS0.eq_or_lt with h0 | hpos
  · have hz : ∀ ω, p ω * g ω ^ 2 = 0 := fun ω =>
      (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hp.1 ω) (sq_nonneg _)).1
        h0.symm ω (mem_univ ω)
    rw [← h0, Real.sqrt_zero, zero_mul, sub_zero]
    refine le_of_eq (Finset.sum_congr rfl fun ω _ => ?_)
    rw [sub_zero, ← mul_assoc, hz ω, zero_mul]
  · set B := √S with hB
    have hB0 : 0 < B := Real.sqrt_pos.2 hpos
    have hB2 : B ^ 2 = S := Real.sq_sqrt hS0
    have key : ∀ ω, p ω * (g ω - B) ^ 2 ≤
        p ω * (g ω ^ 2 * log (g ω ^ 2)) - p ω * g ω ^ 2 * log S - p ω * g ω ^ 2 +
          p ω * S := by
      intro ω
      have h := mul_le_mul_of_nonneg_left (sq_sub_le_mul_log (hg ω) hB0) (hp.1 ω)
      rw [hB2] at h
      linarith
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ univ) => key ω
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hp.2, ← hS] at hsum
    linarith

theorem prob_site_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (a : Fin s) (x : Fin n) :
    ∑ σ, (if σ x = a then fieldLaw k A σ else 0) ≤ K ^ 2 * k a / n := by
  have h := prob_subset_le hK hA hk a {x}
  simpa using h

theorem fieldDirichletForm_add_const {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) (c : ℝ) :
    fieldDirichletForm k A w (fun σ => f σ + c) = fieldDirichletForm k A w f := by
  unfold fieldDirichletForm
  simp only [add_sub_add_right_eq_sub]

theorem fieldDirichletForm_occupationSum_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (a : Fin s) (u : Fin n → ℝ) :
    fieldDirichletForm k A w (occupationSum a u) ≤ K ^ 2 * k a / n * edgeEnergy w u := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hc : 0 ≤ K ^ 2 * k a / n := by positivity
  unfold fieldDirichletForm edgeEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hxy
  · have hne : x ≠ y := ne_of_lt hxy
    have hinner : ∑ σ, fieldLaw k A σ *
          (occupationSum a u σ - occupationSum a u (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y)) ≤
        ∑ σ, (u x - u y) ^ 2 *
          ((if σ x = a then fieldLaw k A σ else 0) + (if σ y = a then fieldLaw k A σ else 0)) := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [occupationSum_sub_comp_swap a u σ hne]
      have hμ := fieldLaw_nonneg (k := k) hA0 σ
      have hAA : 1 ≤ A x (σ x) * A y (σ y) :=
        one_le_mul_of_one_le_of_one_le (hA x _).1 (hA y _).1
      refine (div_le_self (mul_nonneg hμ (sq_nonneg _)) hAA).trans ?_
      unfold pairIncrement
      by_cases h1 : σ x = a <;> by_cases h2 : σ y = a <;> simp [h1, h2] <;> nlinarith
    have hsplit : ∑ σ, (u x - u y) ^ 2 *
          ((if σ x = a then fieldLaw k A σ else 0) + (if σ y = a then fieldLaw k A σ else 0)) =
        (u x - u y) ^ 2 * (∑ σ, (if σ x = a then fieldLaw k A σ else 0) +
          ∑ σ, (if σ y = a then fieldLaw k A σ else 0)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    have hx := prob_site_le hK hA hk a x
    have hy := prob_site_le hK hA hk a y
    have hd := sq_nonneg (u x - u y)
    have hb : (∑ σ, fieldLaw k A σ *
          (occupationSum a u σ - occupationSum a u (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y))) / 2 ≤ K ^ 2 * k a / n * (u x - u y) ^ 2 := by
      rw [div_le_iff₀ two_pos]
      refine (hinner.trans_eq hsplit).trans ?_
      nlinarith
    calc w x y * ((∑ σ, fieldLaw k A σ *
          (occupationSum a u σ - occupationSum a u (σ ∘ Equiv.swap x y)) ^ 2 /
            (A x (σ x) * A y (σ y))) / 2)
        ≤ w x y * (K ^ 2 * k a / n * (u x - u y) ^ 2) := mul_le_mul_of_nonneg_left hb (hw x y)
      _ = K ^ 2 * k a / n * (w x y * (u x - u y) ^ 2) := by ring
  · rw [mul_zero]

theorem edgeEnergy_sub_const (w : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (c : ℝ) :
    edgeEnergy w (fun x => g x - c) = edgeEnergy w g := by
  unfold edgeEnergy
  simp only [sub_sub_sub_cancel_right]

theorem abs_occupationSum_le (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s) :
    |occupationSum a u σ| ≤ ∑ x, |u x| := by
  unfold occupationSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  split_ifs
  · exact le_rfl
  · rw [abs_zero]
    exact abs_nonneg _

theorem exchangeConstant_le_of_centred {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (hn : 2 ≤ n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (a : Fin s) (hka1 : 1 ≤ k a)
    (hka : 2 * k a ≤ n) {u : Fin n → ℝ} (hu : ∑ x, u x = 0) (hu0 : 0 < ∑ x, u x ^ 2) :
    exchangeConstant k A w ≤ 8 * K ^ 8 * (edgeEnergy w u / ∑ x, u x ^ 2) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hk0 : (0 : ℝ) < k a := by exact_mod_cast hka1
  set c := ∑ x, |u x| with hc
  set f : (Fin n → Fin s) → ℝ := fun σ => occupationSum a u σ + c with hf
  have hf0 : ∀ σ, 0 ≤ f σ := fun σ => by
    have := abs_occupationSum_le a u σ
    simp only [hf]
    linarith [neg_abs_le (occupationSum a u σ)]
  have hlaw := isLaw_fieldLaw (k := k) hA0 hk
  have hvar := variance_occupationSum_ge hK hA hk hn a hka u hu
    (√(∑ σ, fieldLaw k A σ * f σ ^ 2) - c)
  have hent := sum_mul_sq_sub_le_ent hlaw hf0
  have hent' : (k a : ℝ) / (8 * K ^ 6 * n) * ∑ x, u x ^ 2 ≤
      ent (fieldLaw k A) (fun σ => f σ ^ 2) := by
    refine hvar.trans (le_of_eq_of_le ?_ hent)
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hf]
    ring
  have hb : 0 < (k a : ℝ) / (8 * K ^ 6 * n) * ∑ x, u x ^ 2 := by positivity
  have hE : fieldDirichletForm k A w f ≤ K ^ 2 * k a / n * edgeEnergy w u := by
    rw [hf, fieldDirichletForm_add_const]
    exact fieldDirichletForm_occupationSum_le hK hA hk hw a u
  refine (exchangeConstant_le_div hw hA0 hb hE hent').trans_eq ?_
  field_simp

theorem exchangeConstant_le_dirichletEigenvalue {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    {K : ℝ} (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n)
    (hn : 2 ≤ n) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (a : Fin s)
    (hka1 : 1 ≤ k a) (hka : 2 * k a ≤ n) {U : Finset (Fin n)} (h1 : 1 ≤ U.card)
    (h2 : 2 * U.card ≤ n) :
    exchangeConstant k A w ≤ 16 * K ^ 8 * dirichletEigenvalue w U := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hK8 : 0 < 16 * K ^ 8 := by positivity
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  rw [← div_le_iff₀' hK8]
  refine le_dirichletEigenvalue hx₀ fun g hg hU => ?_
  have hS := sum_sq_pos hg
  set m := (∑ x, g x) / n with hm
  set u : Fin n → ℝ := fun x => g x - m with hu
  have hu0 : ∑ x, u x = 0 := by
    simp only [hu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hm]
    field_simp
    ring
  have hsumU : ∑ x, g x = ∑ x ∈ U, g x :=
    (Finset.sum_subset (Finset.subset_univ U) fun x _ hx => hU x hx).symm
  have hsqU : ∑ x, g x ^ 2 = ∑ x ∈ U, g x ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ U) fun x _ hx => by rw [hU x hx]; ring).symm
  have hCS : (∑ x, g x) ^ 2 ≤ U.card * ∑ x, g x ^ 2 := by
    rw [hsumU, hsqU]
    exact sq_sum_le_card_mul_sum_sq
  have hUn : (2 : ℝ) * U.card ≤ n := by exact_mod_cast h2
  have huu : (∑ x, g x ^ 2) / 2 ≤ ∑ x, u x ^ 2 := by
    have e := sum_sq_sub_eq g m
    simp only [hu]
    rw [e, hm]
    have hT : (∑ x, g x) ^ 2 ≤ n / 2 * ∑ x, g x ^ 2 := by
      refine hCS.trans (mul_le_mul_of_nonneg_right ?_ hS.le)
      linarith
    have e2 : ∑ x, g x ^ 2 - 2 * ((∑ x, g x) / n) * ∑ x, g x + n * ((∑ x, g x) / n) ^ 2 =
        ∑ x, g x ^ 2 - (∑ x, g x) ^ 2 / n := by
      field_simp
      ring
    rw [e2]
    have : (∑ x, g x) ^ 2 / n ≤ (∑ x, g x ^ 2) / 2 := by
      rw [div_le_iff₀ hn0]
      linarith
    linarith
  have hupos : 0 < ∑ x, u x ^ 2 := lt_of_lt_of_le (by linarith) huu
  have hρ := exchangeConstant_le_of_centred (A := A) hK hA hk hn hw.2.2 a hka1 hka hu0 hupos
  rw [show edgeEnergy w u = edgeEnergy w g from edgeEnergy_sub_const w g m] at hρ
  have hD := edgeEnergy_nonneg hw.2.2 g
  rw [div_le_iff₀' hK8]
  calc exchangeConstant k A w ≤ 8 * K ^ 8 * (edgeEnergy w g / ∑ x, u x ^ 2) := hρ
    _ ≤ 8 * K ^ 8 * (edgeEnergy w g / ((∑ x, g x ^ 2) / 2)) := by
        gcongr
    _ = 16 * K ^ 8 * (edgeEnergy w g / ∑ x, g x ^ 2) := by
        field_simp
        ring

end

end B0167
