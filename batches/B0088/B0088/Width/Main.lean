module

public import B0088.Width.States
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0088

open Matrix Finset Real

theorem dyadic_scale {c τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hc : τ₀ ≤ c) :
    τ₀ * 2 ^ Nat.log 2 ⌊c / τ₀⌋₊ ≤ c ∧ c < τ₀ * 2 ^ (Nat.log 2 ⌊c / τ₀⌋₊ + 1) := by
  have hy : 1 ≤ c / τ₀ := (one_le_div hτ₀).mpr hc
  have hn : 1 ≤ ⌊c / τ₀⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have h1 : ((2 ^ Nat.log 2 ⌊c / τ₀⌋₊ : ℕ) : ℝ) ≤ c / τ₀ :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
  have h2 : c / τ₀ < ((2 ^ (Nat.log 2 ⌊c / τ₀⌋₊ + 1) : ℕ) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _)
  push_cast at h1 h2
  constructor
  · rwa [le_div_iff₀ hτ₀, mul_comm] at h1
  · rwa [div_lt_iff₀ hτ₀, mul_comm] at h2

theorem sum_update_sub {m : ℕ} (t z : Fin m → ℝ) (σ : Fin m → Bool) (i : Fin m) :
    ∑ j, t j * rademacher (Function.update σ i true j) * z j -
      ∑ j, t j * rademacher (Function.update σ i false j) * z j = 2 * t i * z i := by
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self, rademacher_true, rademacher_false]
    ring
  · intro j _ hj
    simp only [Function.update_of_ne hj]
    ring
  · intro h
    exact absurd (mem_univ i) h

theorem uniformMean_sum {n m : ℕ} (F : Fin m → (Fin n → Bool) → ℝ) :
    uniformMean (fun σ => ∑ i, F i σ) = ∑ i, uniformMean (F i) := by
  simp only [uniformMean, smul_eq_mul, mul_sum]
  exact sum_comm

theorem neg_bias_ge {m : ℕ} (i : Fin m) {X : (Fin m → Bool) → ℝ} (hX0 : ∀ σ, 0 ≤ X σ)
    (hX1 : ∀ σ, X σ ≤ 1) {u δ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hδ : 0 ≤ δ)
    (hmono : ∀ σ, -δ ≤ X (Function.update σ i true) - X (Function.update σ i false)) :
    u * Real.exp (-u) * uniformMean (fun σ => rademacher (σ i) * X σ) - δ / 2 ≤
      -uniformMean (fun σ => rademacher (σ i) * Real.exp (-(u * X σ))) := by
  rw [uniformMean_rademacher_mul, uniformMean_rademacher_mul]
  have hpt : ∀ σ, u * Real.exp (-u) * (X (Function.update σ i true) -
      X (Function.update σ i false)) - δ ≤
      -(Real.exp (-(u * X (Function.update σ i true))) -
        Real.exp (-(u * X (Function.update σ i false)))) := fun σ => by
    have := exp_sub_exp_ge hu0 hu1 (hX0 (Function.update σ i true)) (hX1 _) hδ (hmono σ)
    linarith
  have h := uniformMean_le hpt
  have eL : uniformMean (fun σ => u * Real.exp (-u) * (X (Function.update σ i true) -
      X (Function.update σ i false)) - δ) = u * Real.exp (-u) *
      uniformMean (fun σ => X (Function.update σ i true) - X (Function.update σ i false)) - δ := by
    rw [uniformMean_sub, uniformMean_mul_left, uniformMean_const]
  rw [eL, uniformMean_neg] at h
  linarith

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem width_le {m : ℕ} (s : Fin m → G) {w l t : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    (hl : ∀ i, 0 < l i) (ht : ∀ i, 0 ≤ t i) :
    uniformMean (fun σ => supportFunction (energyCone s w ∩ Set.Iic l)
        (fun i => t i * rademacher (σ i))) ≤
      4 * Real.exp 1 ^ 2 * √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2) := by
  classical
  set K := energyCone s w ∩ Set.Iic l
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hlogN : 0 ≤ Real.log (Fintype.card G) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine le_of_forall_sub_le fun ε hε => ?_
  set η : ℝ := ε / (3 * (m : ℝ) + 1) with hηdef
  have hη : 0 < η := div_pos hε (by positivity)
  have hηε : (Real.exp 1 * m + 1) * η ≤ ε := by
    rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr he3.le) (Nat.cast_nonneg m)) hε.le]
  have hnear : ∀ σ : Fin m → Bool, ∃ d : G → ℝ, IsNegativeType d ∧
      (∀ i, w i * d (s i) ≤ l i) ∧
      supportFunction K (fun i => t i * rademacher (σ i)) - η <
        ∑ i, t i * rademacher (σ i) * (w i * d (s i)) := by
    intro σ
    obtain ⟨z, ⟨⟨d, hd, rfl⟩, hzl⟩, hz⟩ :=
      exists_near_supportFunction (s := s) (w := w) (fun i => (hl i).le)
        (fun i => t i * rademacher (σ i)) hη
    exact ⟨d, hd, fun i => hzl i, hz⟩
  choose d hd hdl hdnear using hnear
  have hdle : ∀ ρ ρ' : Fin m → Bool, ∑ i, t i * rademacher (ρ i) * (w i * d ρ' (s i)) ≤
      supportFunction K (fun i => t i * rademacher (ρ i)) := fun ρ ρ' =>
    le_supportFunction hw0 ⟨⟨d ρ', hd ρ', rfl⟩, fun i => hdl ρ' i⟩ _
  set X : Fin m → (Fin m → Bool) → ℝ := fun i σ => w i * d σ (s i) / l i with hXdef
  have hX0 : ∀ i σ, 0 ≤ X i σ := fun i σ =>
    div_nonneg (mul_nonneg (hw0 i) ((hd σ).nonneg _)) (hl i).le
  have hX1 : ∀ i σ, X i σ ≤ 1 := fun i σ => (div_le_one (hl i)).mpr (hdl σ i)
  set a : Fin m → ℝ := fun i => uniformMean fun σ => rademacher (σ i) * X i σ with hadef
  have hEW : uniformMean (fun σ => supportFunction K (fun i => t i * rademacher (σ i))) ≤
      ∑ i, t i * l i * a i + η := by
    have h1 := uniformMean_le (n := m) fun σ => (hdnear σ).le
    rw [uniformMean_sub, uniformMean_const, uniformMean_sum] at h1
    have h2 : ∀ i, uniformMean (fun σ => t i * rademacher (σ i) * (w i * d σ (s i))) =
        t i * l i * a i := by
      intro i
      simp only [hadef]
      rw [← uniformMean_mul_left]
      congr 1
      ext σ
      simp only [hXdef]
      field_simp [(hl i).ne']
    simp only [h2] at h1
    linarith
  have hmono : ∀ i σ, 0 < t i → -(η / (t i * l i)) ≤
      X i (Function.update σ i true) - X i (Function.update σ i false) := by
    intro i σ hti
    have hp := hdnear (Function.update σ i true)
    have hm := hdnear (Function.update σ i false)
    have hp' := hdle (Function.update σ i true) (Function.update σ i false)
    have hm' := hdle (Function.update σ i false) (Function.update σ i true)
    have d1 := sum_update_sub t (fun j => w j * d (Function.update σ i true) (s j)) σ i
    have d2 := sum_update_sub t (fun j => w j * d (Function.update σ i false) (s j)) σ i
    have key : -η ≤ t i * (w i * d (Function.update σ i true) (s i) -
        w i * d (Function.update σ i false) (s i)) := by
      nlinarith
    have hpos : 0 < t i * l i := mul_pos hti (hl i)
    have h1 := (div_le_div_iff_of_pos_right hpos).mpr key
    have h2 : t i * (w i * d (Function.update σ i true) (s i) -
        w i * d (Function.update σ i false) (s i)) / (t i * l i) =
        X i (Function.update σ i true) - X i (Function.update σ i false) := by
      simp only [hXdef]
      field_simp [hti.ne', (hl i).ne']
    rw [h2, neg_div] at h1
    exact h1
  set τ₀ : ℝ := (∑ i, l i / w i + 1)⁻¹ with hτ₀def
  have hτ₀ : 0 < τ₀ := inv_pos.mpr (by
    have := sum_nonneg fun i (_ : i ∈ univ) => (div_pos (hl i) (hw i)).le
    linarith)
  have hτc : ∀ i, τ₀ ≤ w i / l i := by
    intro i
    rw [hτ₀def, inv_le_comm₀ (by
      have := sum_nonneg fun i (_ : i ∈ univ) => (div_pos (hl i) (hw i)).le
      linarith) (div_pos (hw i) (hl i)), inv_div]
    have := single_le_sum (fun j (_ : j ∈ univ) => (div_pos (hl j) (hw j)).le) (mem_univ i)
    linarith
  set J : Fin m → ℕ := fun i => Nat.log 2 ⌊w i / l i / τ₀⌋₊
  have hJ : ∀ i, τ₀ * 2 ^ J i ≤ w i / l i ∧ w i / l i < τ₀ * 2 ^ (J i + 1) :=
    fun i => dyadic_scale hτ₀ (hτc i)
  set τ : ℕ → ℝ := fun j => τ₀ * 2 ^ j with hτdef
  have hτ : ∀ j, 0 ≤ τ j := fun j => by positivity
  set u : Fin m → ℝ := fun i => τ (J i) * (l i / w i) with hudef
  have hu1 : ∀ i, u i ≤ 1 := by
    intro i
    have h := (hJ i).1
    simp only [hudef, hτdef]
    rw [show τ₀ * 2 ^ J i * (l i / w i) = τ₀ * 2 ^ J i / (w i / l i) by
      field_simp [(hw i).ne', (hl i).ne']]
    exact (div_le_one (div_pos (hw i) (hl i))).mpr h
  have hu2 : ∀ i, 1 / 2 ≤ u i := by
    intro i
    have h := (hJ i).2
    simp only [hudef, hτdef]
    rw [show τ₀ * 2 ^ J i * (l i / w i) = τ₀ * 2 ^ (J i + 1) / (w i / l i) / 2 by
      rw [pow_succ]; field_simp [(hw i).ne', (hl i).ne']]
    rw [le_div_iff₀ two_pos, le_div_iff₀ (div_pos (hw i) (hl i))]
    linarith
  set β : Fin m → ℝ := fun i =>
    -uniformMean (fun σ => rademacher (σ i) * Real.exp (-(τ (J i) * d σ (s i)))) with hβdef
  have hβX : ∀ i σ, τ (J i) * d σ (s i) = u i * X i σ := by
    intro i σ
    simp only [hudef, hXdef]
    field_simp [(hw i).ne', (hl i).ne']
  have hβ : ∀ i, 0 < t i →
      u i * Real.exp (-u i) * a i - η / (t i * l i) / 2 ≤ β i := by
    intro i hti
    have h := neg_bias_ge i (X := X i) (hX0 i) (hX1 i) (by linarith [hu2 i]) (hu1 i)
      (div_pos hη (mul_pos hti (hl i))).le (fun σ => hmono i σ hti)
    simp only [hβdef, hβX]
    exact h
  set P : Finset (Fin m) := univ.filter fun i => 0 < t i with hPdef
  set Jmax : ℕ := univ.sup J
  have hentropy : ∑ i ∈ P, (max 0 (β i)) ^ 2 ≤ 4 * Real.exp 1 ^ 2 * Real.log (Fintype.card G) := by
    have hkp : ∀ i, Real.exp (-1) ≤ kernelProduct d τ (J i) (s i) := by
      intro i
      have hB : ∀ σ, d σ (s i) ≤ l i / w i := fun σ => by
        rw [le_div_iff₀ (hw i), mul_comm]
        exact hdl σ i
      refine le_trans (Real.exp_le_exp.mpr ?_) (kernelProduct_ge hτ hB (J i))
      have hsum : ∑ j ∈ range (J i), τ j = τ₀ * (2 ^ J i - 1) := by
        simp only [hτdef, ← mul_sum]
        congr 1
        have := geom_sum_mul (2 : ℝ) (J i)
        norm_num at this
        linarith
      rw [hsum]
      have h1 := (hJ i).1
      have h2 : l i / w i * (τ₀ * (2 ^ J i - 1)) ≤ 1 := by
        have : l i / w i * (τ₀ * 2 ^ J i) ≤ 1 := by
          rw [← le_div_iff₀' (div_pos (hl i) (hw i)), one_div_div]
          exact h1
        nlinarith [div_pos (hl i) (hw i)]
      linarith
    have hscale : ∀ j ∈ range (Jmax + 1), ∑ i ∈ P with J i = j,
        Real.exp (-1) ^ 2 * (max 0 (β i)) ^ 2 ≤
          4 * (vonNeumannEntropy (invariantState (kernelProduct d τ (j + 1))) -
            vonNeumannEntropy (invariantState (kernelProduct d τ j))) := by
      intro j _
      refine le_trans ?_ (sum_sq_bias_scale_le hd hτ s (P.filter fun i => J i = j) j)
      refine sum_le_sum fun i hi => ?_
      have hij : J i = j := (mem_filter.mp hi).2
      have e : (uniformMean fun σ => rademacher (σ i) *
          (kernelProduct d τ j (s i) * Real.exp (-(τ j * d σ (s i))))) =
          -(kernelProduct d τ j (s i) * β i) := by
        simp only [hβdef, ← hij]
        rw [mul_neg, neg_neg, ← uniformMean_mul_left]
        congr 1
        ext σ
        ring
      rw [e, neg_sq, mul_pow]
      have hk := hkp i
      rw [hij] at hk
      have hk0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      have hmax : max 0 (β i) ^ 2 ≤ β i ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (abs_nonneg _) (le_abs_self _)
      exact mul_le_mul (pow_le_pow_left₀ hk0 hk 2) hmax (sq_nonneg _) (sq_nonneg _)
    have hfib := sum_fiberwise_of_maps_to (s := P) (t := range (Jmax + 1)) (g := J)
      (fun i _ => mem_range.mpr (Nat.lt_succ_of_le (le_sup (mem_univ i))))
      (fun i => Real.exp (-1) ^ 2 * (max 0 (β i)) ^ 2)
    have htel := sum_range_sub
      (fun j => vonNeumannEntropy (invariantState (kernelProduct d τ j))) (Jmax + 1)
    have hlast := vonNeumannEntropy_le_log_card
      (isDensityMatrix_kernelProduct hd hτ (Jmax + 1))
    have hfirst := vonNeumannEntropy_nonneg (isDensityMatrix_kernelProduct hd hτ 0)
    have htot : ∑ i ∈ P, Real.exp (-1) ^ 2 * (max 0 (β i)) ^ 2 ≤
        4 * Real.log (Fintype.card G) := by
      rw [← hfib]
      calc _ ≤ ∑ j ∈ range (Jmax + 1),
            4 * (vonNeumannEntropy (invariantState (kernelProduct d τ (j + 1))) -
              vonNeumannEntropy (invariantState (kernelProduct d τ j))) := sum_le_sum hscale
        _ = 4 * (vonNeumannEntropy (invariantState (kernelProduct d τ (Jmax + 1))) -
              vonNeumannEntropy (invariantState (kernelProduct d τ 0))) := by
            rw [← mul_sum, htel]
        _ ≤ _ := by linarith
    rw [← mul_sum] at htot
    have hexp : Real.exp (-1) ^ 2 * Real.exp 1 ^ 2 = 1 := by
      rw [← mul_pow, ← Real.exp_add]; simp
    have hpos : 0 < Real.exp (-1) ^ 2 := by positivity
    calc ∑ i ∈ P, max 0 (β i) ^ 2
        = Real.exp 1 ^ 2 * (Real.exp (-1) ^ 2 * ∑ i ∈ P, max 0 (β i) ^ 2) := by
          rw [← mul_assoc, mul_comm (Real.exp 1 ^ 2), hexp, one_mul]
      _ ≤ Real.exp 1 ^ 2 * (4 * Real.log (Fintype.card G)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
      _ = _ := by ring
  have ha : ∀ i, 0 < t i → a i ≤ 2 * Real.exp 1 * max 0 (β i) +
      Real.exp 1 * (η / (t i * l i)) := by
    intro i hti
    have hb := hβ i hti
    have hδ : 0 ≤ η / (t i * l i) := (div_pos hη (mul_pos hti (hl i))).le
    rcases le_total (a i) 0 with h | h
    · have : 0 ≤ max 0 (β i) := le_max_left _ _
      nlinarith [mul_nonneg he.le this, mul_nonneg he.le hδ]
    · have hue : 1 / (2 * Real.exp 1) ≤ u i * Real.exp (-u i) := by
        have h1 : Real.exp (-1) ≤ Real.exp (-u i) := Real.exp_le_exp.mpr (by linarith [hu1 i])
        have h3 := hu2 i
        have h4 : 1 / 2 * Real.exp (-1) ≤ u i * Real.exp (-u i) :=
          mul_le_mul h3 h1 (Real.exp_pos _).le (by linarith)
        have h5 : 1 / (2 * Real.exp 1) = 1 / 2 * Real.exp (-1) := by
          rw [Real.exp_neg]
          field_simp
        rw [h5]
        exact h4
      have h5 : a i / (2 * Real.exp 1) ≤ u i * Real.exp (-u i) * a i := by
        rw [div_eq_mul_one_div, mul_comm (a i)]
        exact mul_le_mul_of_nonneg_right hue h
      have h6 : a i / (2 * Real.exp 1) - η / (t i * l i) / 2 ≤ max 0 (β i) :=
        (sub_le_sub_right h5 _).trans (hb.trans (le_max_right _ _))
      have h7 : a i = 2 * Real.exp 1 * (a i / (2 * Real.exp 1)) := by field_simp
      have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
      nlinarith
  have hfinal : ∑ i, t i * l i * a i ≤
      4 * Real.exp 1 ^ 2 * √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2) +
        Real.exp 1 * m * η := by
    have hsplit : ∑ i, t i * l i * a i = ∑ i ∈ P, t i * l i * a i := by
      rw [hPdef, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · have : t i = 0 := le_antisymm (not_lt.mp h) (ht i)
        simp [this]
    have hstep : ∑ i ∈ P, t i * l i * a i ≤ ∑ i ∈ P, (2 * Real.exp 1 * (t i * l i * max 0 (β i)) +
        Real.exp 1 * η) := by
      refine sum_le_sum fun i hi => ?_
      have hti : 0 < t i := (mem_filter.mp hi).2
      have hb := mul_le_mul_of_nonneg_left (ha i hti) (mul_pos hti (hl i)).le
      have e : t i * l i * (Real.exp 1 * (η / (t i * l i))) = Real.exp 1 * η := by
        field_simp [hti.ne', (hl i).ne']
      nlinarith
    have hCS := Real.sum_mul_le_sqrt_mul_sqrt P (fun i => t i * l i) fun i => max 0 (β i)
    have hP1 : ∑ i ∈ P, (t i * l i) ^ 2 ≤ ∑ i, (t i * l i) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
    have hsq1 : √(∑ i ∈ P, (t i * l i) ^ 2) ≤ √(∑ i, (t i * l i) ^ 2) := Real.sqrt_le_sqrt hP1
    have hsq2 : √(∑ i ∈ P, max 0 (β i) ^ 2) ≤
        √(4 * Real.exp 1 ^ 2 * Real.log (Fintype.card G)) := Real.sqrt_le_sqrt hentropy
    have hsq3 : √(4 * Real.exp 1 ^ 2 * Real.log (Fintype.card G)) =
        2 * Real.exp 1 * √(Real.log (Fintype.card G)) := by
      rw [show 4 * Real.exp 1 ^ 2 * Real.log (Fintype.card G) =
        (2 * Real.exp 1) ^ 2 * Real.log (Fintype.card G) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hsq4 : √(Real.log (Fintype.card G) * ∑ i, (t i * l i) ^ 2) =
        √(Real.log (Fintype.card G)) * √(∑ i, (t i * l i) ^ 2) := Real.sqrt_mul hlogN _
    have hcard : (P.card : ℝ) ≤ m := by
      have := card_le_univ P
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hCS' : ∑ i ∈ P, t i * l i * max 0 (β i) ≤
        √(∑ i, (t i * l i) ^ 2) * (2 * Real.exp 1 * √(Real.log (Fintype.card G))) := by
      refine hCS.trans ?_
      rw [← hsq3]
      exact mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [hsplit]
    refine hstep.trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hsq4]
    have hη0 := hη.le
    nlinarith [Real.sqrt_nonneg (∑ i, (t i * l i) ^ 2),
      Real.sqrt_nonneg (Real.log (Fintype.card G)),
      mul_le_mul_of_nonneg_left hcard (mul_nonneg he.le hη0)]
  linarith [hfinal, hηε, hEW]

end B0088
