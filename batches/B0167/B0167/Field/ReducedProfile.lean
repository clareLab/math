module

public import B0167.Field.Elimination
public import B0167.Profile.Functional
public import B0167.Entropy.TruncatedBounds

@[expose] public section

namespace B0167

open Finset Real B0118

noncomputable section

variable {n : ℕ}

def reducedWeight (w : Matrix (Fin n) (Fin n) ℝ) (B : Finset (Fin n)) {b : ℕ}
    (hb : B.card = b) : Matrix (Fin b) (Fin b) ℝ :=
  fun i j => kronReduction w B (B.orderEmbOfFin hb i) (B.orderEmbOfFin hb j)

def extendFrom (B : Finset (Fin n)) {b : ℕ} (hb : B.card = b) (g : Fin b → ℝ) : Fin n → ℝ :=
  fun z => if h : z ∈ B then g ((B.orderIsoOfFin hb).symm ⟨z, h⟩) else 0

theorem sum_orderEmbOfFin {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) (F : Fin n → ℝ) :
    ∑ i : Fin b, F (B.orderEmbOfFin hb i) = ∑ z ∈ B, F z := by
  rw [← Finset.sum_coe_sort B F, ← (B.orderIsoOfFin hb).toEquiv.sum_comp]
  simp [Finset.coe_orderIsoOfFin_apply]

theorem extendFrom_orderEmbOfFin {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b)
    (g : Fin b → ℝ) (i : Fin b) : extendFrom B hb g (B.orderEmbOfFin hb i) = g i := by
  unfold extendFrom
  rw [dite_eq_left (B.orderEmbOfFin_mem hb i)]
  congr 1
  rw [OrderIso.symm_apply_eq]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply B hb i).symm

theorem extendFrom_eq_zero {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) (g : Fin b → ℝ)
    {z : Fin n} (hz : z ∉ B) : extendFrom B hb g z = 0 := by
  unfold extendFrom
  rw [dite_eq_right hz]

theorem extendFrom_nonneg {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) {g : Fin b → ℝ}
    (hg : ∀ i, 0 ≤ g i) (z : Fin n) : 0 ≤ extendFrom B hb g z := by
  unfold extendFrom
  split_ifs
  · exact hg _
  · exact le_rfl

theorem sum_sum_eq_two_mul_edgeEnergy {m : ℕ} {v : Matrix (Fin m) (Fin m) ℝ}
    (hv : ∀ i j, v i j = v j i) (g : Fin m → ℝ) :
    ∑ i, ∑ j, v i j * (g i - g j) ^ 2 = 2 * edgeEnergy v g := by
  have hsplit : ∀ i j, v i j * (g i - g j) ^ 2 =
      (if i < j then v i j * (g i - g j) ^ 2 else 0) +
        (if j < i then v j i * (g j - g i) ^ 2 else 0) := fun i j => by
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h.le), add_zero]
    · subst h
      rw [ite_eq_right (lt_irrefl i), sub_self]
      ring
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_left h, zero_add, hv]
      ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp only [Finset.sum_add_distrib]
  unfold edgeEnergy
  rw [Finset.sum_comm (f := fun i j => if j < i then v j i * (g j - g i) ^ 2 else 0)]
  ring

theorem dirichletEnergy_eq_edgeEnergy {m : ℕ} {v : Matrix (Fin m) (Fin m) ℝ}
    (hv : ∀ i j, v i j = v j i) (g : Fin m → ℝ) : dirichletEnergy v g = edgeEnergy v g := by
  unfold dirichletEnergy
  rw [sum_sum_eq_two_mul_edgeEnergy hv]
  ring

theorem dirichletEnergy_kronReduction_extendFrom {w : Matrix (Fin n) (Fin n) ℝ}
    (hw : IsWeight w) {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) (g : Fin b → ℝ) :
    dirichletEnergy (kronReduction w B) (extendFrom B hb g) =
      edgeEnergy (reducedWeight w B hb) g := by
  have hs : ∀ i j, reducedWeight w B hb i j = reducedWeight w B hb j i := fun i j =>
    (isWeight_kronReduction hw B).1.apply _ _
  rw [← dirichletEnergy_eq_edgeEnergy hs]
  unfold dirichletEnergy
  congr 1
  have h0 : ∀ x, ∑ y, kronReduction w B x y * (extendFrom B hb g x - extendFrom B hb g y) ^ 2 =
      ∑ y ∈ B, kronReduction w B x y * (extendFrom B hb g x - extendFrom B hb g y) ^ 2 :=
    fun x => (Finset.sum_subset (subset_univ B) fun y _ hy => by
      rw [kronReduction_eq_zero hw fun h => hy h.2, zero_mul]).symm
  rw [Finset.sum_congr rfl fun x _ => h0 x]
  rw [← Finset.sum_subset (subset_univ B) fun x _ hx => Finset.sum_eq_zero fun y _ => by
    rw [kronReduction_eq_zero hw fun h => hx h.1, zero_mul]]
  rw [← sum_orderEmbOfFin hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_orderEmbOfFin hb]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [extendFrom_orderEmbOfFin, reducedWeight]

theorem truncatedEnergy_reduced_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) {M' : ℝ} (hM' : 1 ≤ M')
    (hMM : M' ≤ ((n : ℝ) / k) ^ 2) {B : Finset (Fin n)} {b : ℕ} (hb : B.card = b) (hb1 : 1 ≤ b)
    {g : Fin b → ℝ} (hg : ∀ i, 0 ≤ g i) :
    truncatedEnergy M' (fun _ => (b : ℝ)⁻¹) g ≤
      2556 * truncatedProfile w k * edgeEnergy (reducedWeight w B hb) g / b := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hM : 1 ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk0, one_mul]
    exact_mod_cast (by omega : k ≤ n)
  obtain ⟨G, hG0, hGB, hGE⟩ := exists_nonneg_extension_kronReduction hw B
    (extendFrom_nonneg hb hg)
  set a := l2Norm (fun _ : Fin n => (n : ℝ)⁻¹) G with ha
  have ha0 : 0 ≤ a := l2Norm_nonneg _ _
  have hp0 : ∀ i : Fin b, (0 : ℝ) ≤ (b : ℝ)⁻¹ := fun _ => inv_nonneg.2 hb0.le
  have hp1 : ∑ _i : Fin b, (b : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hb0.ne']
  have h1 := truncatedEnergy_le hM' hp0 hp1 hg ha0
  have hgG : ∀ i, g i = G (B.orderEmbOfFin hb i) := fun i => by
    rw [hGB _ (B.orderEmbOfFin_mem hb i), extendFrom_orderEmbOfFin]
  have h2 : ∑ i : Fin b, (b : ℝ)⁻¹ * truncWeight M' a (g i) ≤
      2 * ((b : ℝ)⁻¹ * ∑ z, truncWeight ((n : ℝ) / k) a (G z)) := by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hb0.le)
    calc ∑ i : Fin b, truncWeight M' a (g i) ≤ ∑ i : Fin b, 2 * truncWeight ((n : ℝ) / k) a
          (G (B.orderEmbOfFin hb i)) := Finset.sum_le_sum fun i _ => by
            rw [hgG i]
            exact truncWeight_le_two_mul hM hM' hMM
      _ = 2 * ∑ z ∈ B, truncWeight ((n : ℝ) / k) a (G z) := by
          rw [← Finset.mul_sum, sum_orderEmbOfFin hb (fun z => truncWeight ((n : ℝ) / k) a (G z))]
      _ ≤ 2 * ∑ z, truncWeight ((n : ℝ) / k) a (G z) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ B)
            fun z _ _ => truncWeight_nonneg hM _ _) (by norm_num)
  have h3 : ∑ z, truncWeight ((n : ℝ) / k) a (G z) =
      n * truncatedEnergy ((n : ℝ) / k) (fun _ => (n : ℝ)⁻¹) G := by
    unfold truncatedEnergy
    rw [← ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  have h4 := truncatedEnergy_uniform_le_profile hw hc hk1 hk hG0
  have hs : ∀ i j, w i j = w j i := fun i j => hw.1.apply j i
  have h5 : edgeEnergy w G = edgeEnergy (reducedWeight w B hb) g := by
    rw [← dirichletEnergy_eq_edgeEnergy hs, ← hGE, dirichletEnergy_kronReduction_extendFrom hw hb]
  rw [h5] at h4
  calc truncatedEnergy M' (fun _ => (b : ℝ)⁻¹) g ≤
        18 * ∑ i : Fin b, (b : ℝ)⁻¹ * truncWeight M' a (g i) := h1
    _ ≤ 18 * (2 * ((b : ℝ)⁻¹ * ∑ z, truncWeight ((n : ℝ) / k) a (G z))) :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 36 * ((n : ℝ) / b) * truncatedEnergy ((n : ℝ) / k) (fun _ => (n : ℝ)⁻¹) G := by
        rw [h3]
        ring
    _ ≤ 36 * ((n : ℝ) / b) * (71 * truncatedProfile w k *
          (edgeEnergy (reducedWeight w B hb) g / n)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2556 * truncatedProfile w k * edgeEnergy (reducedWeight w B hb) g / b := by
        field_simp
        ring

theorem log_mul_sum_sq_le_reduced {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) {B : Finset (Fin n)}
    {b : ℕ} (hb : B.card = b) (hb1 : 1 ≤ b) {k' : ℕ} (hk'1 : 1 ≤ k') (hk'b : k' ≤ b)
    (hMM : (b : ℝ) / k' ≤ ((n : ℝ) / k) ^ 2) {U : Finset (Fin b)} (hU1 : 1 ≤ U.card)
    (hU2 : 2 * U.card ≤ b) {g : Fin b → ℝ} (hgU : ∀ x ∉ U, g x = 0) :
    log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) * ∑ x, g x ^ 2 ≤
      127800 * truncatedProfile w k * edgeEnergy (reducedWeight w B hb) g := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk'1
  have hU0 : (0 : ℝ) < U.card := by exact_mod_cast hU1
  have hM' : 1 ≤ (b : ℝ) / k' := by
    rw [le_div_iff₀ hk'0, one_mul]
    exact_mod_cast hk'b
  have hR := truncatedProfile_nonneg hw hc (by omega : k ≤ n) (by omega)
  set h : Fin b → ℝ := fun x => |g x| with hh
  have hh0 : ∀ x, 0 ≤ h x := fun x => abs_nonneg _
  have hsq : ∑ x, h x ^ 2 = ∑ x, g x ^ 2 := Finset.sum_congr rfl fun x _ => sq_abs _
  have hp0 : ∀ i : Fin b, (0 : ℝ) ≤ (b : ℝ)⁻¹ := fun _ => inv_nonneg.2 hb0.le
  have hp1 : ∑ _i : Fin b, (b : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hb0.ne']
  have hq0 : (0 : ℝ) < U.card / b := div_pos hU0 hb0
  have hq : (U.card : ℝ) / b ≤ 1 / 2 := by
    rw [div_le_iff₀ hb0]
    have : (2 : ℝ) * U.card ≤ b := by exact_mod_cast hU2
    linarith
  have hsupp : ∑ i, (if 0 < h i then (b : ℝ)⁻¹ else 0) ≤ U.card / b := by
    calc ∑ i, (if 0 < h i then (b : ℝ)⁻¹ else 0) ≤ ∑ i, (if i ∈ U then (b : ℝ)⁻¹ else 0) :=
          Finset.sum_le_sum fun i _ => by
            by_cases hi : i ∈ U
            · rw [ite_eq_left hi]
              split_ifs
              · exact le_rfl
              · exact inv_nonneg.2 hb0.le
            · have : h i = 0 := by simp only [hh, hgU i hi, abs_zero]
              rw [ite_eq_right hi, ite_eq_right (by rw [this]; exact lt_irrefl 0)]
      _ = U.card / b := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hlow := truncatedEnergy_ge_of_support hM' hp0 hp1 hh0 hq0 hq hsupp
  have hup := truncatedEnergy_reduced_le hw hc hk1 hk hM' hMM hb hb1 hh0
  have hE' : edgeEnergy (reducedWeight w B hb) h ≤ edgeEnergy (reducedWeight w B hb) g := by
    have := edgeEnergy_abs_le (w := reducedWeight w B hb)
      (fun i j => (isWeight_kronReduction hw B).2.2 _ _) g
    exact this
  have hl2 : l2Norm (fun _ : Fin b => (b : ℝ)⁻¹) h ^ 2 = (∑ x, g x ^ 2) / b := by
    rw [l2Norm_sq hp0, ← Finset.mul_sum, hsq, inv_mul_eq_div]
  rw [hl2] at hlow
  have hmin : log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) ≤
      1 + min (log (1 / (U.card / b))) (log ((b : ℝ) / k')) := by
    have hmax : (0 : ℝ) < max (k' : ℝ) (U.card : ℝ) := lt_of_lt_of_le hk'0 (le_max_left _ _)
    have h1 : log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) ≤ log (1 / (U.card / b)) := by
      rw [one_div_div]
      exact Real.log_le_log (div_pos hb0 hmax)
        (div_le_div_of_nonneg_left hb0.le hU0 (le_max_right _ _))
    have h2 : log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) ≤ log ((b : ℝ) / k') :=
      Real.log_le_log (div_pos hb0 hmax)
        (div_le_div_of_nonneg_left hb0.le hk'0 (le_max_left _ _))
    have := le_min h1 h2
    linarith
  have hS0 : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 := mul_le_mul_of_nonneg_left hmin (div_nonneg hS0 hb0.le)
  have h4 := mul_le_mul_of_nonneg_left hE' (by positivity : (0 : ℝ) ≤ 2556 * truncatedProfile w k)
  have key : (∑ x, g x ^ 2) / b * log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) / 50 ≤
      2556 * truncatedProfile w k * edgeEnergy (reducedWeight w B hb) g / b := by
    have h5 : (∑ x, g x ^ 2) / b * log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) / 50 ≤
        (∑ x, g x ^ 2) / b * (1 + min (log (1 / (U.card / b))) (log ((b : ℝ) / k'))) / 50 :=
      div_le_div_of_nonneg_right h3 (by norm_num)
    have h6 := div_le_div_of_nonneg_right h4 hb0.le
    linarith
  rw [div_le_div_iff₀ (by norm_num) hb0] at key
  have e : (∑ x, g x ^ 2) / b * log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) * b =
      log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) * ∑ x, g x ^ 2 := by
    field_simp
  rw [e] at key
  linarith

theorem truncatedProfile_reduced_le {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hc : IsConnectedWeight w) {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ n) {B : Finset (Fin n)}
    {b : ℕ} (hb : B.card = b) (hb2 : 2 ≤ b) {k' : ℕ} (hk'1 : 1 ≤ k') (hk'b : k' ≤ b)
    (hMM : (b : ℝ) / k' ≤ ((n : ℝ) / k) ^ 2) :
    truncatedProfile (reducedWeight w B hb) k' ≤ 127800 * truncatedProfile w k := by
  have hR := truncatedProfile_nonneg hw hc (by omega : k ≤ n) (by omega)
  have hw' : ∀ i j, 0 ≤ reducedWeight w B hb i j := fun i j =>
    (isWeight_kronReduction hw B).2.2 _ _
  refine truncatedProfile_le _ _ hb2 fun U hU1 hU2 => ?_
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 hU1
  have hlog := log_div_max_nonneg hk'b hU1
  have hl0 : 0 ≤ dirichletEigenvalue (reducedWeight w B hb) U :=
    le_dirichletEigenvalue hx₀ fun g _ _ =>
      div_nonneg (edgeEnergy_nonneg hw' g) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rcases hl0.eq_or_lt with h0 | hlam
  · rw [← h0, div_zero]
    exact mul_nonneg (by norm_num) hR
  rcases hR.eq_or_lt with hR0 | hRpos
  · have hind := log_mul_sum_sq_le_reduced hw hc hk1 hk hb (by omega) hk'1 hk'b hMM hU1 hU2
      (g := fun x => if x = x₀ then 1 else 0) fun x hx => by
        rw [ite_eq_right (fun h : x = x₀ => hx (h ▸ hx₀))]
    rw [← hR0] at hind
    simp only [mul_zero, zero_mul] at hind
    have hs : ∑ x : Fin b, (if x = x₀ then (1 : ℝ) else 0) ^ 2 = 1 := by simp
    rw [hs, mul_one] at hind
    rw [le_antisymm hind hlog, zero_div, ← hR0, mul_zero]
  · rw [div_le_iff₀ hlam]
    have hC : (0 : ℝ) < 127800 * truncatedProfile w k := mul_pos (by norm_num) hRpos
    have hle : log ((b : ℝ) / max (k' : ℝ) (U.card : ℝ)) / (127800 * truncatedProfile w k) ≤
        dirichletEigenvalue (reducedWeight w B hb) U :=
      le_dirichletEigenvalue hx₀ fun g hg hgU => by
        rw [div_le_div_iff₀ hC (sum_sq_pos hg)]
        have := log_mul_sum_sq_le_reduced hw hc hk1 hk hb (by omega) hk'1 hk'b hMM hU1 hU2 hgU
        linarith
    rw [div_le_iff₀ hC] at hle
    linarith

end

end B0167
