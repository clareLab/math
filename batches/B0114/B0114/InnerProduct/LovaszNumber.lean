module

public import B0114.InnerProduct.Lovasz
public import B0114.SignMatrix.Main

@[expose] public section

namespace B0114

open Finset Matrix

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem posSemidef_of_quadratic {B : Matrix V V ℝ} (hsymm : ∀ v w, B v w = B w v)
    (hq : ∀ x : V → ℝ, 0 ≤ ∑ v, ∑ w, B v w * x v * x w) : B.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · change Bᴴ = B
    ext v w
    rw [conjTranspose_apply, star_trivial, hsymm]
  · convert hq x using 1
    simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

theorem sum_ite_eq_mul_mul (c : ℝ) (x : V → ℝ) :
    ∑ v, ∑ w, c * (if v = w then 1 else 0) * x v * x w = c * ∑ v, x v ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [ite_eq_right (Ne.symm hw)]; ring)
    (fun hv => absurd (Finset.mem_univ v) hv), ite_eq_left rfl]
  ring

theorem sum_ite_eq_mul_trace (c : ℝ) (B : Matrix V V ℝ) :
    ∑ v, ∑ w, c * (if v = w then 1 else 0) * B v w = c * B.trace := by
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by rw [ite_eq_right (Ne.symm hw)]; ring)
    (fun hv => absurd (Finset.mem_univ v) hv), ite_eq_left rfl, Matrix.diag_apply]
  ring

theorem lovaszTheta_le_of_quadratic (G : SimpleGraph V) (A : Matrix V V ℝ) {z : ℝ}
    (hz : 0 ≤ z) (hA : ∀ v w, ¬ G.Adj v w → A v w = 1)
    (hq : ∀ x : V → ℝ, ∑ v, ∑ w, A v w * x v * x w ≤ z * ∑ v, x v ^ 2) :
    lovaszTheta G ≤ z := by
  refine Real.sSup_le ?_ hz
  rintro t ⟨B, hB, htr, hadj, rfl⟩
  have hsum : ∑ i, ∑ j, B i j = ∑ i, ∑ j, A i j * B i j := by
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases hc : G.Adj v w
    · rw [hadj v w hc, mul_zero]
    · rw [hA v w hc, one_mul]
  have hnn := sum_mul_nonneg_of_posSemidef hB
    (fun v w => z * (if v = w then 1 else 0) - A v w) fun x => by
      simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul_mul]
      linarith [hq x]
  simp only [sub_mul, Finset.sum_sub_distrib, sum_ite_eq_mul_trace, htr, mul_one] at hnn
  rw [hsum]
  linarith

theorem indepNum_le_of_quadratic (G : SimpleGraph V) (A : Matrix V V ℝ) {z : ℝ}
    (hz : 0 ≤ z) (hA : ∀ v w, ¬ G.Adj v w → A v w = 1)
    (hq : ∀ x : V → ℝ, ∑ v, ∑ w, A v w * x v * x w ≤ z * ∑ v, x v ^ 2) :
    (G.indepNum : ℝ) ≤ z := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  set g : V → ℝ := fun v => if v ∈ I then 1 else 0 with hg
  have hg2 : ∀ v, g v ^ 2 = g v := fun v => by
    by_cases hv : v ∈ I
    · simp only [hg, ite_eq_left hv]
      ring
    · simp only [hg, ite_eq_right hv]
      ring
  have hterm : ∀ v w, A v w * g v * g w = g v * g w := by
    intro v w
    by_cases hv : v ∈ I
    · by_cases hw : w ∈ I
      · have hnadj : ¬ G.Adj v w := by
          by_cases hvw : v = w
          · rw [hvw]
            exact G.irrefl
          · exact hI.isIndepSet hv hw hvw
        rw [hA v w hnadj, one_mul]
      · simp only [hg, ite_eq_right hw, mul_zero]
    · simp only [hg, ite_eq_right hv, mul_zero, zero_mul]
  have hsum : ∑ v, g v = I.card := by
    simp only [hg]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hq' := hq g
  simp only [hterm, hg2] at hq'
  rw [← Finset.sum_mul_sum, hsum] at hq'
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact hz
  · exact le_of_mul_le_mul_right hq' (by exact_mod_cast hpos)

theorem le_lovaszTheta (G : SimpleGraph V) (B : Matrix V V ℝ) (hB : B.PosSemidef)
    (htr : B.trace = 1) (hadj : ∀ i j, G.Adj i j → B i j = 0) :
    ∑ i, ∑ j, B i j ≤ lovaszTheta G := by
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨B, hB, htr, hadj, rfl⟩
  rintro t ⟨B', hB', htr', -, rfl⟩
  have := sum_le_card_mul_trace hB'
  rwa [htr', mul_one] at this

end General

section InnerProductGraph

variable {h : ℕ}

theorem cellVertex_r (r s : Fin h → ZMod 2) (a : ℤˣ) : (cellVertex h r s a).r = r := rfl

theorem cellVertex_s (r s : Fin h → ZMod 2) (a : ℤˣ) : (cellVertex h r s a).s = s := rfl

theorem cellVertex_a (r s : Fin h → ZMod 2) (a : ℤˣ) : (cellVertex h r s a).a = a := rfl

theorem cellVertex_b (r s : Fin h → ZMod 2) (a : ℤˣ) :
    (cellVertex h r s a).b = a⁻¹ * innerProductSign h r s := rfl

theorem sum_units_int {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    ∑ a, f a = f 1 + f (-1) := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Int.units_eq_one_or a
  rw [hu, Finset.sum_pair (units_ne_neg 1)]

theorem sum_signVertex {M : Type*} [AddCommMonoid M] (f : SignVertex (innerProductSign h) → M) :
    ∑ v, f v = ∑ r, ∑ s, (f (cellVertex h r s 1) + f (cellVertex h r s (-1))) := by
  let e : SignVertex (innerProductSign h) ≃ (Fin h → ZMod 2) × (Fin h → ZMod 2) × ℤˣ :=
    { toFun := fun v => (v.r, v.s, v.a)
      invFun := fun p => cellVertex h p.1 p.2.1 p.2.2
      left_inv := fun v => SignVertex.eq_of_r_s_a rfl rfl rfl
      right_inv := fun p => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ => sum_units_int _

theorem ite_ne_add_ite_ne_neg (c d : ℤˣ) :
    ((if c ≠ d then (1 : ℝ) else 0) + if c ≠ -d then 1 else 0) = 1 := by
  by_cases h1 : c = d
  · have h2 : c ≠ -d := by
      rw [h1]
      exact units_ne_neg d
    rw [ite_eq_right (not_not.mpr h1), ite_eq_left h2]
    ring
  · have h2 : c = -d := units_eq_of_ne_of_ne (Ne.symm h1) (units_ne_neg d)
    rw [ite_eq_left h1, ite_eq_right (not_not.mpr h2)]
    ring

theorem sum_cells_ite (f : (Fin h → ZMod 2) → (Fin h → ZMod 2) → ℝ) (r₀ : Fin h → ZMod 2) :
    ∑ r, ∑ s, (if r₀ = r then f r s else 0) = ∑ s, f r₀ s := by
  rw [Finset.sum_eq_single r₀
    (fun r _ hr => Finset.sum_eq_zero fun s _ => ite_eq_right (Ne.symm hr))
    (fun h' => absurd (Finset.mem_univ _) h')]
  exact Finset.sum_congr rfl fun s _ => ite_eq_left rfl

theorem sum_cells_ite' (f : (Fin h → ZMod 2) → (Fin h → ZMod 2) → ℝ) (s₀ : Fin h → ZMod 2) :
    ∑ r, ∑ s, (if s₀ = s then f r s else 0) = ∑ r, f r s₀ := by
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single s₀ (fun s _ hs => ite_eq_right (Ne.symm hs))
    (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left rfl]

theorem sum_const_cells (c : ℝ) : ∑ _s : Fin h → ZMod 2, c = 2 ^ h * c := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cells]

theorem sum_rowSwapMatrix (v : SignVertex (innerProductSign h)) :
    ∑ w, rowSwapMatrix h v w = 2 ^ h := by
  rw [sum_signVertex]
  have hcell : ∀ r s, rowSwapMatrix h v (cellVertex h r s 1) +
      rowSwapMatrix h v (cellVertex h r s (-1)) = if v.r = r then 1 else 0 := by
    intro r s
    simp only [rowSwapMatrix, cellVertex_r, cellVertex_a]
    by_cases hr : v.r = r
    · subst hr
      simp only [true_and, ite_true]
      exact ite_ne_add_ite_ne_neg v.a 1
    · simp only [hr, false_and, ite_false, add_zero]
  simp only [hcell]
  rw [sum_cells_ite (fun _ _ => 1) v.r, sum_const_cells, mul_one]

theorem sum_columnSwapMatrix (v : SignVertex (innerProductSign h)) :
    ∑ w, columnSwapMatrix h v w = 2 ^ h := by
  rw [sum_signVertex]
  have hcell : ∀ r s, columnSwapMatrix h v (cellVertex h r s 1) +
      columnSwapMatrix h v (cellVertex h r s (-1)) = if v.s = s then 1 else 0 := by
    intro r s
    simp only [columnSwapMatrix, cellVertex_s, cellVertex_b, inv_one, one_mul, inv_neg_one,
      neg_one_mul]
    by_cases hs : v.s = s
    · subst hs
      simp only [true_and, ite_true]
      exact ite_ne_add_ite_ne_neg v.b _
    · simp only [hs, false_and, ite_false, add_zero]
  simp only [hcell]
  rw [sum_cells_ite' (fun _ _ => 1) v.s, sum_const_cells, mul_one]

theorem sum_cellSwapMatrix (v : SignVertex (innerProductSign h)) :
    ∑ w, cellSwapMatrix h v w = 1 := by
  rw [sum_signVertex]
  have hcell : ∀ r s, cellSwapMatrix h v (cellVertex h r s 1) +
      cellSwapMatrix h v (cellVertex h r s (-1)) =
        if v.r = r then (if v.s = s then 1 else 0) else 0 := by
    intro r s
    simp only [cellSwapMatrix, cellVertex_r, cellVertex_s, cellVertex_a]
    by_cases hr : v.r = r
    · subst hr
      by_cases hs : v.s = s
      · subst hs
        simp only [true_and, ite_true]
        exact ite_ne_add_ite_ne_neg v.a 1
      · simp only [hs, false_and, and_false, ite_true, ite_false,
          add_zero]
    · simp only [hr, false_and, ite_false, add_zero]
  simp only [hcell]
  rw [sum_cells_ite (fun _ s => if v.s = s then 1 else 0) v.r, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _)]

theorem rowSwapMatrix_symm (v w : SignVertex (innerProductSign h)) :
    rowSwapMatrix h v w = rowSwapMatrix h w v := by
  simp only [rowSwapMatrix]
  exact if_congr ⟨fun e => ⟨e.1.symm, Ne.symm e.2⟩, fun e => ⟨e.1.symm, Ne.symm e.2⟩⟩ rfl rfl

theorem columnSwapMatrix_symm (v w : SignVertex (innerProductSign h)) :
    columnSwapMatrix h v w = columnSwapMatrix h w v := by
  simp only [columnSwapMatrix]
  exact if_congr ⟨fun e => ⟨e.1.symm, Ne.symm e.2⟩, fun e => ⟨e.1.symm, Ne.symm e.2⟩⟩ rfl rfl

theorem cellSwapMatrix_symm (v w : SignVertex (innerProductSign h)) :
    cellSwapMatrix h v w = cellSwapMatrix h w v := by
  simp only [cellSwapMatrix]
  exact if_congr ⟨fun e => ⟨e.1.symm, e.2.1.symm, Ne.symm e.2.2⟩,
    fun e => ⟨e.1.symm, e.2.1.symm, Ne.symm e.2.2⟩⟩ rfl rfl

theorem swapMatrices_eq_zero {v w : SignVertex (innerProductSign h)} (hc : ¬ v.Conflict w) :
    rowSwapMatrix h v w = 0 ∧ columnSwapMatrix h v w = 0 ∧ cellSwapMatrix h v w = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [rowSwapMatrix]
    exact ite_eq_right fun e => hc (Or.inl e)
  · simp only [columnSwapMatrix]
    exact ite_eq_right fun e => hc (Or.inr e)
  · simp only [cellSwapMatrix]
    exact ite_eq_right fun e => hc (Or.inl ⟨e.1, e.2.2⟩)

theorem thetaUpperMatrix_eq_one {v w : SignVertex (innerProductSign h)}
    (hc : ¬ v.Conflict w) : thetaUpperMatrix h v w = 1 := by
  obtain ⟨h1, h2, h3⟩ := swapMatrices_eq_zero hc
  simp only [thetaUpperMatrix, h1, h2, h3]
  ring

theorem sqrt_two_pow_pos (h : ℕ) : 0 < Real.sqrt (2 ^ h) := Real.sqrt_pos.mpr (by positivity)

theorem two_rpow_neg_half (h : ℕ) : (2 : ℝ) ^ (-(h : ℝ) / 2) = (Real.sqrt (2 ^ h))⁻¹ := by
  rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div]

theorem thetaUpper_bound_eq (h : ℕ) :
    (2 : ℝ) ^ h / 2 * (2 ^ h + Real.sqrt (2 ^ h)) =
      2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 := by
  rw [two_rpow_neg_half]
  have hs := sqrt_two_pow_pos h
  have hN : (2 : ℝ) ^ h = Real.sqrt (2 ^ h) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have h2 : (2 : ℝ) ^ (2 * h + 1) = 2 * ((2 : ℝ) ^ h) ^ 2 := by ring
  rw [h2]
  set s := Real.sqrt (2 ^ h)
  have hs0 : s ≠ 0 := hs.ne'
  rw [hN]
  field_simp
  ring

theorem lowerBound_eq (h : ℕ) :
    4 * (2 : ℝ) ^ h / (2 ^ h + Real.sqrt (2 ^ h)) = 4 / (1 + 2 ^ (-(h : ℝ) / 2)) := by
  rw [two_rpow_neg_half]
  have hs := sqrt_two_pow_pos h
  have hN : (2 : ℝ) ^ h = Real.sqrt (2 ^ h) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  set s := Real.sqrt (2 ^ h)
  have hs0 : s ≠ 0 := hs.ne'
  rw [hN]
  have hD1 : s ^ 2 + s ≠ 0 := (by nlinarith : 0 < s ^ 2 + s).ne'
  have hD2 : 1 + s⁻¹ ≠ 0 := (by have := inv_pos.mpr hs; linarith : 0 < 1 + s⁻¹).ne'
  field_simp

theorem card_signVertex_eq (h : ℕ) :
    (Fintype.card (SignVertex (innerProductSign h)) : ℝ) = 2 ^ (2 * h + 1) := by
  rw [card_signVertex, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

theorem indepNum_conflictGraph_le (h : ℕ) :
    ((conflictGraph (innerProductSign h)).indepNum : ℝ) ≤
      2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 := by
  rw [← thetaUpper_bound_eq]
  exact indepNum_le_of_quadratic _ (thetaUpperMatrix h) (by positivity)
    (fun v w hc => thetaUpperMatrix_eq_one hc) quad_thetaUpperMatrix_le

theorem lovaszTheta_conflictGraph_le (h : ℕ) :
    lovaszTheta (conflictGraph (innerProductSign h)) ≤
      2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 := by
  rw [← thetaUpper_bound_eq]
  exact lovaszTheta_le_of_quadratic _ (thetaUpperMatrix h) (by positivity)
    (fun v w hc => thetaUpperMatrix_eq_one hc) quad_thetaUpperMatrix_le

noncomputable def thetaLowerMatrix (h : ℕ) :
    Matrix (SignVertex (innerProductSign h)) (SignVertex (innerProductSign h)) ℝ :=
  fun v w => (2 ^ (2 * h + 1))⁻¹ * ((if v = w then 1 else 0) - cellSwapMatrix h v w +
    2 / (2 ^ h + Real.sqrt (2 ^ h)) * (rowSwapMatrix h v w + columnSwapMatrix h v w))

theorem quad_thetaLowerMatrix_nonneg (g : SignVertex (innerProductSign h) → ℝ) :
    0 ≤ ∑ v, ∑ w, thetaLowerMatrix h v w * g v * g w := by
  set β : ℝ := 2 / (2 ^ h + Real.sqrt (2 ^ h)) with hβ
  have hpt : ∀ v w, thetaLowerMatrix h v w * g v * g w = (2 ^ (2 * h + 1))⁻¹ *
      (1 * (if v = w then 1 else 0) * g v * g w - cellSwapMatrix h v w * g v * g w +
        β * (rowSwapMatrix h v w * g v * g w) + β * (columnSwapMatrix h v w * g v * g w)) := by
    intro v w
    simp only [thetaLowerMatrix, hβ]
    ring
  simp only [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_ite_eq_mul_mul, quad_rowSwap, quad_columnSwap, quad_cellSwap, sum_sq_eq_cell]
  have hkey := sum_sq_add_sum_sq_le (cellSignSum g)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  set P1 := ∑ r, (∑ s, cellSum g r s) ^ 2
  set Q1 := ∑ r, (∑ s, cellSignSum g r s) ^ 2
  set P2 := ∑ s, (∑ r, cellSum g r s) ^ 2
  set Q2 := ∑ s, (∑ r, character r s * cellSignSum g r s) ^ 2
  set PP := ∑ r, ∑ s, cellSum g r s ^ 2
  set QQ := ∑ r, ∑ s, cellSignSum g r s ^ 2
  have hP1 : 0 ≤ P1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP2 : 0 ≤ P2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := sqrt_two_pow_pos h
  have hD : 0 < (2 : ℝ) ^ h + Real.sqrt (2 ^ h) := by positivity
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβD : β * ((2 : ℝ) ^ h + Real.sqrt (2 ^ h)) = 2 := by
    rw [hβ, div_mul_cancel₀ _ hD.ne']
  have hmul : β * (Q1 + Q2) ≤ 2 * QQ :=
    calc β * (Q1 + Q2) ≤ β * (((2 : ℝ) ^ h + Real.sqrt (2 ^ h)) * QQ) :=
          mul_le_mul_of_nonneg_left hkey hβ0
      _ = 2 * QQ := by rw [← mul_assoc, hβD]
  refine mul_nonneg (by positivity) ?_
  nlinarith [mul_nonneg hβ0 hP1, mul_nonneg hβ0 hP2]

theorem thetaLowerMatrix_posSemidef (h : ℕ) : (thetaLowerMatrix h).PosSemidef := by
  refine posSemidef_of_quadratic (fun v w => ?_) quad_thetaLowerMatrix_nonneg
  have hvw : (if v = w then (1 : ℝ) else 0) = if w = v then 1 else 0 := by
    by_cases e : v = w
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  simp only [thetaLowerMatrix]
  rw [rowSwapMatrix_symm v w, columnSwapMatrix_symm v w, cellSwapMatrix_symm v w, hvw]

theorem trace_thetaLowerMatrix (h : ℕ) : (thetaLowerMatrix h).trace = 1 := by
  have hdiag : ∀ v, thetaLowerMatrix h v v = (2 ^ (2 * h + 1))⁻¹ := by
    intro v
    have hc : ¬ v.Conflict v := (conflictGraph (innerProductSign h)).irrefl
    obtain ⟨h1, h2, h3⟩ := swapMatrices_eq_zero hc
    simp only [thetaLowerMatrix, h1, h2, h3, ite_true]
    ring
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_signVertex_eq]
  exact mul_inv_cancel₀ (by positivity)

theorem sum_thetaLowerMatrix (h : ℕ) :
    ∑ v, ∑ w, thetaLowerMatrix h v w = 4 / (1 + 2 ^ (-(h : ℝ) / 2)) := by
  have hrow : ∀ v, ∑ w, thetaLowerMatrix h v w = (2 ^ (2 * h + 1))⁻¹ *
      (2 / (2 ^ h + Real.sqrt (2 ^ h)) * (2 * 2 ^ h)) := by
    intro v
    simp only [thetaLowerMatrix]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, sum_rowSwapMatrix, sum_columnSwapMatrix, sum_cellSwapMatrix,
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    ring
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_signVertex_eq]
  rw [← lowerBound_eq]
  have hs := sqrt_two_pow_pos h
  have hD : (2 : ℝ) ^ h + Real.sqrt (2 ^ h) ≠ 0 := by positivity
  field_simp
  ring

theorem lovaszTheta_compl_conflictGraph_ge (h : ℕ) :
    4 / (1 + 2 ^ (-(h : ℝ) / 2)) ≤ lovaszTheta (conflictGraph (innerProductSign h))ᶜ := by
  rw [← sum_thetaLowerMatrix h]
  refine le_lovaszTheta _ _ (thetaLowerMatrix_posSemidef h) (trace_thetaLowerMatrix h) ?_
  intro v w hadj
  rw [SimpleGraph.compl_adj] at hadj
  obtain ⟨h1, h2, h3⟩ := swapMatrices_eq_zero (h := h) hadj.2
  simp only [thetaLowerMatrix, h1, h2, h3, ite_eq_right hadj.1]
  ring

theorem innerProduct_indepNum_lovaszTheta_bounds :
    ∀ h : ℕ, 1 ≤ h →
      (conflictGraph (innerProductSign h))ᶜ.indepNum = 2 ∧
        ((conflictGraph (innerProductSign h)).indepNum : ℝ) ≤
          2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 ∧
        lovaszTheta (conflictGraph (innerProductSign h)) ≤
          2 ^ (2 * h + 1) * (1 + 2 ^ (-(h : ℝ) / 2)) / 4 ∧
        4 / (1 + 2 ^ (-(h : ℝ) / 2)) ≤ lovaszTheta (conflictGraph (innerProductSign h))ᶜ :=
  fun h _ =>
  ⟨indepNum_compl_conflictGraph h, indepNum_conflictGraph_le h, lovaszTheta_conflictGraph_le h,
    lovaszTheta_compl_conflictGraph_ge h⟩

end InnerProductGraph

end B0114
