module

public import B0198.Moment.Means.AxisPoints

@[expose] public section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset

variable {D : Datum}

theorem inverseSizeSum_axisList (n : ℕ) (ax : Fin n → Axis) :
    inverseSizeSum (axisList n ax) = ∑ i, inverseSize (ax i).carrier := by
  induction n with
  | zero => simp [inverseSizeSum, axisList]
  | succ n ih =>
    change inverseSize (ax 0).carrier + inverseSizeSum (axisList n fun i => ax i.succ) = _
    rw [ih, Fin.sum_univ_succ]

theorem inverseSize_paddedAxis (D : Datum) (X : ℕ) (c : ℤ) :
    inverseSize (paddedAxis D X c).carrier = ((paddedLength D X c : ℕ) : ℝ)⁻¹ := by
  show ((Fintype.card (Fin (paddedLength D X c)) : ℝ))⁻¹ = _
  rw [Fintype.card_fin]

theorem inverseSize_paddedAxis_le (D : Datum) (X : ℕ) (c : ℤ) (t : ℝ)
    (hb : 0 < Real.log (Real.log X)) (hc : 0 ≤ c) (ht : t ≤ cellLevel X c) :
    inverseSize (paddedAxis D X c).carrier ≤ Real.exp (-Real.exp t) := by
  rw [inverseSize_paddedAxis]
  set b := Real.log (Real.log X) with hbdef
  set Z := Real.exp (b ^ 8) with hZdef
  set ρ := 1 + Real.exp (-b) with hρdef
  have hZ : 1 < Z := by
    have h8 : 0 < b ^ 8 := by positivity
    have := Real.add_one_lt_exp h8.ne'
    linarith
  have hρ : 1 ≤ ρ := by
    have := Real.exp_pos (-b)
    linarith
  have hρc : 1 ≤ ρ ^ c := one_le_zpow₀ hρ hc
  have hY : 1 < Z * ρ ^ c := by nlinarith
  have h1 : Real.exp (Real.exp t) ≤ Z * ρ ^ c := by
    have ht' : t ≤ Real.log (Real.log (Z * ρ ^ c)) := ht
    have hl : 0 < Real.log (Z * ρ ^ c) := Real.log_pos hY
    rw [Real.le_log_iff_exp_le hl, Real.le_log_iff_exp_le (by linarith)] at ht'
    exact ht'
  have hd : (1 : ℝ) ≤ Module.finrank ℚ D.F := by exact_mod_cast Module.finrank_pos
  have h3 : Z * ρ ^ c ≤ 2 * (Module.finrank ℚ D.F : ℝ) * Z * ρ ^ (c + 1) := by
    rw [zpow_add_one₀ (by positivity : ρ ≠ 0)]
    have hZρ : 0 < Z * ρ ^ c := by positivity
    have h6 : 1 ≤ 2 * (Module.finrank ℚ D.F : ℝ) * ρ := by nlinarith
    calc Z * ρ ^ c = Z * ρ ^ c * 1 := (mul_one _).symm
      _ ≤ Z * ρ ^ c * (2 * (Module.finrank ℚ D.F : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left h6 hZρ.le
      _ = 2 * (Module.finrank ℚ D.F : ℝ) * Z * (ρ ^ c * ρ) := by ring
  have h4 : 2 * (Module.finrank ℚ D.F : ℝ) * Z * ρ ^ (c + 1) ≤
      (((⌈2 * (Module.finrank ℚ D.F : ℝ) * Z * ρ ^ (c + 1)⌉).toNat : ℕ) : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast Int.self_le_toNat _)
  have h5 : (((⌈2 * (Module.finrank ℚ D.F : ℝ) * Z * ρ ^ (c + 1)⌉).toNat : ℕ) : ℝ) ≤
      (paddedLength D X c : ℝ) := by
    simp only [paddedLength]
    exact_mod_cast le_max_right _ _
  have h2 : Z * ρ ^ c ≤ (paddedLength D X c : ℝ) := h3.trans (h4.trans h5)
  calc ((paddedLength D X c : ℕ) : ℝ)⁻¹ ≤ (Z * ρ ^ c)⁻¹ := inv_anti₀ (by linarith) h2
    _ ≤ (Real.exp (Real.exp t))⁻¹ := inv_anti₀ (Real.exp_pos _) h1
    _ = Real.exp (-Real.exp t) := (Real.exp_neg _).symm

theorem inverseSizeSum_prefixAxes_le (fr : CubeFrame D) (t : ℝ) (hb : 0 < Real.log (Real.log fr.X))
    (hc : ∀ i, 0 ≤ (fr.prefixRecords i).1) (ht : ∀ i, t ≤ cellLevel fr.X (fr.prefixRecords i).1) :
    inverseSizeSum fr.prefixAxes ≤ fr.k * Real.exp (-Real.exp t) := by
  unfold CubeFrame.prefixAxes
  rw [inverseSizeSum_axisList]
  calc ∑ i, inverseSize (paddedAxis D fr.X (fr.prefixRecords i).1).carrier
      ≤ ∑ _i : Fin fr.k, Real.exp (-Real.exp t) :=
        Finset.sum_le_sum fun i _ => inverseSize_paddedAxis_le D fr.X _ t hb (hc i) (ht i)
    _ = fr.k * Real.exp (-Real.exp t) := by simp

end B0198.Moment.Means
