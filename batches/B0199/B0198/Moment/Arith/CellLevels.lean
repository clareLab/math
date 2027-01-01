module

public import B0198.Moment.Arith.GridCells
public import B0198.Moment.Arith.MassBounds
public import B0198.Arithmetic.SharpIdealCount

@[expose] public section

namespace B0198.Moment.Arith

open B0198.Arithmetic B0198.Twists NumberField Finset Filter
open scoped Classical

theorem loglog_cell_bounds {Z ρ y : ℝ} (hZ : Real.exp 2 ≤ Z) (hρ : 1 < ρ) (hρ2 : ρ ≤ 2)
    (hy : Z < y) :
    Real.log (Real.log y) - 1 ≤
        Real.log (Real.log (Z * ρ ^ ⌊Real.log (y / Z) / Real.log ρ⌋)) ∧
      Real.log (Real.log (Z * ρ ^ ⌊Real.log (y / Z) / Real.log ρ⌋)) ≤ Real.log (Real.log y) := by
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 2) hZ
  obtain ⟨hc0, hw, hy'⟩ := cell_bounds hZ0 hρ hy
  set c := ⌊Real.log (y / Z) / Real.log ρ⌋
  set w := Z * ρ ^ c with hwdef
  have hρ0 : 0 < ρ := by linarith
  have hw1 : Z ≤ w := le_mul_of_one_le_right hZ0.le (one_le_zpow₀ hρ.le hc0)
  have hw0 : 0 < w := lt_of_lt_of_le hZ0 hw1
  have hlw : 2 ≤ Real.log w := by
    rw [Real.le_log_iff_exp_le hw0]
    linarith
  have hy0 : 0 < y := lt_of_lt_of_le hw0 hw
  have hy2 : y < 2 * w := by
    have e : Z * ρ ^ (c + 1) = w * ρ := by rw [hwdef, zpow_add_one₀ hρ0.ne']; ring
    rw [e] at hy'
    nlinarith
  have hl2 := Real.log_two_lt_d9
  have hlogy : Real.log y ≤ 2 * Real.log w := by
    have h1 := Real.log_le_log hy0 hy2.le
    rw [Real.log_mul two_ne_zero hw0.ne'] at h1
    linarith
  have hly0 : 0 < Real.log y := lt_of_lt_of_le (by linarith) (Real.log_le_log hw0 hw)
  constructor
  · have h1 := Real.log_le_log hly0 hlogy
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith
  · exact Real.log_le_log (by linarith) (Real.log_le_log hw0 hw)

section Levels

variable {F : Type} [Field F] [NumberField F]

noncomputable def cellIndex (Z ρ : ℝ) (p : PrimeIdeal F) : ℤ :=
  ⌊Real.log (primeNorm p / Z) / Real.log ρ⌋

noncomputable def loglogLevel (Z ρ : ℝ) (p : PrimeIdeal F) : ℝ :=
  if primeNorm p ≤ Z then Real.log (Real.log (primeNorm p))
  else Real.log (Real.log (Z * ρ ^ cellIndex Z ρ p))

theorem loglogLevel_bounds {Z ρ : ℝ} (hZ : Real.exp 2 ≤ Z) (hρ : 1 < ρ) (hρ2 : ρ ≤ 2)
    (p : PrimeIdeal F) :
    Real.log (Real.log (primeNorm p)) - 1 ≤ loglogLevel Z ρ p ∧
      loglogLevel Z ρ p ≤ Real.log (Real.log (primeNorm p)) := by
  unfold loglogLevel
  split_ifs with h
  · exact ⟨by linarith, le_rfl⟩
  · exact loglog_cell_bounds hZ hρ hρ2 (lt_of_not_ge h)

theorem cellIndex_bounds {Z ρ : ℝ} (hZ : 0 < Z) (hρ : 1 < ρ) {p : PrimeIdeal F}
    (hp : Z < primeNorm p) :
    0 ≤ cellIndex Z ρ p ∧ Z * ρ ^ cellIndex Z ρ p ≤ primeNorm p ∧
      primeNorm p < Z * ρ ^ (cellIndex Z ρ p + 1) :=
  cell_bounds hZ hρ hp

end Levels

variable (F : Type) [Field F] [NumberField F]

theorem card_idealsUpTo_sub_le : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ Y₁ Y₂ : ℝ, 1 ≤ Y₁ → Y₁ ≤ Y₂ →
    ((idealsUpTo F Y₂).card : ℝ) - (idealsUpTo F Y₁).card ≤
      κ * (Y₂ - Y₁) + 2 * C * Y₂ ^ (1 - 1 / (Module.finrank ℚ F : ℝ)) := by
  obtain ⟨κ, C, hκ, hC, h⟩ := sharpIdealCount F
  refine ⟨κ, C, hκ, hC, fun Y₁ Y₂ h1 h12 => ?_⟩
  have hn : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hθ : 0 ≤ 1 - 1 / (Module.finrank ℚ F : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hn
  have e1 := abs_le.mp (h Y₁ h1)
  have e2 := abs_le.mp (h Y₂ (h1.trans h12))
  have hm : Y₁ ^ (1 - 1 / (Module.finrank ℚ F : ℝ)) ≤ Y₂ ^ (1 - 1 / (Module.finrank ℚ F : ℝ)) :=
    Real.rpow_le_rpow (by linarith) h12 hθ
  nlinarith

theorem sum_inv_primeNorm_cell_le : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
    ∀ (P : Finset (PrimeIdeal F)) (Y ρ : ℝ), 2 ≤ Y → 1 ≤ ρ → ρ ≤ 2 →
      (∀ p ∈ P, Y ≤ primeNorm p ∧ primeNorm p < ρ * Y) →
      ∑ p ∈ P, (primeNorm p)⁻¹ ≤
        κ * (ρ - 1) + κ / Y + 4 * C * Y ^ (-1 / (Module.finrank ℚ F : ℝ)) := by
  obtain ⟨κ, C, hκ, hC, h⟩ := card_idealsUpTo_sub_le F
  refine ⟨κ, C, hκ, hC, fun P Y ρ hY hρ hρ2 hP => ?_⟩
  have hY0 : 0 < Y := by linarith
  have hn : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set θ := 1 - 1 / (Module.finrank ℚ F : ℝ) with hθdef
  have hθ0 : 0 ≤ θ := by
    rw [hθdef, sub_nonneg, div_le_one (by linarith)]
    exact hn
  have hθ1 : θ ≤ 1 := by
    rw [hθdef]
    have : 0 ≤ 1 / (Module.finrank ℚ F : ℝ) := by positivity
    linarith
  have hinj : Set.InjOn (fun p : PrimeIdeal F => supportIdeal {p}) (↑P : Set (PrimeIdeal F)) :=
    fun p _ q _ hpq => Finset.singleton_inj.mp (supportIdeal_injective hpq)
  have hnorm : ∀ p : PrimeIdeal F, idealNorm (supportIdeal {p}) = primeNorm p := fun p => by
    rw [norm_supportIdeal, Finset.prod_singleton]
  have himg : P.image (fun p => supportIdeal {p}) ⊆
      idealsUpTo F (ρ * Y) \ idealsUpTo F (Y - 1) := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    rw [Finset.mem_sdiff, mem_idealsUpTo (by positivity), mem_idealsUpTo (by linarith), hnorm]
    exact ⟨(hP p hp).2.le, by linarith [(hP p hp).1]⟩
  have hsub : idealsUpTo F (Y - 1) ⊆ idealsUpTo F (ρ * Y) := by
    intro I hI
    rw [mem_idealsUpTo (by linarith)] at hI
    rw [mem_idealsUpTo (by positivity)]
    nlinarith
  have hcard : (P.card : ℝ) ≤ κ * (ρ * Y - (Y - 1)) + 2 * C * (ρ * Y) ^ θ := by
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset hsub] at h1
    have h2 := h (Y - 1) (ρ * Y) (by linarith) (by nlinarith)
    have h3 : ((idealsUpTo F (Y - 1)).card : ℝ) ≤ (idealsUpTo F (ρ * Y)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h4 : (P.card : ℝ) ≤ ((idealsUpTo F (ρ * Y)).card : ℝ) - (idealsUpTo F (Y - 1)).card := by
      rw [← Nat.cast_sub (Finset.card_le_card hsub)]
      exact_mod_cast h1
    linarith
  have hterm : ∀ p ∈ P, (primeNorm p)⁻¹ ≤ Y⁻¹ := fun p hp =>
    inv_anti₀ hY0 (hP p hp).1
  have hsum : ∑ p ∈ P, (primeNorm p)⁻¹ ≤ P.card * Y⁻¹ := by
    have := Finset.sum_le_card_nsmul P _ _ hterm
    rwa [nsmul_eq_mul] at this
  have hρθ : ρ ^ θ ≤ 2 := by
    calc ρ ^ θ ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ hθ1
      _ = ρ := Real.rpow_one ρ
      _ ≤ 2 := hρ2
  have hYθ : Y ^ θ * Y⁻¹ = Y ^ (-1 / (Module.finrank ℚ F : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hY0, hθdef]
    congr 1
    ring
  have hρY : (ρ * Y) ^ θ = ρ ^ θ * Y ^ θ := Real.mul_rpow (by linarith) hY0.le
  have hYθ0 : 0 ≤ Y ^ θ * Y⁻¹ := by positivity
  calc ∑ p ∈ P, (primeNorm p)⁻¹ ≤ P.card * Y⁻¹ := hsum
    _ ≤ (κ * (ρ * Y - (Y - 1)) + 2 * C * (ρ * Y) ^ θ) * Y⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hY0.le)
    _ = κ * (ρ - 1) + κ / Y + 2 * C * ρ ^ θ * (Y ^ θ * Y⁻¹) := by
        rw [hρY]
        field_simp
        ring
    _ ≤ κ * (ρ - 1) + κ / Y + 2 * C * 2 * (Y ^ θ * Y⁻¹) := by gcongr
    _ = κ * (ρ - 1) + κ / Y + 4 * C * Y ^ (-1 / (Module.finrank ℚ F : ℝ)) := by
        rw [hYθ]
        ring

end B0198.Moment.Arith
