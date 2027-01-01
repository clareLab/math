module

public import B0199.Moment.Means.PaddedTuples
public import B0199.Moment.Means.ShapeGrid

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment B0199.Moment.Cube

def cellNormAt (H : ℝ) (k : ℤ) : ℝ :=
  Real.exp (Real.log (Real.log H) ^ 8) * (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ k

theorem cellNormAt_pos (H : ℝ) (k : ℤ) : 0 < cellNormAt H k :=
  mul_pos (Real.exp_pos _) (zpow_pos (by positivity) _)

theorem cellNormAt_mono (H : ℝ) {k k' : ℤ} (h : k ≤ k') : cellNormAt H k ≤ cellNormAt H k' :=
  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀
    (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]) h) (Real.exp_pos _).le

theorem cellNormAt_succ_le (H : ℝ) (k : ℤ) : cellNormAt H (k + 1) ≤ 2 * cellNormAt H k := by
  unfold cellNormAt
  have hρ : 0 < 1 + Real.exp (-Real.log (Real.log H) ^ 2) := by positivity
  have hρ2 : 1 + Real.exp (-Real.log (Real.log H) ^ 2) ≤ 2 := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (Real.log (Real.log H))))
    linarith
  rw [zpow_add_one₀ hρ.ne']
  have hm := mul_pos (Real.exp_pos (Real.log (Real.log H) ^ 8)) (zpow_pos hρ k)
  nlinarith

variable {D : Datum} {m : ℕ}

theorem candP_bounds {H : ℝ} {e : GridRecord D m} {q : PrimeIdeal D.F} (hq : q ∈ candP D m H e) :
    cellNormAt H e.1 ≤ primeNorm q ∧ primeNorm q < cellNormAt H (e.1 + 1) := by
  obtain ⟨-, -, hZ', hc', -⟩ := hq
  set Z := Real.exp (Real.log (Real.log H) ^ 8) with hZdef
  set ρ := 1 + Real.exp (-Real.log (Real.log H) ^ 2) with hρdef
  have hZ : Z < primeNorm q := hZ'
  have hc : ⌊Real.log (primeNorm q / Z) / Real.log ρ⌋ = e.1 := hc'
  have hρ : 1 < ρ := by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]
  have hZ0 : 0 < Z := Real.exp_pos _
  refine ⟨?_, norm_lt_of_cell hZ0 hρ hZ hc⟩
  have hl : 0 < Real.log ρ := Real.log_pos hρ
  have h1 : (e.1 : ℝ) ≤ Real.log (primeNorm q / Z) / Real.log ρ := by
    have := Int.floor_le (Real.log (primeNorm q / Z) / Real.log ρ)
    rw [hc] at this
    exact this
  have h2 : Real.log (ρ ^ e.1) ≤ Real.log (primeNorm q / Z) := by
    rw [Real.log_zpow]
    rwa [le_div_iff₀ hl] at h1
  have hyZ : 0 < primeNorm q / Z := div_pos (hZ0.trans hZ) hZ0
  have h3 := (Real.log_le_log_iff (zpow_pos (by linarith) _) hyZ).mp h2
  unfold cellNormAt
  rw [le_div_iff₀ hZ0, mul_comm] at h3
  exact h3

theorem one_lt_cellNormAt {H : ℝ} (hb : 0 < Real.log (Real.log H)) {k : ℤ} (hk : 0 ≤ k) :
    1 < cellNormAt H k := by
  unfold cellNormAt
  have hZ : 1 < Real.exp (Real.log (Real.log H) ^ 8) := by
    have h8 := pow_pos hb 8
    have := Real.add_one_lt_exp h8.ne'
    linarith
  have hρ : 1 ≤ (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ k :=
    one_le_zpow₀ (by linarith [Real.exp_pos (-Real.log (Real.log H) ^ 2)]) hk
  nlinarith

theorem cellLevel_eq (H : ℝ) (k : ℤ) : cellLevel H k = Real.log (Real.log (cellNormAt H k)) :=
  rfl

theorem cellNormAt_eq_exp {H : ℝ} (hb : 0 < Real.log (Real.log H)) {k : ℤ} (hk : 0 ≤ k) :
    cellNormAt H k = Real.exp (Real.exp (cellLevel H k)) := by
  have h1 := one_lt_cellNormAt hb hk
  rw [cellLevel_eq, Real.exp_log (Real.log_pos h1), Real.exp_log (by linarith)]

theorem le_paddedLength (D : Datum) (H : ℝ) (k : ℤ) :
    2 * (Module.finrank ℚ D.F : ℝ) * cellNormAt H (k + 1) ≤ paddedLength D H k := by
  set x := 2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log H) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (k + 1) with hx
  have e : 2 * (Module.finrank ℚ D.F : ℝ) * cellNormAt H (k + 1) = x := by
    unfold cellNormAt
    rw [hx]
    ring
  rw [e]
  show x ≤ ((max 1 (⌈x⌉).toNat : ℕ) : ℝ)
  have h1 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
  have h2 : (⌈x⌉ : ℝ) ≤ (((⌈x⌉).toNat : ℕ) : ℝ) := by exact_mod_cast Int.self_le_toNat ⌈x⌉
  have h3 : (((⌈x⌉).toNat : ℕ) : ℝ) ≤ ((max 1 (⌈x⌉).toNat : ℕ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  linarith

theorem paddedLength_le (D : Datum) (H : ℝ) (k : ℤ) :
    (paddedLength D H k : ℝ) ≤ 2 * (Module.finrank ℚ D.F : ℝ) * cellNormAt H (k + 1) + 1 := by
  set x := 2 * (Module.finrank ℚ D.F : ℝ) * Real.exp (Real.log (Real.log H) ^ 8) *
    (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ (k + 1) with hx
  have e : 2 * (Module.finrank ℚ D.F : ℝ) * cellNormAt H (k + 1) = x := by
    unfold cellNormAt
    rw [hx]
    ring
  rw [e]
  show ((max 1 (⌈x⌉).toNat : ℕ) : ℝ) ≤ x + 1
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : (0 : ℝ) ≤ Module.finrank ℚ D.F := Nat.cast_nonneg _
    positivity
  have hc : (⌈x⌉ : ℝ) < x + 1 := Int.ceil_lt_add_one x
  have hcn : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx0
  rcases le_total 1 (⌈x⌉).toNat with h | h
  · rw [max_eq_right h]
    have : (((⌈x⌉).toNat : ℕ) : ℝ) = (⌈x⌉ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hcn
    linarith
  · rw [max_eq_left h]
    push_cast
    linarith

theorem window_inl (m : ℕ) (i : Fin (m - 2)) (b : ℝ) :
    window m (.inl i) b = (b ^ (0.35 : ℝ) + (i : ℕ) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) /
      ((m - 2 : ℕ) : ℝ)), b ^ (0.35 : ℝ) + ((i : ℕ) + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) /
      ((m - 2 : ℕ) : ℝ))) := by
  unfold window windowList
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, i.isLt]

theorem window_posA (m : ℕ) (b : ℝ) :
    window m (posA m) b = (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ)) := by
  unfold window windowList posA
  simp [List.getD_eq_getElem?_getD]

theorem window_posB (m : ℕ) (b : ℝ) :
    window m (posB m) b = (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ)) := by
  unfold window windowList posB
  simp [List.getD_eq_getElem?_getD]

variable {d : LowDatum D}

theorem firstEligible_levels {fr : Shape D d m} {ℓ : fr.StrictLabel 2}
    (hfirst : fr.IsFirstEligible ℓ) :
    (∀ i : Fin (m - 2), Real.log (Real.log fr.H) ^ (0.35 : ℝ) + (i : ℕ) *
        ((Real.log (Real.log fr.H) ^ (0.45 : ℝ) - Real.log (Real.log fr.H) ^ (0.35 : ℝ)) /
          ((m - 2 : ℕ) : ℝ)) ≤ cellLevel fr.H (fr.prefixRecords i).1 ∧
      cellLevel fr.H (fr.prefixRecords i).1 < Real.log (Real.log fr.H) ^ (0.35 : ℝ) +
        ((i : ℕ) + 1) * ((Real.log (Real.log fr.H) ^ (0.45 : ℝ) -
          Real.log (Real.log fr.H) ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ))) ∧
    (Real.log (Real.log fr.H) ^ (0.72 : ℝ) ≤ cellLevel fr.H fr.recordA.1 ∧
      cellLevel fr.H fr.recordA.1 < Real.log (Real.log fr.H) ^ (0.76 : ℝ)) ∧
    (Real.log (Real.log fr.H) ^ (0.84 : ℝ) ≤ cellLevel fr.H fr.recordB.1 ∧
      cellLevel fr.H fr.recordB.1 < Real.log (Real.log fr.H) ^ (0.9 : ℝ)) := by
  obtain ⟨hpre, hend, -⟩ := hfirst
  obtain ⟨-, -, hA, hB, -⟩ := hend
  refine ⟨fun i => ?_, ?_, ?_⟩
  · obtain ⟨⟨-, -, hw⟩, -⟩ := hpre i
    simp only [Shape.InWindow, window_inl] at hw
    exact hw
  · simp only [Shape.InWindow, window_posA] at hA
    exact hA
  · simp only [Shape.InWindow, window_posB] at hB
    exact hB

end B0199.Moment.Means
