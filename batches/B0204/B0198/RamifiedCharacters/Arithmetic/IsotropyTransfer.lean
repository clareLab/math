module

public import B0198.RamifiedCharacters.Arithmetic.CoboundaryDivision
public import B0198.RamifiedCharacters.Algebra.LatticeComparison

public section

namespace B0198.RamifiedCharacters

theorem reduction_coe (k : ℕ) (x : ℤ_[2]) :
    reduction k (x : ℚ_[2]) = PadicInt.toZModPow k x := by
  unfold reduction
  have h : ‖(x : ℚ_[2])‖ ≤ 1 := x.norm_le_one
  rw [dite_eq_left h]
  rfl

theorem isotropy_transfer : Statements.IsotropyTransfer := by
  intro F Ω _ _ _ _ _ D n σ β Z M M' c c' T T' hc hσ hint hiso u hu w hw hu' hw' k hk
  by_cases hc' : c' = 0
  · refine ⟨0, IsLocallyConstant.const 0, fun g h => ?_⟩
    rw [hc', zero_mul, ← PadicInt.coe_zero, reduction_coe, map_zero]
    simp
  have n2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := by simpa using Padic.norm_p (p := 2)
  obtain ⟨a0, ha0⟩ := lattice_comparison 2 n M M'
  have cpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have cpos' : 0 < ‖c'‖ := norm_pos_iff.mpr hc'
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos cpos' cpos) (by norm_num : (2⁻¹ : ℝ) < 1)
  set a := a0 + j with ha
  have hscale : ∀ x ∈ T, ∀ r : ℚ_[2], ‖r‖ ≤ 1 → r • x ∈ T := by
    rintro _ ⟨s, hs, rfl⟩ r hr
    refine ⟨r • s, fun i => ?_, map_smul M r s⟩
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc ‖r‖ * ‖s i‖ ≤ 1 * 1 := mul_le_mul hr (hs i) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hT (x : Fin n → ℚ_[2]) (hx : x ∈ T') : (2 : ℚ_[2]) ^ a • x ∈ T := by
    have h0 := ha0 x hx
    simp only [Nat.cast_ofNat] at h0
    rw [ha, pow_add, mul_comm, mul_smul]
    refine hscale _ h0 _ ?_
    rw [norm_pow, n2]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  let lam : ℚ_[2] := c * ((2 : ℚ_[2]) ^ a * (2 : ℚ_[2]) ^ a) / c'
  have lam0 : lam ≠ 0 := div_ne_zero (mul_ne_zero hc
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero))) hc'
  have lam1 : ‖lam‖ ≤ 1 := by
    simp only [lam]
    rw [norm_div, norm_mul, norm_mul, norm_pow, n2, div_le_one cpos']
    have h1 : (2⁻¹ : ℝ) ^ a ≤ (2⁻¹) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    have h2 : (2⁻¹ : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (2⁻¹ : ℝ) ^ j * ‖c‖ < ‖c'‖ := (lt_div_iff₀ cpos).mp hj
    calc ‖c‖ * ((2⁻¹ : ℝ) ^ a * (2⁻¹) ^ a) ≤ ‖c‖ * ((2⁻¹) ^ j * 1) := by gcongr
      _ ≤ ‖c'‖ := by linarith
  let Λ : ℤ_[2] := ⟨lam, lam1⟩
  have Λ0 : Λ ≠ 0 := fun h => lam0 (congrArg Subtype.val h)
  have hΛ := PadicInt.unitCoeff_spec Λ0
  simp only [Nat.cast_ofNat] at hΛ
  set μ := PadicInt.unitCoeff Λ0 with hμ
  set v := Λ.valuation with hv
  have hy (g h : D) : ‖c' * β (u g) (σ g (w h))‖ ≤ 1 := hint _ (hu' g) _ (hσ g _ (hw' h))
  let ŷ : D → D → ℤ_[2] := fun g h => ⟨c' * β (u g) (σ g (w h)), hy g h⟩
  let Y : D → D → ℤ_[2] := fun g h => (μ : ℤ_[2]) * ŷ g h
  have ident (g h : D) : c * β (((2 : ℚ_[2]) ^ a • u) g) (σ g (((2 : ℚ_[2]) ^ a • w) h)) =
      (((2 : ℤ_[2]) ^ v * Y g h : ℤ_[2]) : ℚ_[2]) := by
    have e1 : ((2 : ℤ_[2]) ^ v * Y g h : ℤ_[2]) = Λ * ŷ g h := by
      simp only [Y]
      rw [hΛ]
      ring
    rw [e1, PadicInt.coe_mul]
    change _ = lam * (c' * β (u g) (σ g (w h)))
    simp only [lam, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hc']
    ring
  obtain ⟨b, hb, hbe⟩ := hiso _ (Z.smul_mem ((2 : ℚ_[2]) ^ a) hu) _
    (Z.smul_mem ((2 : ℚ_[2]) ^ a) hw)
    (fun d => hT _ (hu' d)) (fun d => hT _ (hw' d)) (v + k) (by omega)
  obtain ⟨c0, hc0l, hc0⟩ := coboundary_division F Ω D v k Y b hb (fun g h => by
    rw [← reduction_coe, ← ident]
    exact hbe g h)
  refine ⟨fun g => PadicInt.toZModPow k ((μ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c0 g,
    hc0l.comp (fun z => PadicInt.toZModPow k ((μ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * z), fun g h => ?_⟩
  have e2 : c' * β (u g) (σ g (w h)) = ((ŷ g h : ℤ_[2]) : ℚ_[2]) := rfl
  have e3 : ŷ g h = ((μ⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * Y g h := by
    simp only [Y]
    rw [Units.inv_mul_cancel_left]
  rw [e2, reduction_coe, e3, map_mul, hc0 g h]
  ring

end B0198.RamifiedCharacters
