module

public import B0077.Choi.Approximation

@[expose] public section

namespace B0150

open B0077 Matrix Finset

theorem exists_sum_productOperator_sample {n q : ℕ} {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (a : Ω → ℂ) {S : ℝ}
    (ha : ∀ ω, ‖a ω‖ = S) (V : Ω → Fin n → Matrix (Fin q) (Fin q) ℂ)
    (hV : ∀ ω i, V ω i ∈ unitaryGroup (Fin q) ℂ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (M : ℕ) (c : Fin M → ℂ) (V' : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ),
      (∀ t i, V' t i ∈ unitaryGroup (Fin q) ℂ) ∧ (M : ℝ) ≤ κ * S ^ 2 + 2 ∧
      ∑ t, ‖c t‖ = S ∧ (∀ s t, ‖c s‖ = ‖c t‖) ∧
      frobeniusNorm (∑ t, c t • productOperator (V' t) -
        ∑ ω, (w ω : ℂ) • (a ω • productOperator (V ω))) ^ 2 ≤ (q : ℝ) ^ n / κ := by
  set Z : Ω → Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ := fun ω => a ω • productOperator (V ω)
    with hZ
  have hZ2 : ∀ ω, frobeniusNorm (Z ω) ^ 2 ≤ S ^ 2 * (q : ℝ) ^ n := fun ω => by
    simp only [hZ]
    rw [frobeniusNorm_sq_smul, ha ω,
      frobeniusNorm_sq_of_mem_unitaryGroup (productOperator_mem_unitaryGroup (hV ω)),
      Fintype.card_fun, Fintype.card_fin]
    simp
  set M := ⌈κ * S ^ 2⌉₊ + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : κ * S ^ 2 ≤ M := by
    rw [hMdef]
    push_cast
    linarith [Nat.le_ceil (κ * S ^ 2)]
  have hM2 : (M : ℝ) ≤ κ * S ^ 2 + 2 := by
    rw [hMdef]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ κ * S ^ 2)]
  obtain ⟨γ, hγ⟩ := exists_sample_frobeniusNorm_le hw0 hw1 Z hZ2 hM
  refine ⟨M, fun t => (M : ℂ)⁻¹ * a (γ t), fun t => V (γ t), fun t i => hV (γ t) i, hM2,
    ?_, ?_, ?_⟩
  · calc ∑ t, ‖(M : ℂ)⁻¹ * a (γ t)‖ = ∑ _t : Fin M, (M : ℝ)⁻¹ * S :=
          sum_congr rfl fun t _ => by rw [norm_mul, ha, norm_inv, Complex.norm_natCast]
      _ = S := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  · intro s t
    rw [norm_mul, norm_mul, ha, ha]
  · have he : ∑ t, ((M : ℂ)⁻¹ * a (γ t)) • productOperator (V (γ t)) =
        (M : ℂ)⁻¹ • ∑ t, Z (γ t) := by
      rw [Finset.smul_sum]
      exact sum_congr rfl fun t _ => by simp only [hZ, smul_smul]
    rw [he]
    refine hγ.trans ?_
    rw [div_le_div_iff₀ hMpos hκ]
    have hq : (0 : ℝ) ≤ (q : ℝ) ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hM1 hq]

end B0150
