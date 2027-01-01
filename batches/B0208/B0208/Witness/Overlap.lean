module

public import B0208.Overlap.Block
public import B0208.UnitaryOverlap.Expansion
public import B0077.Determinant.Main

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208
open scoped ComplexOrder

variable {r K n : ℕ}

theorem norm_sum_sign_mul_selectedOperator_le_of_posSemidef {ι : Fin r × Fin r → Fin n}
    (hι : Function.Injective ι) {ξ : Fin r → Fin r → ℂ} (hξ : ∀ i k, ‖ξ i k‖ ≤ 1)
    {P G : Fin n → Matrix (Fin 2) (Fin 2) ℂ} (hP : ∀ q, P q ∈ unitaryGroup (Fin 2) ℂ)
    (hG : ∀ q, (1 - (G q)ᴴ * G q).PosSemidef) (π : Perm (Fin n)) :
    ‖∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ((∏ i, ξ i (σ i)) *
        ∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator G) y x) *
          selectedOperator ι P σ y x)‖ ≤ 2 ^ n * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by
  simp only [sum_star_mul_selectedOperator]
  exact norm_sum_sign_mul_overlapSum_le_of_sum_norm_sq_le hι π
    (fun q => sum_norm_sq_row_mul_conjTranspose_le (hP q) (hG q))
    (fun q => sum_norm_sq_col_mul_conjTranspose_le (hP q) (hG q)) hξ

theorem norm_overlap_determinantOperator_le_of_posSemidef (hn : K * (r * r) + K = n)
    (π : Perm (Fin n)) {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ q, (1 - (G q)ᴴ * G q).PosSemidef) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator G) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ n * (Real.sqrt K * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) / Real.sqrt r.factorial) := by
  set w : ℝ := 1 / (Real.sqrt K * Real.sqrt r.factorial) with hwdef
  have hw : 0 ≤ w := by
    rw [hwdef]
    positivity
  set Y := permutationOperator (q := 2) π * productOperator G
  have e : ∑ y, ∑ x, star (Y y x) * determinantOperator (r := r) hn y x =
      ∑ l : Fin K, (w : ℂ) * ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
        ((∏ _i : Fin r, (1 : ℂ)) * ∑ y, ∑ x, star (Y y x) *
          selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) := by
    rw [determinantOperator_eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.prod_const_one, one_mul]
    calc ∑ y, ∑ x, ∑ l : Fin K, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x)
        = ∑ y, ∑ l : Fin K, ∑ x, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ l : Fin K, ∑ y, ∑ x, ∑ σ : Perm (Fin r), star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) :=
          Finset.sum_comm
      _ = ∑ l : Fin K, ∑ σ : Perm (Fin r), ∑ y, ∑ x, star (Y y x) *
          (((Perm.sign σ : ℤ) : ℂ) * (w : ℂ) *
            selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x) := by
          exact Finset.sum_congr rfl fun l _ =>
            (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun σ _ =>
            Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          ring
  rw [e]
  have hterm : ∀ l : Fin K, ‖(w : ℂ) * ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
      ((∏ _i : Fin r, (1 : ℂ)) * ∑ y, ∑ x, star (Y y x) *
        selectedOperator (controlQubit hn l) (targetSiteFactor hn l) σ y x)‖ ≤
      w * (2 ^ n * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
    intro l
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (norm_sum_sign_mul_selectedOperator_le_of_posSemidef
      (ξ := fun _ _ => 1) (controlQubit_injective hn l) (fun _ _ => by simp)
      (targetSiteFactor_mem_unitaryGroup hn l) hG π) hw
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : (K : ℝ) * (w * (2 ^ n * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) =
      2 ^ n * ((K / Real.sqrt K) * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) / Real.sqrt r.factorial) := by
    rw [hwdef]
    ring
  rw [h1, Real.div_sqrt]

theorem norm_overlap_determinantOperator_pow_ten_le {r : ℕ}
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (π : Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) {G : Fin (r ^ 10 * (r ^ 2 + 1)) →
      Matrix (Fin 2) (Fin 2) ℂ} (hG : ∀ q, (1 - (G q)ᴴ * G q).PosSemidef) :
    ‖∑ y, ∑ x, star (determinantOperator (r := r) hn y x) *
      (permutationOperator (q := 2) π * productOperator G) y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) * (r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) /
        Real.sqrt r.factorial := by
  rw [norm_sum_star_mul_comm]
  refine (norm_overlap_determinantOperator_le_of_posSemidef hn π hG).trans (le_of_eq ?_)
  rw [sqrt_natCast_pow_ten]
  ring

theorem determinantOperator_eq_sum_productOperator {r : ℕ}
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    ∃ (c : Fin (r ^ 10 * r.factorial) → ℂ)
      (V : Fin (r ^ 10 * r.factorial) → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j i, V j i ∈ unitaryGroup (Fin 2) ℂ) ∧
      (∀ j, ‖c j‖ = 1 / ((r : ℝ) ^ 5 * Real.sqrt r.factorial)) ∧
      determinantOperator (r := r) hn = ∑ j, c j • productOperator (V j) := by
  have hcard : Fintype.card (Fin (r ^ 10) × Perm (Fin r)) = r ^ 10 * r.factorial := by
    simp [Fintype.card_perm]
  set e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => ((Perm.sign (e j).2 : ℤ) : ℂ) *
      ((1 / (Real.sqrt ((r ^ 10 : ℕ) : ℝ) * Real.sqrt r.factorial) : ℝ) : ℂ),
    fun j q => (if q ∈ selectedSet (controlQubit hn (e j).1) (e j).2 then pauliZ else 1) *
      targetSiteFactor hn (e j).1 q, ?_, ?_, ?_⟩
  · intro j i
    exact ite_pauliZ_mul_mem_unitaryGroup (targetSiteFactor_mem_unitaryGroup hn _ i) _
  · intro j
    rw [norm_mul, Complex.norm_real, sqrt_natCast_pow_ten]
    have hs : ‖((Perm.sign (e j).2 : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Perm.sign (e j).2) with h | h <;> simp [h]
    rw [hs, one_mul, Real.norm_of_nonneg (by positivity)]
  · rw [determinantOperator_eq_sum, ← Fintype.sum_prod_type']
    symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    rfl

end B0208
