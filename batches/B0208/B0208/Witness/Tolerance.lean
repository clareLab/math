module

public import B0208.Witness.Overlap
public import B0208.Statements.Main
public import B0077.Choi.PairVector
public import B0150.Cost.Main

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208
open scoped ComplexOrder

theorem frobeniusNorm_sq_productOperator_le {n : ℕ} {G : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ q, (1 - (G q)ᴴ * G q).PosSemidef) :
    frobeniusNorm (productOperator G) ^ 2 ≤ 2 ^ n := by
  rw [frobeniusNorm_sq]
  simp only [productOperator, norm_prod, ← Finset.prod_pow]
  calc ∑ y : Fin n → Fin 2, ∑ x : Fin n → Fin 2, ∏ i, ‖G i (y i) (x i)‖ ^ 2
      = ∑ y : Fin n → Fin 2, ∏ i, ∑ b, ‖G i (y i) b‖ ^ 2 :=
        Finset.sum_congr rfl fun y _ => (Fintype.prod_sum fun i b => ‖G i (y i) b‖ ^ 2).symm
    _ = ∏ i, ∑ a, ∑ b, ‖G i a b‖ ^ 2 := (Fintype.prod_sum fun i a => ∑ b, ‖G i a b‖ ^ 2).symm
    _ ≤ ∏ _i : Fin n, (2 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        fun i _ => frobeniusNorm_sq_le_of_posSemidef (hG i)
    _ = 2 ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem frobeniusNorm_sum_smul_le {n m : ℕ} (π : Fin m → Perm (Fin n)) (c : Fin m → ℂ)
    {G : Fin m → Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) :
    frobeniusNorm (∑ j, c j • (permutationOperator (q := 2) (π j) * productOperator (G j))) ≤
      (∑ j, ‖c j‖) * Real.sqrt (2 ^ n) := by
  refine (B0150.frobeniusNorm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [B0150.frobeniusNorm_smul, frobeniusNorm_permutationOperator_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _)]
  exact Real.sqrt_le_sqrt (frobeniusNorm_sq_productOperator_le (hG j))

theorem frobeniusNorm_sq_of_mem_unitaryGroup_qubits {n : ℕ}
    {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ} (hU : U ∈ unitaryGroup _ ℂ) :
    frobeniusNorm U ^ 2 = 2 ^ n := by
  rw [frobeniusNorm_sq_of_mem_unitaryGroup hU]
  simp

theorem one_sub_le_sum_norm {n m : ℕ} {U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hU : U ∈ unitaryGroup _ ℂ) (π : Fin m → Perm (Fin n)) (c : Fin m → ℂ)
    {G : Fin m → Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef) {ε : ℝ}
    (hΦ : frobeniusNorm (U - ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
      Real.sqrt (2 ^ n) ≤ ε) :
    1 - ε ≤ ∑ j, ‖c j‖ := by
  set Φ := ∑ j, c j • (permutationOperator (q := 2) (π j) * productOperator (G j))
  have hs : 0 < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hUn : frobeniusNorm U = Real.sqrt (2 ^ n) := by
    rw [← Real.sqrt_sq (frobeniusNorm_nonneg U), frobeniusNorm_sq_of_mem_unitaryGroup_qubits hU]
  have h1 : frobeniusNorm U ≤ frobeniusNorm (U - Φ) + frobeniusNorm Φ := by
    have := frobeniusNorm_add_le (U - Φ) Φ
    rwa [sub_add_cancel] at this
  have h2 := frobeniusNorm_sum_smul_le π c hG
  rw [div_le_iff₀ hs] at hΦ
  rw [hUn] at h1
  by_contra h
  have h3 : 0 < Real.sqrt (2 ^ n) * (1 - ε - ∑ j, ‖c j‖) := mul_pos hs (by linarith)
  nlinarith

theorem re_sum_star_determinantOperator_mul_ge {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (1 - ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10)) ≤
      (∑ y, ∑ x, star (determinantOperator (r := r) hn y x) * determinantUnitary hn y x).re := by
  rw [sum_star_determinantOperator_mul hn, Complex.ofReal_re]
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have h := sum_sqrt_meanSquare_ge (r := r) hK
  have hM2 := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have e : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) = 2 ^ (r ^ 10) * (2 ^ (r * r)) ^ (r ^ 10) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 10 := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  have : (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * (r : ℝ) ^ 10) ≤
      ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) := div_le_div_of_nonneg_right hM2 hpos.le
  linarith

theorem frobeniusNorm_sub_sq_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    frobeniusNorm (A - B) ^ 2 =
      frobeniusNorm A ^ 2 + frobeniusNorm B ^ 2 - 2 * (∑ y, ∑ x, star (B y x) * A y x).re := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sub_apply, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub,
    Complex.star_def, mul_comm (starRingEnd ℂ (B y x))]

theorem coefficient_sum_ge {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) {ε : ℝ} {m : ℕ}
    (π : Fin m → Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (c : Fin m → ℂ)
    {G : Fin m → Fin (r ^ 10 * (r ^ 2 + 1)) → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ j i, (1 - (G j i)ᴴ * G j i).PosSemidef)
    (hΦ : frobeniusNorm (determinantUnitary hn -
        ∑ j, c j • (permutationOperator (π j) * productOperator (G j))) /
      Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ ε) :
    (1 - ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) - ε) * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤ ∑ j, ‖c j‖ := by
  set U := determinantUnitary (r := r) hn
  set W := determinantOperator (r := r) hn
  set Φ := ∑ j, c j • (permutationOperator (q := 2) (π j) * productOperator (G j))
  set κ : ℝ := ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10)
  set δ : ℝ := (r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) / Real.sqrt r.factorial
  have hN : (0 : ℝ) < 2 ^ (r ^ 10 * (r ^ 2 + 1)) := by positivity
  have hsN : (0 : ℝ) < Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := Real.sqrt_pos.mpr hN
  have hF : (0 : ℝ) < Real.sqrt r.factorial :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hP : (0 : ℝ) < (r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by positivity
  have hlow : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (1 - κ) ≤ ‖∑ y, ∑ x, star (W y x) * U y x‖ :=
    (re_sum_star_determinantOperator_mul_ge hr hn).trans (Complex.re_le_norm _)
  have hUΦ : frobeniusNorm (U - Φ) ≤ ε * Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := by
    rw [div_le_iff₀ hsN] at hΦ
    exact hΦ
  have hfW := frobeniusNorm_determinantOperator hr hn
  have hsub : ∑ y, ∑ x, star (W y x) * (U - Φ) y x =
      ∑ y, ∑ x, star (W y x) * U y x - ∑ y, ∑ x, star (W y x) * Φ y x := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hΦexp : ∑ y, ∑ x, star (W y x) * Φ y x = ∑ j, c j * ∑ y, ∑ x,
      star (W y x) * (permutationOperator (q := 2) (π j) * productOperator (G j)) y x := by
    simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ j, ‖∑ y, ∑ x, star (W y x) *
      (permutationOperator (q := 2) (π j) * productOperator (G j)) y x‖ ≤
        2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ := by
    intro j
    refine (norm_overlap_determinantOperator_pow_ten_le hn (π j) (hG j)).trans (le_of_eq ?_)
    simp only [δ]
    ring
  have hΦb : ‖∑ y, ∑ x, star (W y x) * Φ y x‖ ≤
      (∑ j, ‖c j‖) * (2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ) := by
    rw [hΦexp, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
  have hCS : ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ ≤ 2 ^ (r ^ 10 * (r ^ 2 + 1)) * ε := by
    refine (norm_sum_star_mul_le_frobeniusNorm W (U - Φ)).trans ?_
    rw [hfW]
    calc Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * frobeniusNorm (U - Φ) ≤
        Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * (ε * Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1)))) :=
          mul_le_mul_of_nonneg_left hUΦ hsN.le
      _ = 2 ^ (r ^ 10 * (r ^ 2 + 1)) * ε := by
          rw [mul_comm ε, ← mul_assoc, Real.mul_self_sqrt hN.le]
  have htri : ‖∑ y, ∑ x, star (W y x) * U y x‖ ≤
      ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ + ‖∑ y, ∑ x, star (W y x) * Φ y x‖ := by
    have : ∑ y, ∑ x, star (W y x) * U y x = ∑ y, ∑ x, star (W y x) * (U - Φ) y x +
        ∑ y, ∑ x, star (W y x) * Φ y x := by rw [hsub]; ring
    rw [this]
    exact norm_add_le _ _
  have hkey : 1 - κ - ε ≤ δ * ∑ j, ‖c j‖ := by
    have h := hlow.trans (htri.trans (add_le_add hCS hΦb))
    have h' : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (1 - κ - ε) ≤
        (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (δ * ∑ j, ‖c j‖) := by nlinarith
    exact le_of_mul_le_mul_left h' hN
  rw [div_le_iff₀ hP]
  have e : δ * (∑ j, ‖c j‖) * Real.sqrt r.factorial =
      (∑ j, ‖c j‖) * ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) := by
    simp only [δ]
    field_simp
  calc (1 - κ - ε) * Real.sqrt r.factorial ≤ δ * (∑ j, ‖c j‖) * Real.sqrt r.factorial :=
        mul_le_mul_of_nonneg_right hkey hF.le
    _ = _ := e

theorem frobeniusNorm_determinantUnitary_sub_le {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    frobeniusNorm (determinantUnitary hn - determinantOperator (r := r) hn) /
      Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤ ((r : ℝ) + 1) / (r : ℝ) ^ 5 := by
  have hN : (0 : ℝ) < 2 ^ (r ^ 10 * (r ^ 2 + 1)) := by positivity
  have hsN : (0 : ℝ) < Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := Real.sqrt_pos.mpr hN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hre := re_sum_star_determinantOperator_mul_ge hr hn
  have hUn := frobeniusNorm_sq_of_mem_unitaryGroup_qubits (determinantUnitary_mem_unitaryGroup hn)
  have hfW := frobeniusNorm_determinantOperator hr hn
  have hsq : frobeniusNorm (determinantUnitary hn - determinantOperator (r := r) hn) ^ 2 ≤
      (Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * (((r : ℝ) + 1) / (r : ℝ) ^ 5)) ^ 2 := by
    rw [frobeniusNorm_sub_sq_eq, hUn, hfW, mul_pow, Real.sq_sqrt hN.le, div_pow]
    have e : ((r : ℝ) ^ 5) ^ 2 = (r : ℝ) ^ 10 := by ring
    rw [e]
    have e2 : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (((r : ℝ) + 1) ^ 2 / (r : ℝ) ^ 10) =
        2 * ((2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10))) := by
      field_simp
    rw [e2]
    nlinarith
  have h := B0150.frobeniusNorm_le_of_sq_le (by positivity) hsq
  rw [div_le_iff₀ hsN]
  linarith

end B0208
