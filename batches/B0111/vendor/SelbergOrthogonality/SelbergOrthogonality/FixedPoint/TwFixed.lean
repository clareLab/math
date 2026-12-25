module

public import SelbergOrthogonality.FixedPoint.PieceIndex
public import SelbergOrthogonality.FixedPoint.Decay

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem maj_one {C C0 θ : ℝ} {L : ℕ} : maj C C0 θ L 1 = 1 := by
  simp [maj, mstar_one]

theorem maj_zero {C C0 θ : ℝ} {L : ℕ} (hθ : θ ≠ 0) : maj C C0 θ L 0 = 0 := by
  simp [maj, zero_rpow (neg_ne_zero.mpr hθ)]

theorem maj_small {C C0 θ : ℝ} {L n : ℕ} (h1 : 1 < n) (hn : n < L) : maj C C0 θ L n = 0 := by
  have hp : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
  have hlt : n.minFac < L := lt_of_le_of_lt (Nat.minFac_le (by omega)) hn
  unfold maj mstar
  rw [prod_eq_zero hp (by unfold mloc; rw [ite_eq_left hlt]), mul_zero]

theorem piece_mass_gen {C C0 θ κ : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθ : 0 ≤ θ) (hθκ : θ < κ)
    (hκ : κ < 1 / 1500) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L0 : ℕ, 3 ≤ L0 ∧ ∀ L : ℕ, L0 ≤ L → ∀ I, RetI L I → ∀ S : Finset ℕ,
      (∀ n ∈ S, InPiece L I n ∧ ¬ n.Prime) →
      ∑ n ∈ S, maj C C0 θ L n ≤ δ * Xof L I ^ (-θ) * Hof L I / log (Xof L I) ^ 4 := by
  obtain ⟨L1, -, hL1⟩ := short_mass hC hC0 hθ hθκ hκ (show (1 : ℝ) ≤ 2 by norm_num) δ hδ
  refine ⟨max L1 3, le_max_right _ _, fun L hL I hI S hS => ?_⟩
  have hL3 : 3 ≤ L := (le_max_right L1 3).trans hL
  obtain ⟨h1, h2, h3, h4⟩ := piece_facts (by omega) hI
  have hLX : (L : ℝ) ≤ Xof L I := (lvP_ge I.1).trans h1
  have hP1 := lvP_one (by omega : 1 ≤ L) I.1
  have hXH : Xof L I ^ (0.3 : ℝ) / 2 ≤ Hof L I := by
    have hX2 : Xof L I ≤ 2 * lvP L I.1 := by
      have := Levels.len_pos (D := mainLevels) (by linarith : 0 < lvP L I.1) I.2.1
      unfold Xof
      linarith
    have e1 : Xof L I ^ (0.3 : ℝ) ≤ (2 * lvP L I.1) ^ (0.3 : ℝ) :=
      rpow_le_rpow (by linarith) hX2 (by norm_num)
    rw [mul_rpow (by norm_num) (by linarith)] at e1
    have e2 : (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (0.3 : ℝ) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := rpow_one 2
    have e3 : 0 ≤ lvP L I.1 ^ (0.3 : ℝ) := rpow_nonneg (by linarith) _
    rw [div_le_iff₀ (by norm_num)]
    unfold Hof
    nlinarith
  have hHX : Hof L I ≤ Xof L I := h3.trans h1
  exact hL1 L ((le_max_left L1 3).trans hL) (Xof L I) (Hof L I) hLX hXH hHX S
    (fun n hn => ⟨(hS n hn).1.2.1, (hS n hn).1.2.2, (hS n hn).2⟩)

def rho (L : ℕ) (θ : ℝ) (I : ℕ × ℕ × ℕ) : ℝ :=
  if RetI L I then (2 * Xof L I) ^ (-θ) * log (2 * Xof L I) ^ (-3 : ℝ) / 2 else 0

theorem rho_nonneg (L : ℕ) (θ : ℝ) {I : ℕ × ℕ × ℕ} (hX : 1 ≤ Xof L I ∨ ¬ RetI L I) :
    0 ≤ rho L θ I := by
  unfold rho
  split_ifs with h
  · have hX1 : 1 ≤ Xof L I := hX.resolve_right (not_not.mpr h)
    have : 0 ≤ log (2 * Xof L I) := log_nonneg (by linarith)
    positivity
  · exact le_rfl

theorem rho_lower {θ X : ℝ} (hθ1 : θ ≤ 1) (hX : 3 ≤ X) :
    X ^ (-θ) * log X ^ (-3 : ℝ) / 32 ≤ (2 * X) ^ (-θ) * log (2 * X) ^ (-3 : ℝ) / 2 := by
  have hX0 : 0 < X := by linarith
  have hl : 1 ≤ log X := by
    rw [le_log_iff_exp_le hX0]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hX
  have hl2 : log (2 * X) ≤ 2 * log X := by
    rw [show (2 : ℝ) * log X = log (X * X) by rw [log_mul hX0.ne' hX0.ne']; ring]
    apply log_le_log (by positivity)
    nlinarith
  have hlpos : 0 < log (2 * X) := log_pos (by linarith)
  have e1 : X ^ (-θ) / 2 ≤ (2 * X) ^ (-θ) := by
    rw [mul_rpow (by norm_num) hX0.le]
    have : (2 : ℝ) ^ (-1 : ℝ) ≤ 2 ^ (-θ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [rpow_neg_one] at this
    have hXθ : 0 ≤ X ^ (-θ) := rpow_nonneg hX0.le _
    nlinarith
  have e2 : log X ^ (-3 : ℝ) / 8 ≤ log (2 * X) ^ (-3 : ℝ) := by
    have h := rpow_le_rpow_of_nonpos hlpos hl2 (by norm_num : (-3 : ℝ) ≤ 0)
    rw [mul_rpow (by norm_num) (by linarith)] at h
    have h8 : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
      rw [rpow_neg (by norm_num)]
      norm_num
    rw [h8] at h
    linarith
  have hA : 0 ≤ X ^ (-θ) := rpow_nonneg hX0.le _
  have hB : 0 ≤ log X ^ (-3 : ℝ) := rpow_nonneg (by linarith) _
  have := mul_le_mul e1 e2 (by positivity) (rpow_nonneg (by linarith) _)
  nlinarith

theorem rho_prime {θ C X p : ℝ} (hθ : 0 ≤ θ) (hC : 1 ≤ C) (hX : 3 ≤ X) (hp1 : X ≤ p)
    (hp2 : p ≤ 2 * X) :
    2 * ((2 * X) ^ (-θ) * log (2 * X) ^ (-3 : ℝ) / 2) ≤ p ^ (-θ) * (C * log p ^ (-3 : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hlp : 0 < log p := log_pos (by linarith)
  have e1 : (2 * X) ^ (-θ) ≤ p ^ (-θ) := rpow_le_rpow_of_nonpos hp0 hp2 (by linarith)
  have e2 : log (2 * X) ^ (-3 : ℝ) ≤ log p ^ (-3 : ℝ) :=
    rpow_le_rpow_of_nonpos hlp (log_le_log hp0 hp2) (by norm_num)
  have e3 : log p ^ (-3 : ℝ) ≤ C * log p ^ (-3 : ℝ) :=
    le_mul_of_one_le_left (rpow_nonneg hlp.le _) hC
  have h0 : 0 ≤ log (2 * X) ^ (-3 : ℝ) := rpow_nonneg (log_nonneg (by linarith)) _
  calc 2 * ((2 * X) ^ (-θ) * log (2 * X) ^ (-3 : ℝ) / 2) = (2 * X) ^ (-θ) * log (2 * X) ^ (-3 : ℝ) := by
        ring
    _ ≤ p ^ (-θ) * log p ^ (-3 : ℝ) := mul_le_mul e1 e2 h0 (rpow_nonneg hp0.le _)
    _ ≤ p ^ (-θ) * (C * log p ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_left e3 (rpow_nonneg hp0.le _)

theorem one_le_log_of {x : ℝ} (hx : 3 ≤ x) : 1 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith)]
  exact (exp_one_lt_d9.le.trans (by norm_num)).trans hx

theorem rho_ret {L : ℕ} {θ : ℝ} {I : ℕ × ℕ × ℕ} (h : RetI L I) :
    rho L θ I = (2 * Xof L I) ^ (-θ) * log (2 * Xof L I) ^ (-3 : ℝ) / 2 := by
  unfold rho
  exact ite_eq_left h

theorem rho_not {L : ℕ} {θ : ℝ} {I : ℕ × ℕ × ℕ} (h : ¬ RetI L I) : rho L θ I = 0 := by
  unfold rho
  exact ite_eq_right h

theorem loc_le {C θ p : ℝ} (hθ : 0 ≤ θ) (hp : 3 ≤ p) (hC : C ≤ log p) (hC1 : 1 ≤ C) :
    p ^ (-θ) * (C * log p ^ (-3 : ℝ)) ≤ 1 / log p ∧
      p ^ (-θ) * (C * log p ^ (-3 : ℝ)) ≤ 1 := by
  have hl1 := one_le_log_of hp
  have hl0 : 0 < log p := by linarith
  have hp1 : p ^ (-θ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hpos : 0 ≤ C * log p ^ (-3 : ℝ) := mul_nonneg (by linarith) (rpow_nonneg hl0.le _)
  have hkey : C * log p ^ (-3 : ℝ) ≤ 1 / log p := by
    calc C * log p ^ (-3 : ℝ) ≤ log p * log p ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right hC (rpow_nonneg hl0.le _)
      _ = log p ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = 1 + -3 by norm_num, rpow_add hl0, rpow_one]
      _ ≤ log p ^ (-1 : ℝ) := rpow_le_rpow_of_exponent_le hl1 (by norm_num)
      _ = 1 / log p := by rw [rpow_neg_one, one_div]
  have hle1 : 1 / log p ≤ 1 := by
    rw [div_le_one hl0]
    exact hl1
  have hA : p ^ (-θ) * (C * log p ^ (-3 : ℝ)) ≤ C * log p ^ (-3 : ℝ) := by
    calc p ^ (-θ) * (C * log p ^ (-3 : ℝ)) ≤ 1 * (C * log p ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hp1 hpos
      _ = C * log p ^ (-3 : ℝ) := one_mul _
  exact ⟨hA.trans hkey, (hA.trans hkey).trans hle1⟩

theorem small_le {CK M η σ θ X : ℝ} (hCK : 0 ≤ CK) (hM : 0 ≤ M)
    (hη : η = 1 / (256 * CK * (1 + M) + 1)) (hX : 3 ≤ X)
    (h : X ^ (-(σ - θ)) * log X ^ (4 : ℝ) ≤ η) :
    CK * X ^ (-σ) * log X * (1 + M) ≤ X ^ (-θ) * log X ^ (-3 : ℝ) / 256 := by
  have hX0 : 0 < X := by linarith
  have hl : 0 < log X := by linarith [one_le_log_of hX]
  have e : X ^ (-σ) * log X =
      (X ^ (-(σ - θ)) * log X ^ (4 : ℝ)) * (X ^ (-θ) * log X ^ (-3 : ℝ)) := by
    have e1 : X ^ (-σ) = X ^ (-(σ - θ)) * X ^ (-θ) := by
      rw [← rpow_add hX0]
      ring_nf
    have e2 : log X = log X ^ (4 : ℝ) * log X ^ (-3 : ℝ) := by
      rw [← rpow_add hl]
      norm_num
    rw [e1]
    conv_lhs => rw [e2]
    ring
  have hA : 0 ≤ X ^ (-θ) * log X ^ (-3 : ℝ) := mul_nonneg (rpow_nonneg hX0.le _)
    (rpow_nonneg hl.le _)
  have hB : 0 ≤ CK * (1 + M) := mul_nonneg hCK (by linarith)
  have hη' : CK * (1 + M) * η ≤ 1 / 256 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc CK * X ^ (-σ) * log X * (1 + M) = CK * (1 + M) *
        ((X ^ (-(σ - θ)) * log X ^ (4 : ℝ)) * (X ^ (-θ) * log X ^ (-3 : ℝ))) := by
        rw [mul_assoc CK, e]
        ring
    _ ≤ CK * (1 + M) * (η * (X ^ (-θ) * log X ^ (-3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hA) hB
    _ = (CK * (1 + M) * η) * (X ^ (-θ) * log X ^ (-3 : ℝ)) := by ring
    _ ≤ (1 / 256) * (X ^ (-θ) * log X ^ (-3 : ℝ)) := mul_le_mul_of_nonneg_right hη' hA
    _ = X ^ (-θ) * log X ^ (-3 : ℝ) / 256 := by ring

theorem dop_le {CD δ X H θ : ℝ} (hCD : 0 ≤ CD) (hδ : δ = 1 / (256 * (CD + 1))) (hH : 0 < H)
    (hl : 1 ≤ log X) (hX : 0 < X) :
    CD * log X / H * (δ * X ^ (-θ) * H / log X ^ 4) ≤ X ^ (-θ) * log X ^ (-3 : ℝ) / 256 := by
  have hl0 : 0 < log X := by linarith
  have h3 : log X ^ (-3 : ℝ) = (log X ^ 3)⁻¹ := by
    rw [rpow_neg hl0.le]
    norm_cast
  have e : CD * log X / H * (δ * X ^ (-θ) * H / log X ^ 4) =
      (CD * δ) * (X ^ (-θ) * (log X ^ 3)⁻¹) := by
    field_simp
  rw [e, h3]
  have hA : 0 ≤ X ^ (-θ) * (log X ^ 3)⁻¹ := mul_nonneg (rpow_nonneg hX.le _)
    (inv_nonneg.mpr (by positivity))
  have hCDδ : CD * δ ≤ 1 / 256 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc CD * δ * (X ^ (-θ) * (log X ^ 3)⁻¹) ≤ (1 / 256) * (X ^ (-θ) * (log X ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_right hCDδ hA
    _ = _ := by ring

theorem final_arith {k M D A r : ℝ} (hk : 0 ≤ k) (h1 : k * (1 + M) ≤ A / 256)
    (hD : D ≤ A / 256) (h2 : A / 32 ≤ r) : 2 * k * M + 2 * D ≤ r / 2 := by
  have : k * M ≤ k * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hk
  linarith

theorem seed_arith {k M A r : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M) (h1 : k * (1 + M) ≤ A / 256)
    (h2 : A / 32 ≤ r) : 2 * k ≤ r / 2 := by
  have : k ≤ k * (1 + M) := le_mul_of_one_le_right hk (by linarith)
  linarith

section Main

variable {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

def rowP (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (I : ℕ × ℕ × ℕ) (n : ℕ) :
    ℂ →L[ℝ] (Fin 2 → ℂ) :=
  if n.Prime then 0 else row (phiOf K Ev Dop I n)

theorem rowP_apply_rcoef (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (I : ℕ × ℕ × ℕ) (S : LocalData) (L : ℕ)
    (ε : ℕ → ℤˣ) (c : ℕ → ℂ) (n : ℕ) :
    rowP K Ev Dop I n (rcoef S L ε c n) = row (phiOf K Ev Dop I n) (rcoef S L ε c n) := by
  unfold rowP rcoef
  by_cases hn : n.Prime
  · simp [hn]
  · simp [hn]

theorem norm_phi_le (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (I : ℕ × ℕ × ℕ) (n : ℕ) {k e δ : ℝ}
    (hK : ∀ z, ‖K I z‖ ≤ k * ‖z‖) (he : ‖Ev n‖ ≤ e)
    (hD : ∀ z, ‖Dop I n z‖ ≤ δ * ‖z‖) (z : Fin 2 → ℂ) :
    ‖phiOf K Ev Dop I n z‖ ≤ (e * k + δ) * ‖z‖ := by
  unfold phiOf
  simp only [LinearMap.add_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  calc ‖Ev n (K I z) + Dop I n z‖ ≤ ‖Ev n (K I z)‖ + ‖Dop I n z‖ := norm_add_le _ _
    _ ≤ ‖Ev n‖ * ‖K I z‖ + δ * ‖z‖ := add_le_add ((Ev n).le_opNorm _) (hD z)
    _ ≤ e * (k * ‖z‖) + δ * ‖z‖ := by
        gcongr
        exact hK z
    _ = (e * k + δ) * ‖z‖ := by ring

theorem row_sum_bound (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) {C C0 θ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    {L : ℕ} (hL : 2 ≤ L) (I : ℕ × ℕ × ℕ) {kI CE MG dc B : ℝ} (hk : 0 ≤ kI) (hdc : 0 ≤ dc)
    (hK : ∀ z, ‖K I z‖ ≤ kI * ‖z‖) (hE1 : ‖Ev 1‖ ≤ CE)
    (hgs : Summable fun n => if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj C C0 θ L n else 0)
    (hgb : ∑' n, (if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj C C0 θ L n else 0) ≤ MG)
    (hD : ∀ n z, ‖Dop I n z‖ ≤ (if InPiece L I n then dc else 0) * ‖z‖)
    (hB : ∀ S : Finset ℕ, (∀ n ∈ S, InPiece L I n ∧ ¬ n.Prime) → ∑ n ∈ S, maj C C0 θ L n ≤ B) :
    Summable (fun n => ‖rowP K Ev Dop I n‖ * maj C C0 θ L n) ∧
      ∑' n, ‖rowP K Ev Dop I n‖ * maj C C0 θ L n ≤ 2 * kI * (CE + MG) + 2 * (dc * B) := by
  have hL1 : 1 ≤ L := by omega
  set g : ℕ → ℝ := fun n : ℕ => if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj C C0 θ L n else 0 with hg
  set e1 : ℕ → ℝ := fun n : ℕ => if n = 1 then CE else 0 with he1
  set dg : ℕ → ℝ := fun n : ℕ => if InPiece L I (n : ℝ) ∧ ¬ n.Prime then dc * maj C C0 θ L n else 0
    with hdg
  have hCE : 0 ≤ CE := (norm_nonneg _).trans hE1
  have hg0 : ∀ n, 0 ≤ g n := fun n => by
    simp only [g]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (maj_nonneg hC n)
    · exact le_rfl
  have hdg0 : ∀ n, 0 ≤ dg n := fun n => by
    simp only [dg]
    split_ifs
    · exact mul_nonneg hdc (maj_nonneg hC n)
    · exact le_rfl
  have hInL : ∀ n : ℕ, InPiece L I n → L ≤ n := by
    intro n h
    obtain ⟨b1, b2, -⟩ := piece_bounds hL1 h
    have := (lvP_ge (L := L) I.1).trans (b1.trans b2)
    exact_mod_cast this
  set N : ℕ := ⌈2 * lvP L I.1⌉₊ with hN
  have hInN : ∀ n : ℕ, InPiece L I n → n ∈ range N := by
    intro n h
    obtain ⟨-, -, b3, b4, -, -⟩ := piece_bounds hL1 h
    rw [mem_range]
    have : (n : ℝ) < 2 * lvP L I.1 := by linarith
    exact_mod_cast this.trans_le (Nat.le_ceil _)
  set T := (range N).filter (fun n : ℕ => InPiece L I (n : ℝ) ∧ ¬ n.Prime) with hT
  have hdgT : ∀ n ∉ T, dg n = 0 := by
    intro n hn
    simp only [dg]
    rw [ite_eq_right_iff]
    intro h
    exact absurd (mem_filter.mpr ⟨hInN n h.1, h⟩) hn
  have he1T : ∀ n ∉ ({1} : Finset ℕ), e1 n = 0 := by
    intro n hn
    simp only [e1]
    rw [ite_eq_right_iff]
    intro h
    exact absurd (mem_singleton.mpr h) hn
  have hdgs : Summable dg := summable_of_ne_finset_zero hdgT
  have he1s : Summable e1 := summable_of_ne_finset_zero he1T
  have hpt : ∀ n, ‖rowP K Ev Dop I n‖ * maj C C0 θ L n ≤ 2 * kI * (e1 n + g n) + 2 * dg n := by
    intro n
    have hrhs : 0 ≤ 2 * kI * (e1 n + g n) + 2 * dg n := by
      have : 0 ≤ e1 n := by simp only [e1]; split_ifs <;> linarith
      have := hg0 n
      have := hdg0 n
      positivity
    by_cases hp : n.Prime
    · simp only [rowP, hp, ite_true, norm_zero, zero_mul]
      exact hrhs
    simp only [rowP, hp, ite_false]
    have hrow := norm_row_le (phiOf K Ev Dop I n)
      (M := ‖Ev n‖ * kI + (if InPiece L I n then dc else 0))
      (by split_ifs <;> positivity)
      (norm_phi_le K Ev Dop I n hK le_rfl (hD n))
    have hm := maj_nonneg (C0 := C0) (θ := θ) (L := L) hC n
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · rw [maj_zero hθ.ne', mul_zero]
        exact hrhs
      · have hnot : ¬ InPiece L I (1 : ℕ) := fun h => by have := hInL 1 h; omega
        rw [maj_one, mul_one]
        refine hrow.trans ?_
        simp only [hnot, ite_false, add_zero, e1, ite_true, g]
        have : ¬ (L ≤ 1 ∧ ¬ Nat.Prime 1) := fun h => by omega
        simp only [this, ite_false, add_zero]
        have := hdg0 1
        nlinarith [norm_nonneg (Ev 1)]
    rcases Nat.lt_or_ge n L with hnL | hnL
    · rw [maj_small (by omega) hnL, mul_zero]
      exact hrhs
    have hgn : g n = ‖Ev n‖ * maj C C0 θ L n := by simp only [g, hnL, hp, not_false_eq_true,
      and_self, ite_true]
    have he1n : e1 n = 0 := by simp only [e1]; rw [ite_eq_right_iff]; intro h; omega
    calc ‖row (phiOf K Ev Dop I n)‖ * maj C C0 θ L n
        ≤ 2 * (‖Ev n‖ * kI + (if InPiece L I n then dc else 0)) * maj C C0 θ L n :=
          mul_le_mul_of_nonneg_right hrow hm
      _ = 2 * kI * (e1 n + g n) + 2 * dg n := by
          rw [he1n, hgn]
          simp only [dg, hp, not_false_eq_true, and_true]
          split_ifs <;> ring
  have hbs : Summable fun n => 2 * kI * (e1 n + g n) + 2 * dg n :=
    ((he1s.add hgs).mul_left (2 * kI)).add (hdgs.mul_left 2)
  have hs : Summable (fun n => ‖rowP K Ev Dop I n‖ * maj C C0 θ L n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (maj_nonneg hC n)) hpt hbs
  refine ⟨hs, (hs.tsum_le_tsum hpt hbs).trans ?_⟩
  have e1sum : ∑' n, e1 n = CE := by
    rw [tsum_eq_sum he1T, sum_singleton]
    simp [e1]
  have dgsum : ∑' n, dg n ≤ dc * B := by
    rw [tsum_eq_sum hdgT]
    have : ∑ n ∈ T, dg n = dc * ∑ n ∈ T, maj C C0 θ L n := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      have h := (mem_filter.mp hn).2
      simp only [dg]
      rw [ite_eq_left h]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hB T fun n hn => (mem_filter.mp hn).2) hdc
  have hsplit : ∑' n, (2 * kI * (e1 n + g n) + 2 * dg n) =
      2 * kI * (∑' n, e1 n + ∑' n, g n) + 2 * ∑' n, dg n := by
    rw [((he1s.add hgs).mul_left (2 * kI)).tsum_add (hdgs.mul_left 2), tsum_mul_left,
      tsum_mul_left, he1s.tsum_add hgs]
  rw [hsplit, e1sum]
  have h1 : 2 * kI * (CE + ∑' n, g n) ≤ 2 * kI * (CE + MG) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem xof_ge {L : ℕ} (hL : 1 ≤ L) {I : ℕ × ℕ × ℕ} (hI : RetI L I) : (L : ℝ) ≤ Xof L I :=
  (lvP_ge I.1).trans (piece_facts hL hI).1

theorem hof_pos {L : ℕ} (hL : 1 ≤ L) {I : ℕ × ℕ × ℕ} (hI : RetI L I) : 0 < Hof L I := by
  obtain ⟨-, -, -, h4⟩ := piece_facts hL hI
  have hP := lvP_one hL I.1
  exact lt_of_lt_of_le (rpow_pos_of_pos (by linarith) _) h4

theorem seedOf_zero (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) {I : ℕ × ℕ × ℕ}
    (h : K I = 0) : seedOf K V I = 0 := by
  unfold seedOf dualVec
  rw [h]
  ext r
  simp

theorem rowP_zero (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) {L : ℕ} {I : ℕ × ℕ × ℕ} {dc : ℝ}
    (hI : ¬ RetI L I) (hK0 : K I = 0)
    (hD : ∀ n z, ‖Dop I n z‖ ≤ (if InPiece L I n then dc else 0) * ‖z‖) (n : ℕ) :
    rowP K Ev Dop I n = 0 := by
  unfold rowP
  split_ifs
  · rfl
  · have hn : ¬ InPiece L I n := fun h => hI h.1
    have h := norm_row_le (phiOf K Ev Dop I n) (M := ‖Ev n‖ * 0 + 0) (by simp)
      (norm_phi_le K Ev Dop I n (k := 0) (fun z => by simp [hK0]) le_rfl
        (fun z => by simpa [hn] using hD n z))
    exact norm_le_zero_iff.mp (by simpa using h)

theorem seed_piece (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ)
    (hV : ∀ g, |V g| ≤ ‖g‖) {L : ℕ} (hL3 : 3 ≤ L) {θ σ CK M η : ℝ} (hθ1 : θ ≤ 1)
    (hCK : 0 ≤ CK) (hM : 0 ≤ M) (hη : η = 1 / (256 * CK * (1 + M) + 1))
    (hsm : ∀ X : ℝ, (L : ℝ) ≤ X → X ^ (-(σ - θ)) * log X ^ (4 : ℝ) ≤ η)
    (hK0 : ∀ I, ¬ RetI L I → K I = 0)
    (hK : ∀ I, RetI L I → ∀ z, ‖K I z‖ ≤ CK * Xof L I ^ (-σ) * log (Xof L I) * ‖z‖)
    (I : ℕ × ℕ × ℕ) : ‖seedOf K V I‖ ≤ rho L θ I / 2 := by
  by_cases hI : RetI L I
  · have hX : (L : ℝ) ≤ Xof L I := xof_ge (by omega) hI
    have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have hX3 : 3 ≤ Xof L I := hL3r.trans hX
    have hl : 0 ≤ log (Xof L I) := log_nonneg (by linarith)
    have hk : 0 ≤ CK * Xof L I ^ (-σ) * log (Xof L I) :=
      mul_nonneg (mul_nonneg hCK (rpow_nonneg (by linarith) _)) hl
    have hb := norm_dualVec_le ((V.comp (K I)) : (Fin 2 → ℂ) →ₗ[ℝ] ℝ) hk (fun z => by
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply]
      exact (hV _).trans (hK I hI z))
    have h1 := small_le hCK hM hη hX3 (hsm _ hX)
    have h2 := rho_lower hθ1 hX3
    rw [← rho_ret (θ := θ) hI] at h2
    exact hb.trans (seed_arith hk hM h1 h2)
  · rw [seedOf_zero K V (hK0 I hI), norm_zero, rho_not hI]
    norm_num

theorem row_piece (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) {C C0 θ σ : ℝ} (hC : 0 ≤ C) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {L : ℕ} (hL3 : 3 ≤ L) {CK CE CD MG M η δ : ℝ} (hCK : 0 ≤ CK) (hCD : 0 ≤ CD)
    (hM : 0 ≤ M) (hη : η = 1 / (256 * CK * (1 + M) + 1)) (hδ : δ = 1 / (256 * (CD + 1)))
    (hME : CE + MG ≤ M)
    (hsm : ∀ X : ℝ, (L : ℝ) ≤ X → X ^ (-(σ - θ)) * log X ^ (4 : ℝ) ≤ η)
    (hK0 : ∀ I, ¬ RetI L I → K I = 0)
    (hK : ∀ I, RetI L I → ∀ z, ‖K I z‖ ≤ CK * Xof L I ^ (-σ) * log (Xof L I) * ‖z‖)
    (hE1 : ‖Ev 1‖ ≤ CE)
    (hgs : Summable fun n => if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj C C0 θ L n else 0)
    (hgb : ∑' n, (if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj C C0 θ L n else 0) ≤ MG)
    (hD : ∀ I n z, ‖Dop I n z‖ ≤
      (if InPiece L I n then CD * log (Xof L I) / Hof L I else 0) * ‖z‖)
    (hpm : ∀ I, RetI L I → ∀ S : Finset ℕ, (∀ n ∈ S, InPiece L I n ∧ ¬ n.Prime) →
      ∑ n ∈ S, maj C C0 θ L n ≤ δ * Xof L I ^ (-θ) * Hof L I / log (Xof L I) ^ 4)
    (I : ℕ × ℕ × ℕ) :
    Summable (fun n => ‖rowP K Ev Dop I n‖ * maj C C0 θ L n) ∧
      ∑' n, ‖rowP K Ev Dop I n‖ * maj C C0 θ L n ≤ rho L θ I / 2 := by
  by_cases hI : RetI L I
  · have hL1 : 1 ≤ L := by omega
    have hX : (L : ℝ) ≤ Xof L I := xof_ge hL1 hI
    have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have hX3 : 3 ≤ Xof L I := hL3r.trans hX
    have hl1 : 1 ≤ log (Xof L I) := one_le_log_of hX3
    have hH := hof_pos hL1 hI
    have hk : 0 ≤ CK * Xof L I ^ (-σ) * log (Xof L I) :=
      mul_nonneg (mul_nonneg hCK (rpow_nonneg (by linarith) _)) (by linarith)
    have hdc : 0 ≤ CD * log (Xof L I) / Hof L I :=
      div_nonneg (mul_nonneg hCD (by linarith)) hH.le
    obtain ⟨hs, hb⟩ := row_sum_bound K Ev Dop hC hθ (by omega : 2 ≤ L) I hk hdc (hK I hI) hE1
      hgs hgb (hD I) (hpm I hI)
    refine ⟨hs, hb.trans ?_⟩
    have h1 := small_le hCK hM hη hX3 (hsm _ hX)
    have h2 := rho_lower hθ1 hX3
    rw [← rho_ret (θ := θ) hI] at h2
    have hd := dop_le (θ := θ) hCD hδ hH hl1 (by linarith)
    have h3 : 2 * (CK * Xof L I ^ (-σ) * log (Xof L I)) * (CE + MG) ≤
        2 * (CK * Xof L I ^ (-σ) * log (Xof L I)) * M :=
      mul_le_mul_of_nonneg_left hME (by linarith)
    have h4 := final_arith hk h1 hd h2
    linarith
  · have hz := rowP_zero K Ev Dop hI (hK0 I hI) (hD I)
    simp only [hz, norm_zero, zero_mul, tsum_zero]
    refine ⟨summable_zero, ?_⟩
    rw [rho_not hI]
    norm_num

theorem A_le_one {θ X : ℝ} (hθ : 0 ≤ θ) (hX : 3 ≤ X) : X ^ (-θ) * log X ^ (-3 : ℝ) ≤ 1 := by
  have hl := one_le_log_of hX
  have h1 : X ^ (-θ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have h2 : log X ^ (-3 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl (by norm_num)
  calc X ^ (-θ) * log X ^ (-3 : ℝ) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (rpow_nonneg (by linarith) _) zero_le_one
    _ = 1 := one_mul 1

theorem k_le_one {k M θ X : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M) (hθ : 0 ≤ θ) (hX : 3 ≤ X)
    (h : k * (1 + M) ≤ X ^ (-θ) * log X ^ (-3 : ℝ) / 256) : k ≤ 1 := by
  have h1 : k ≤ k * (1 + M) := le_mul_of_one_le_right hk (by linarith)
  have h2 := A_le_one hθ hX
  linarith

theorem ev_weight {C C0 θ : ℝ} {L : ℕ} (hC : 0 ≤ C) (hθ : 0 < θ) (r : ℕ → ℂ)
    (e : ℕ → ℝ) {CE : ℝ} (hr : ∀ n, ‖r n‖ ≤ maj C C0 θ L n) (hrp : ∀ n, n.Prime → r n = 0)
    (he0 : ∀ n, 0 ≤ e n) (he1 : e 1 ≤ CE)
    (hgs : Summable fun n => if L ≤ n ∧ ¬ n.Prime then e n * maj C C0 θ L n else 0) :
    Summable fun n => ‖r n‖ * e n := by
  have hCE : 0 ≤ CE := (he0 1).trans he1
  have he1s : Summable fun n : ℕ => if n = 1 then CE else 0 :=
    summable_of_ne_finset_zero (s := {1}) fun n hn => by
      rw [ite_eq_right_iff]
      intro h
      exact absurd (mem_singleton.mpr h) hn
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (he0 n)) (fun n => ?_)
    (he1s.add hgs)
  change ‖r n‖ * e n ≤ (if n = 1 then CE else 0) +
    (if L ≤ n ∧ ¬ n.Prime then e n * maj C C0 θ L n else 0)
  have hg0 : 0 ≤ (if L ≤ n ∧ ¬ n.Prime then e n * maj C C0 θ L n else 0) := by
    split_ifs
    · exact mul_nonneg (he0 n) (maj_nonneg hC n)
    · exact le_rfl
  have h10 : 0 ≤ (if n = 1 then CE else 0) := by split_ifs <;> linarith
  by_cases hp : n.Prime
  · rw [hrp n hp, norm_zero, zero_mul]
    linarith
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · interval_cases n
    · have h0 : ‖r 0‖ ≤ 0 := (hr 0).trans (le_of_eq (maj_zero hθ.ne'))
      have : ‖r 0‖ * e 0 ≤ 0 * e 0 := mul_le_mul_of_nonneg_right h0 (he0 0)
      linarith
    · have h0 : ‖r 1‖ ≤ 1 := (hr 1).trans (le_of_eq maj_one)
      have : ‖r 1‖ * e 1 ≤ 1 * e 1 := mul_le_mul_of_nonneg_right h0 (he0 1)
      rw [ite_eq_left rfl]
      linarith
  rcases Nat.lt_or_ge n L with hnL | hnL
  · have h0 : ‖r n‖ ≤ 0 := (hr n).trans (le_of_eq (maj_small (by omega) hnL))
    have : ‖r n‖ * e n ≤ 0 * e n := mul_le_mul_of_nonneg_right h0 (he0 n)
    linarith
  · have h1 : n ≠ 1 := by omega
    rw [ite_eq_right h1, ite_eq_left ⟨hnL, hp⟩, zero_add, mul_comm (e n)]
    exact mul_le_mul_of_nonneg_right (hr n) (he0 n)

theorem dop_fiber {C C0 θ : ℝ} {L : ℕ} (hL1 : 1 ≤ L) (r : ℕ → ℂ)
    (hr : ∀ n, ‖r n‖ ≤ maj C C0 θ L n) (hrp : ∀ n, n.Prime → r n = 0) (I : ℕ × ℕ × ℕ)
    {dc B : ℝ} (hdc : 0 ≤ dc)
    (hB : ∀ S : Finset ℕ, (∀ n ∈ S, InPiece L I n ∧ ¬ n.Prime) → ∑ n ∈ S, maj C C0 θ L n ≤ B) :
    Summable (fun n : ℕ => ‖r n‖ * (if InPiece L I n then dc else 0)) ∧
      ∑' n : ℕ, ‖r n‖ * (if InPiece L I n then dc else 0) ≤ dc * B := by
  set N : ℕ := ⌈2 * lvP L I.1⌉₊
  have hInN : ∀ n : ℕ, InPiece L I n → n ∈ range N := by
    intro n h
    obtain ⟨-, -, b3, b4, -, -⟩ := piece_bounds hL1 h
    rw [mem_range]
    have : (n : ℝ) < 2 * lvP L I.1 := by linarith
    exact_mod_cast this.trans_le (Nat.le_ceil _)
  set T := (range N).filter (fun n : ℕ => InPiece L I (n : ℝ) ∧ ¬ n.Prime)
  have hz : ∀ n ∉ T, ‖r n‖ * (if InPiece L I n then dc else 0) = 0 := by
    intro n hn
    by_cases hI : InPiece L I n
    · by_cases hp : n.Prime
      · rw [hrp n hp, norm_zero, zero_mul]
      · exact absurd (mem_filter.mpr ⟨hInN n hI, hI, hp⟩) hn
    · rw [ite_eq_right hI, mul_zero]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  calc ∑ n ∈ T, ‖r n‖ * (if InPiece L I n then dc else 0) ≤ ∑ n ∈ T, maj C C0 θ L n * dc := by
        refine sum_le_sum fun n hn => ?_
        rw [ite_eq_left (mem_filter.mp hn).2.1]
        exact mul_le_mul_of_nonneg_right (hr n) hdc
    _ = dc * ∑ n ∈ T, maj C C0 θ L n := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ dc * B := mul_le_mul_of_nonneg_left (hB T fun n hn => (mem_filter.mp hn).2) hdc

theorem prod_fiber {ι : Type*} (a : ι → ℝ) (b : ι → ℕ → ℝ) (ha : Summable a) (ha0 : ∀ I, 0 ≤ a I)
    (hb0 : ∀ I n, 0 ≤ b I n) (hbs : ∀ I, Summable (b I)) (hbt : ∀ I, ∑' n, b I n ≤ 1) :
    Summable fun q : ι × ℕ => a q.1 * b q.1 q.2 := by
  have hnn : 0 ≤ fun q : ι × ℕ => a q.1 * b q.1 q.2 := fun q => mul_nonneg (ha0 _) (hb0 _ _)
  refine (summable_prod_of_nonneg hnn).mpr ⟨fun I => (hbs I).mul_left (a I), ?_⟩
  refine Summable.of_nonneg_of_le (fun I => tsum_nonneg fun n => hnn (I, n)) (fun I => ?_) ha
  change ∑' n, a I * b I n ≤ a I
  rw [tsum_mul_left]
  calc a I * ∑' n, b I n ≤ a I * 1 := mul_le_mul_of_nonneg_left (hbt I) (ha0 I)
    _ = a I := mul_one _

theorem master_of_fixed [CompleteSpace F] {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ} (hS : IsLocalData d S C₀ L₀)
    (hL : L₀ ≤ L) (hL1 : 1 ≤ L) (ε : ℕ → ℤˣ) {u : ℕ × ℕ × ℕ → Fin 2 → ℂ} {R : ℝ}
    (hR : ∀ I, ‖u I‖ ≤ R)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p))
    (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ)
    (hu : ∀ I, u I = seedOf K V I -
      ∑' n, row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (hs : ∀ I, Summable fun n => row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (hKb : ∀ I z, ‖K I z‖ ≤ ‖z‖)
    (hEw : Summable fun n => ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * ‖Ev n‖)
    (dc : ℕ × ℕ × ℕ → ℝ) (hdc : ∀ I, 0 ≤ dc I)
    (hD : ∀ I n z, ‖Dop I n z‖ ≤ (if InPiece L I n then dc I else 0) * ‖z‖)
    (hDs : ∀ I, Summable fun n =>
      ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * (if InPiece L I n then dc I else 0))
    (hDf : ∀ I, ∑' n,
      ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * (if InPiece L I n then dc I else 0) ≤ 1)
    (f : ℕ → ℂ)
    (h1 : Summable fun q : ℕ × ℕ => ‖eulerCoeff (initFactor S ε) q.1 *
      eulerCoeff (corrFactor S L ε (cOf (pieceOf L) (vOf L) u)) q.2 * f (q.1 * q.2)‖)
    (hG : Summable fun p => ‖∑' m, eulerCoeff (initFactor S ε) m * f (m * p)‖)
    (hz : Summable fun I => ‖momA (pieceOf L) (vOf L) L
      (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I‖) :
    (∑' k, localCoeff S L ε (cOf (pieceOf L) (vOf L) u) k * f k).re =
      V (∑' I, K I (momA (pieceOf L) (vOf L) L
        (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) +
      (∑' n, rcoef S L ε (cOf (pieceOf L) (vOf L) u) n *
        ((∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) -
          Ev n (∑' I, K I (momA (pieceOf L) (vOf L) L
            (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) -
          ∑' I, Dop I n (momA (pieceOf L) (vOf L) L
            (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I))).re := by
  set G : ℕ → ℂ := fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)
  set z := momA (pieceOf L) (vOf L) L G
  set r := rcoef S L ε (cOf (pieceOf L) (vOf L) u)
  have hK : Summable fun I => K I (z I) :=
    Summable.of_norm_bounded hz fun I => hKb I (z I)
  have hz0 : ∀ I, 0 ≤ ‖z I‖ := fun I => norm_nonneg _
  have hE : Summable fun q : (ℕ × ℕ × ℕ) × ℕ => ‖r q.2 * Ev q.2 (K q.1 (z q.1))‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hz.mul_of_nonneg hEw (fun I => hz0 I) (fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [norm_mul]
    calc ‖r q.2‖ * ‖Ev q.2 (K q.1 (z q.1))‖ ≤ ‖r q.2‖ * (‖Ev q.2‖ * ‖z q.1‖) :=
          mul_le_mul_of_nonneg_left (((Ev q.2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hKb _ _) (norm_nonneg _))) (norm_nonneg _)
      _ = ‖z q.1‖ * (‖r q.2‖ * ‖Ev q.2‖) := by ring
  have hDp := prod_fiber (fun I => ‖z I‖) (fun I n => ‖r n‖ * (if InPiece L I n then dc I else 0))
    hz hz0 (fun I n => mul_nonneg (norm_nonneg _) (by split_ifs <;> simp [hdc])) hDs hDf
  have hD' : Summable fun q : (ℕ × ℕ × ℕ) × ℕ => ‖r q.2 * Dop q.1 q.2 (z q.1)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hDp
    rw [norm_mul]
    calc ‖r q.2‖ * ‖Dop q.1 q.2 (z q.1)‖ ≤
          ‖r q.2‖ * ((if InPiece L q.1 q.2 then dc q.1 else 0) * ‖z q.1‖) :=
          mul_le_mul_of_nonneg_left (hD _ _ _) (norm_nonneg _)
      _ = ‖z q.1‖ * (‖r q.2‖ * (if InPiece L q.1 q.2 then dc q.1 else 0)) := by ring
  exact twmaster hS hL ε (fun p _ hpL => vOf_mem hL1 hpL) hR hc K V Ev Dop hu hs f h1 hG hK hE hD'

def MasterEq (S : LocalData) (L : ℕ) (ε : ℕ → ℤˣ) (u : ℕ × ℕ × ℕ → Fin 2 → ℂ)
    (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ) (f : ℕ → ℂ) : Prop :=
  (∑' k, localCoeff S L ε (cOf (pieceOf L) (vOf L) u) k * f k).re =
    V (∑' I, K I (momA (pieceOf L) (vOf L) L
      (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) +
    (∑' n, rcoef S L ε (cOf (pieceOf L) (vOf L) u) n *
      ((∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) -
        Ev n (∑' I, K I (momA (pieceOf L) (vOf L) L
          (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I)) -
        ∑' I, Dop I n (momA (pieceOf L) (vOf L) L
          (fun n => ∑' m, eulerCoeff (initFactor S ε) m * f (m * n)) I))).re

theorem master_clause [CompleteSpace F] {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ}
    (hS : IsLocalData d S C₀ L₀) (hL : L₀ ≤ L) (hL1 : 1 ≤ L) (ε : ℕ → ℤˣ)
    {u : ℕ × ℕ × ℕ → Fin 2 → ℂ} {R : ℝ} (hR : ∀ I, ‖u I‖ ≤ R)
    (hc : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p))
    (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ) (Ev : ℕ → F →L[ℝ] ℂ)
    (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ)
    (hu : ∀ I, u I = seedOf K V I -
      ∑' n, row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (hs : ∀ I, Summable fun n => row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (hKb : ∀ I z, ‖K I z‖ ≤ ‖z‖)
    (hEw : Summable fun n => ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * ‖Ev n‖)
    (dc : ℕ × ℕ × ℕ → ℝ) (hdc : ∀ I, 0 ≤ dc I)
    (hD : ∀ I n z, ‖Dop I n z‖ ≤ (if InPiece L I n then dc I else 0) * ‖z‖)
    (hDs : ∀ I, Summable fun n =>
      ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * (if InPiece L I n then dc I else 0))
    (hDf : ∀ I, ∑' n,
      ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ * (if InPiece L I n then dc I else 0) ≤ 1)
    (hB : ∀ n, ‖eulerCoeff (corrFactor S L ε (cOf (pieceOf L) (vOf L) u)) n‖ ≤ n)
    (f : ℕ → ℂ) {CA Cf : ℝ} (hA : ∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m)
    (hf : ∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) :
    MasterEq S L ε u K V Ev Dop f :=
  master_of_fixed hS hL hL1 ε hR hc K V Ev Dop hu hs hKb hEw dc hdc hD hDs hDf f
    (conv_summable hA hB hf) (G_summable hA hf)
    (mom_summable (fun _ _ hpL => vOf_mem hL1 hpL) (G_summable hA hf))

theorem rho_le_one {L : ℕ} (hL3 : 3 ≤ L) {θ : ℝ} (hθ : 0 ≤ θ) (I : ℕ × ℕ × ℕ) :
    rho L θ I ≤ 1 := by
  by_cases hI : RetI L I
  · rw [rho_ret hI]
    have hX := xof_ge (by omega) hI
    have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have := A_le_one hθ (show 3 ≤ 2 * Xof L I by linarith)
    linarith
  · rw [rho_not hI]
    norm_num

theorem fixed_master [CompleteSpace F] {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ L : ℕ}
    (hS : IsLocalData d S C₀ L₀) (hL₀ : L₀ ≤ L) (hL3 : 3 ≤ L) (ε : ℕ → ℤˣ)
    {θ σ C CK CE CD M η δ : ℝ} (hθ : 0 < θ) (hC1 : 1 ≤ C) (hCC : |C₀| ≤ C)
    (hCK : 0 ≤ CK) (hCD : 0 ≤ CD) (hM0 : 0 ≤ M)
    (hη : η = 1 / (256 * CK * (1 + M) + 1)) (hδ : δ = 1 / (256 * (CD + 1)))
    (hsm : ∀ X : ℝ, (L : ℝ) ≤ X → X ^ (-(σ - θ)) * log X ^ (4 : ℝ) ≤ η)
    (hloc1 : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1)
    (hX₂ : ∀ p : ℕ, p.Prime → L ≤ p → C * log p ^ (-3 : ℝ) ≤ p ∧
      0 ≤ C * (1 + log p) ^ |C₀| * (p : ℝ) ^ θ ∧ C * (1 + log p) ^ |C₀| * (p : ℝ) ^ θ ≤ p)
    (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ)
    (Ev : ℕ → F →L[ℝ] ℂ) (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ)
    (hK0 : ∀ I, ¬ RetI L I → K I = 0)
    (hK : ∀ I, RetI L I → ∀ z, ‖K I z‖ ≤ CK * Xof L I ^ (-σ) * log (Xof L I) * ‖z‖)
    (hE1 : ‖Ev 1‖ ≤ CE)
    (hgs : Summable fun n => if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj (2 * C) |C₀| θ L n else 0)
    (hD : ∀ I n z, ‖Dop I n z‖ ≤ (if InPiece L I n then CD * log (Xof L I) / Hof L I else 0) * ‖z‖)
    (hpm : ∀ I, RetI L I → ∀ S : Finset ℕ, (∀ n ∈ S, InPiece L I n ∧ ¬ n.Prime) →
      ∑ n ∈ S, maj (2 * C) |C₀| θ L n ≤ δ * Xof L I ^ (-θ) * Hof L I / log (Xof L I) ^ 4)
    {u : ℕ × ℕ × ℕ → Fin 2 → ℂ} (hu : ∀ I, ‖u I‖ ≤ rho L θ I)
    (hadm : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p))
    (hbloc : ∀ p : ℕ, p.Prime → L ≤ p → ‖cOf (pieceOf L) (vOf L) u p‖ ≤ locmaj C |C₀| θ L p 1)
    (hfix : ∀ I, u I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (hsum : ∀ I, Summable fun n => row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n))
    (f : ℕ → ℂ) {CA Cf : ℝ} (hA : ∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m)
    (hf : ∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) :
    MasterEq S L ε u K V Ev Dop f := by
  have hL1 : 1 ≤ L := by omega
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hr' : ∀ n, ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ ≤ maj (2 * C) |C₀| θ L n :=
    rcoef_norm_le hS hL₀ ε hCC hadm hbloc hloc1
  have hrp : ∀ n, n.Prime → rcoef S L ε (cOf (pieceOf L) (vOf L) u) n = 0 := fun n hn => by
    unfold rcoef
    exact ite_eq_left hn
  have hEw := ev_weight (by linarith : (0 : ℝ) ≤ 2 * C) hθ _ (fun n => ‖Ev n‖) hr' hrp
    (fun n => norm_nonneg _) hE1 hgs
  obtain ⟨dcf, hdcf⟩ : ∃ g : ℕ × ℕ × ℕ → ℝ,
      g = fun I => if RetI L I then CD * log (Xof L I) / Hof L I else 0 := ⟨_, rfl⟩
  have hdcf0 : ∀ I, 0 ≤ dcf I := fun I => by
    rw [hdcf]
    dsimp only
    split_ifs with hI
    · exact div_nonneg (mul_nonneg hCD (log_nonneg (by linarith [xof_ge hL1 hI])))
        (hof_pos hL1 hI).le
    · exact le_rfl
  have hD' : ∀ I n z, ‖Dop I n z‖ ≤ (if InPiece L I n then dcf I else 0) * ‖z‖ := by
    intro I n z
    have h := hD I n z
    by_cases hin : InPiece L I n
    · rw [ite_eq_left hin] at h ⊢
      rw [hdcf]
      dsimp only
      rw [ite_eq_left hin.1]
      exact h
    · rw [ite_eq_right hin] at h ⊢
      exact h
  have hDf : ∀ I, Summable (fun n : ℕ => ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ *
      (if InPiece L I n then dcf I else 0)) ∧ ∑' n : ℕ, ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ *
      (if InPiece L I n then dcf I else 0) ≤ 1 := by
    intro I
    by_cases hI : RetI L I
    · have hdI : dcf I = CD * log (Xof L I) / Hof L I := by
        rw [hdcf]
        exact ite_eq_left hI
      obtain ⟨hs1, hs2⟩ := dop_fiber hL1 _ hr' hrp I (hdcf0 I) (hpm I hI)
      refine ⟨hs1, hs2.trans ?_⟩
      rw [hdI]
      have hX3 : 3 ≤ Xof L I := hL3r.trans (xof_ge hL1 hI)
      have h1 := dop_le (θ := θ) hCD hδ (hof_pos hL1 hI) (one_le_log_of hX3) (by linarith)
      have h2 := A_le_one hθ.le hX3
      linarith
    · have hz : (fun n : ℕ => ‖rcoef S L ε (cOf (pieceOf L) (vOf L) u) n‖ *
          (if InPiece L I n then dcf I else 0)) = fun _ => 0 := by
        funext n
        rw [ite_eq_right (fun h => hI h.1), mul_zero]
      rw [hz]
      exact ⟨summable_zero, by simp⟩
  have hKb : ∀ I z, ‖K I z‖ ≤ ‖z‖ := by
    intro I z
    by_cases hI : RetI L I
    · have hX : (L : ℝ) ≤ Xof L I := xof_ge hL1 hI
      have hX3 : 3 ≤ Xof L I := hL3r.trans hX
      have hk : 0 ≤ CK * Xof L I ^ (-σ) * log (Xof L I) :=
        mul_nonneg (mul_nonneg hCK (rpow_nonneg (by linarith) _)) (log_nonneg (by linarith))
      have hk1 := k_le_one hk hM0 hθ.le hX3 (small_le hCK hM0 hη hX3 (hsm _ hX))
      exact (hK I hI z).trans (mul_le_of_le_one_left (norm_nonneg _) hk1)
    · rw [hK0 I hI]
      simp
  have hBn : ∀ n, ‖eulerCoeff (corrFactor S L ε (cOf (pieceOf L) (vOf L) u)) n‖ ≤ n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact (eulerCoeff_norm_le (corrFactor_bound hS hL₀ ε hCC hadm hbloc hloc1) hn).trans
        (maj_le_self (by linarith) hθ.le hn hX₂)
  exact master_clause hS hL₀ hL1 ε (R := 1) (fun I => (hu I).trans (rho_le_one hL3 hθ.le I))
    hadm K V Ev Dop hfix hsum hKb hEw dcf hdcf0 hD' (fun I => (hDf I).1) (fun I => (hDf I).2)
    hBn f hA hf

theorem twfixed [CompleteSpace F] {d : ℕ} {S : LocalData} {C₀ : ℝ} {L₀ : ℕ} (hS : IsLocalData d S C₀ L₀)
    {θ σ κ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθσ : θ < σ) (hθκ : θ < κ) (hκ : κ < 1 / 1500)
    (lam : ℕ → ℝ) {CK CE Cul CD : ℝ} (hCK : 0 ≤ CK) (hCE : 0 ≤ CE) (hCD : 0 ≤ CD)
    (hCul : 0 ≤ Cul) :
    ∃ L₁ : ℕ, L₀ ≤ L₁ ∧ ∀ L : ℕ, L₁ ≤ L → ∀ (ε : ℕ → ℤˣ)
      (K : ℕ × ℕ × ℕ → (Fin 2 → ℂ) →L[ℝ] F) (V : F →L[ℝ] ℝ)
      (Ev : ℕ → F →L[ℝ] ℂ) (Dop : ℕ × ℕ × ℕ → ℕ → (Fin 2 → ℂ) →ₗ[ℝ] ℂ),
      (∀ g, |V g| ≤ ‖g‖) →
      (∀ I, ¬ RetI L I → K I = 0) →
      (∀ I, RetI L I → ∀ z, ‖K I z‖ ≤ CK * Xof L I ^ (-σ) * log (Xof L I) * ‖z‖) →
      (∀ g, ‖Ev 1 g‖ ≤ CE * ‖g‖) →
      (∀ a, ∀ ij ∈ retFin L a, ∀ n : ℕ, (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 →
        ∀ g, ‖Ev n g‖ ≤ CE * lvP L a ^ (-(lam ij.1) - 0.004) * ‖g‖) →
      (∀ a i, ∑ _ij ∈ (retFin L a).filter (fun ij => ij.1 = i), mainLevels.len (lvP L a) i ≤
        Cul * lvP L a ^ lam i) →
      (∀ I n z, ‖Dop I n z‖ ≤ (if InPiece L I n then CD * log (Xof L I) / Hof L I else 0) * ‖z‖) →
      ∀ (Kset : ℕ × ℕ × ℕ → Set (Fin 2 → ℂ)), (∀ I, IsClosed (Kset I)) → (∀ I, 0 ∈ Kset I) →
      (∀ u : ℕ × ℕ × ℕ → Fin 2 → ℂ, (∀ I, ‖u I‖ ≤ rho L θ I) →
        (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p)) →
        (∀ I, u I ∈ Kset I) → ∀ I,
        seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
          (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n) ∈ Kset I) →
      ∃ u : ℕ × ℕ × ℕ → Fin 2 → ℂ, (∀ I, ‖u I‖ ≤ rho L θ I) ∧
        (∀ I, u I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
          (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n)) ∧
        (∀ I, Summable fun n => row (phiOf K Ev Dop I n)
          (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n)) ∧
        (∀ I, u I ∈ Kset I) ∧
        (∀ p : ℕ, p.Prime → L ≤ p →
          ‖cOf (pieceOf L) (vOf L) u p‖ ≤ (p : ℝ) ^ (-θ) * log p ^ (-3 : ℝ)) ∧
        (∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p)) ∧
        (∀ (f : ℕ → ℂ) (CA Cf : ℝ), (∀ m, ‖eulerCoeff (initFactor S ε) m‖ ≤ CA * m) →
          (∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) → MasterEq S L ε u K V Ev Dop f) ∧
        ∀ u' : ℕ × ℕ × ℕ → Fin 2 → ℂ, (∀ I, ‖u' I‖ ≤ rho L θ I) →
          (∀ I, u' I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
            (rcoef S L ε (cOf (pieceOf L) (vOf L) u') n)) → u' = u := by
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max 1 |C₀| := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hCdef ▸ le_max_left _ _
  have hCC : |C₀| ≤ C := hCdef ▸ le_max_right _ _
  obtain ⟨Lr, -, hrm⟩ := row_mass (C := 2 * C) (C0 := |C₀|) (by linarith) (abs_nonneg _)
    hθ.le hθκ hκ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (2 : ℝ) ^ (-0.004 : ℝ) := ⟨_, rfl⟩
  have hq1 : q < 1 := hq ▸ rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  obtain ⟨MG, hMG⟩ : ∃ x : ℝ, x = 8 * CE * Cul / (1 - q) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = CE + MG := ⟨_, rfl⟩
  have hMG0 : 0 ≤ MG := by
    rw [hMG]
    exact div_nonneg (by positivity) (by linarith)
  have hM0 : 0 ≤ M := by
    rw [hM]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = 1 / (256 * (CD + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨Lp, -, hpm⟩ := piece_mass_gen (C := 2 * C) (C0 := |C₀|) (by linarith) (abs_nonneg _)
    hθ.le hθκ hκ δ hδ0
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = 1 / (256 * CK * (1 + M) + 1) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_small (r := 4) (by linarith : 0 < σ - θ) hη0)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop C)
  obtain ⟨X₂, hX₂⟩ := maj_cond_eventually (C := C) (C0 := |C₀|) (θ := θ) (by linarith)
    (abs_nonneg _) (by linarith)
  refine ⟨max (max (max L₀ Lr) (max Lp 3)) (max (max ⌈X₀⌉₊ ⌈X₁⌉₊) ⌈X₂⌉₊), by omega, ?_⟩
  intro L hL ε K V Ev Dop hV hK0 hK hE1 hEv hul hD Kset hKc hK0' hinv
  have hL₀ : L₀ ≤ L := by omega
  have hLr : Lr ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hL3 : 3 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLX₀ : X₀ ≤ L :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast (show ⌈X₀⌉₊ ≤ L by omega))
  have hLX₁ : X₁ ≤ L :=
    (Nat.le_ceil X₁).trans (by exact_mod_cast (show ⌈X₁⌉₊ ≤ L by omega))
  have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hloc : ∀ p : ℕ, p.Prime → L ≤ p → locmaj C |C₀| θ L p 1 ≤ 1 / Real.log p ∧
      locmaj C |C₀| θ L p 1 ≤ 1 := by
    intro p _ hpL
    have hpr : (L : ℝ) ≤ p := by exact_mod_cast hpL
    rw [locmaj_one hpL]
    exact loc_le hθ.le (hL3r.trans hpr) (hX₁ _ (hLX₁.trans hpr)) hC1
  have hρp1 : ∀ p : ℕ, p.Prime → L ≤ p →
      2 * rho L θ (pieceOf L p) ≤ (p : ℝ) ^ (-θ) * log p ^ (-3 : ℝ) := by
    intro p _ hpL
    have hin := pieceOf_spec hL1 hpL
    obtain ⟨-, b2, b3, b4, -, -⟩ := piece_bounds hL1 hin
    have hX3 : 3 ≤ Xof L (pieceOf L p) := hL3r.trans (xof_ge hL1 hin.1)
    have hp2 : (p : ℝ) ≤ 2 * Xof L (pieceOf L p) := by
      have := (hof_pos hL1 hin.1).le
      have h5 : Hof L (pieceOf L p) ≤ Xof L (pieceOf L p) :=
        (piece_facts hL1 hin.1).2.2.1.trans (piece_facts hL1 hin.1).1
      linarith
    have h := rho_prime hθ.le (le_refl 1) hX3 b2 hp2
    rw [one_mul] at h
    rw [rho_ret hin.1]
    exact h
  have hρp : ∀ p : ℕ, p.Prime → L ≤ p → 2 * rho L θ (pieceOf L p) ≤ locmaj C |C₀| θ L p 1 := by
    intro p hp hpL
    rw [locmaj_one hpL]
    have hpr : (L : ℝ) ≤ p := by exact_mod_cast hpL
    have hlp : 0 < log (p : ℝ) := by linarith [one_le_log_of (hL3r.trans hpr)]
    refine (hρp1 p hp hpL).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (rpow_nonneg hlp.le _) hC1)
      (rpow_nonneg (Nat.cast_nonneg _) _)
  have hρ0 : ∀ I, 0 ≤ rho L θ I := fun I => by
    by_cases hI : RetI L I
    · exact rho_nonneg L θ (Or.inl (by linarith [xof_ge hL1 hI]))
    · exact rho_nonneg L θ (Or.inr hI)
  have hsm : ∀ X : ℝ, (L : ℝ) ≤ X → X ^ (-(σ - θ)) * log X ^ (4 : ℝ) ≤ η :=
    fun X hX => hX₀ X (hLX₀.trans hX)
  have hE1' : ‖Ev 1‖ ≤ CE := ContinuousLinearMap.opNorm_le_bound _ hCE hE1
  have hEvb : ∀ a, ∀ ij ∈ retFin L a, ∀ n : ℕ,
      (n : ℝ) ∈ mainLevels.piece (lvP L a) ij.1 ij.2 →
      ‖Ev n‖ ≤ CE * lvP L a ^ (-(lam ij.1) - 0.004) := by
    intro a ij hij n hn
    have hP := lvP_one hL1 a
    exact ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hCE (rpow_nonneg (by linarith) _)) (hEv a ij hij n hn)
  obtain ⟨hgs, hgb⟩ := hrm L hLr (fun n => ‖Ev n‖) lam CE Cul hCE (fun n => norm_nonneg _) hEvb hul
  have hgb' : ∑' n, (if L ≤ n ∧ ¬ n.Prime then ‖Ev n‖ * maj (2 * C) |C₀| θ L n else 0) ≤ MG := by
    refine hgb.trans ?_
    have hLq : (L : ℝ) ^ (-0.004 : ℝ) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [hMG, ← hq]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ 8 * CE * Cul := by positivity
    calc 8 * CE * Cul * (L : ℝ) ^ (-0.004 : ℝ) ≤ 8 * CE * Cul * 1 :=
          mul_le_mul_of_nonneg_left hLq this
      _ = 8 * CE * Cul := mul_one _
  have hrowb := row_piece K Ev Dop (C := 2 * C) (C0 := |C₀|) (by linarith) hθ hθ1 hL3 hCK hCD
    hM0 hη hδ (le_of_eq hM.symm) hsm hK0 hK hE1' hgs hgb' hD (fun I hI => hpm L hLp I hI)
  have hseed := seed_piece K V hV hL3 hθ1 hCK hM0 hη hsm hK0 hK
  have hconv : ∀ u' : ℕ × ℕ × ℕ → Fin 2 → ℂ, ∀ I,
      ∑' n, rowP K Ev Dop I n (rcoef S L ε (cOf (pieceOf L) (vOf L) u') n) =
      ∑' n, row (phiOf K Ev Dop I n) (rcoef S L ε (cOf (pieceOf L) (vOf L) u') n) :=
    fun u' I => tsum_congr fun n => rowP_apply_rcoef K Ev Dop I S L ε _ n
  obtain ⟨u, hu, hfix, huK, huniq⟩ := twfixed_abstract hS hL₀ ε hCC (pieceOf L) (vOf L)
    (fun p _ hpL => vOf_mem hL1 hpL) (rho L θ) hρ0 hρp
    (fun p hp hpL => (hloc p hp hpL).2) (fun p hp hpL => (hloc p hp hpL).1)
    (seedOf K V) (rowP K Ev Dop) hseed (fun I => (hrowb I).1) (fun I => (hrowb I).2) Kset hKc
    hK0' (fun u hu huK I => by
      rw [hconv u I]
      refine hinv u hu (fun p hp hpL => ?_) huK I
      calc ‖cOf (pieceOf L) (vOf L) u p‖ ≤ 2 * ‖u (pieceOf L p)‖ := norm_cOf_le (vOf_mem hL1 hpL)
        _ ≤ 2 * rho L θ (pieceOf L p) := by linarith [hu (pieceOf L p)]
        _ ≤ locmaj C |C₀| θ L p 1 := hρp p hp hpL
        _ ≤ 1 / Real.log p := (hloc p hp hpL).1)
  have hcb : ∀ p : ℕ, p.Prime → L ≤ p →
      ‖cOf (pieceOf L) (vOf L) u p‖ ≤ 2 * rho L θ (pieceOf L p) := by
    intro p _ hpL
    calc ‖cOf (pieceOf L) (vOf L) u p‖ ≤ 2 * ‖u (pieceOf L p)‖ := norm_cOf_le (vOf_mem hL1 hpL)
      _ ≤ 2 * rho L θ (pieceOf L p) := by linarith [hu (pieceOf L p)]
  have hadm : ∀ p : ℕ, p.Prime → L ≤ p → Admissible p (cOf (pieceOf L) (vOf L) u p) :=
    fun p hp hpL => ((hcb p hp hpL).trans (hρp p hp hpL)).trans (hloc p hp hpL).1
  have hbloc : ∀ p : ℕ, p.Prime → L ≤ p →
      ‖cOf (pieceOf L) (vOf L) u p‖ ≤ locmaj C |C₀| θ L p 1 :=
    fun p hp hpL => (hcb p hp hpL).trans (hρp p hp hpL)
  have hfix' : ∀ I, u I = seedOf K V I - ∑' n, row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n) :=
    fun I => (hfix I).trans (by rw [hconv u I])
  have hsum : ∀ I, Summable fun n => row (phiOf K Ev Dop I n)
      (rcoef S L ε (cOf (pieceOf L) (vOf L) u) n) := by
    intro I
    refine Summable.of_norm_bounded (hrowb I).1 fun n => ?_
    rw [← rowP_apply_rcoef K Ev Dop I S L ε _ n]
    refine ((rowP K Ev Dop I n).le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_left (rcoef_norm_le hS hL₀ ε hCC hadm hbloc
      (fun p hp hpL => (hloc p hp hpL).2) n) (norm_nonneg _)
  have hLX₂ : X₂ ≤ L :=
    (Nat.le_ceil X₂).trans (by exact_mod_cast (show ⌈X₂⌉₊ ≤ L by omega))
  refine ⟨u, hu, hfix', hsum, huK,
    fun p hp hpL => (hcb p hp hpL).trans (hρp1 p hp hpL), hadm,
    fun f CA Cf hA hf => fixed_master hS hL₀ hL3 ε hθ hC1 hCC hCK hCD hM0 hη hδ hsm
      (fun p hp hpL => (hloc p hp hpL).2)
      (fun p _ hpL => hX₂ p (hLX₂.trans (by exact_mod_cast hpL))) K V Ev Dop hK0 hK hE1' hgs hD
      (fun I hI => hpm L hLp I hI) hu hadm hbloc hfix' hsum f hA hf,
    fun u' hu' hfix'' => huniq u' hu' fun I => (hfix'' I).trans (by rw [hconv u' I])⟩

end Main

end Selberg.FixedPoint
