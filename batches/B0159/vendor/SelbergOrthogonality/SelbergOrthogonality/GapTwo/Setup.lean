module

public import SelbergOrthogonality.GapTwo.RayPoly
public import SelbergOrthogonality.GapTwo.TermN
public import SelbergOrthogonality.GapTwo.XMeas
public import SelbergOrthogonality.GapTwo.RmBound

@[expose] public section

noncomputable section
open Real Complex Filter Topology MeasureTheory Set

namespace Selberg.GapTwo

structure Setup (A : Archimedean) (f : Phase) (c σ : ℝ) (cp cm : Fin 2 → ℂ) (δ C : ℝ) : Prop where
  hd1 : 1 < A.degree
  hd2 : A.degree < 2
  hf : f.Good A.degree
  hc : -f.lowexp < c
  hc' : c < 0
  hσ0 : σ ≤ 0
  hσc : σ + c < 0
  hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)
  hH : ∀ x : ℂ, -δ ≤ x.re → x.re ≤ 0 →
      ‖Hfac A x - ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
          Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ)‖ ≤
        C * (1 + |x.im|) ^ (A.degree * (1 / 2 - x.re) - 2)
  h1 : -δ ≤ σ + c
  h3 : A.degree * (1 / 2 - (σ + c)) - 2 < -1

def Kn (A : Archimedean) (σ : ℝ) (n : ℕ) (L : ℂ) : ℂ :=
  (2 * π / A.degree) * ((n : ℂ) ^ ((σ : ℂ) - 1) * cexp (σ * L))

def Lneg (A : Archimedean) : ℂ := (logB A : ℂ) - I * π * A.degree / 2

def Lpos (A : Archimedean) : ℂ := (logB A : ℂ) + I * π * A.degree / 2

variable {A : Archimedean} {f : Phase} {c σ : ℝ} {cp cm : Fin 2 → ℂ} {δ C : ℝ}

theorem fin2_le (ℓ : Fin 2) : ((ℓ : ℕ) : ℝ) ≤ 1 := by
  have := ℓ.isLt
  exact_mod_cast Nat.lt_succ_iff.mp this

namespace Setup

variable (S : Setup A f c σ cp cm δ C)
include S

theorem hσ₀ (ℓ : Fin 2) : 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c := by
  rw [alphaL_re]
  have := fin2_le ℓ
  have e : A.degree * (σ + c) = A.degree * σ + A.degree * c := by ring
  linarith [S.hα]

theorem hp0 (ℓ : Fin 2) : 0 < (alphaL A ℓ).re - A.degree * σ := by
  rw [alphaL_re]
  have := fin2_le ℓ
  have h := mul_nonpos_of_nonneg_of_nonpos (by linarith [S.hd1] : (0:ℝ) ≤ A.degree) S.hσ0
  linarith [S.hd1]

theorem Tm_neg (ℓ : Fin 2) {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) :
    Tm A f X c σ (-1) ℓ n = Kn A σ n (Lneg A) *
      RayInt f X (Lneg A) (alphaL A ℓ) A.degree σ n (psiX f X) := by
  have h := Tm_eq_ray A S.hd1.le S.hf hX S.hc S.hc' ℓ (S.hσ₀ ℓ) (Or.inl rfl) hn
  have e1 : ((logB A : ℂ) + ((-1 : ℝ) : ℂ) * I * π * A.degree / 2) = Lneg A := by
    unfold Lneg; push_cast; ring
  have e2 : -(-1 : ℝ) * psiX f X = psiX f X := by ring
  rw [h, e1, e2]
  rfl

theorem Tm_pos (ℓ : Fin 2) {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : n ≠ 0) :
    Tm A f X c σ 1 ℓ n = Kn A σ n (Lpos A) *
      RayInt f X (Lpos A) (alphaL A ℓ) A.degree σ n (-psiX f X) := by
  have h := Tm_eq_ray A S.hd1.le S.hf hX S.hc S.hc' ℓ (S.hσ₀ ℓ) (Or.inr rfl) hn
  have e1 : ((logB A : ℂ) + ((1 : ℝ) : ℂ) * I * π * A.degree / 2) = Lpos A := by
    unfold Lpos; push_cast; ring
  have e2 : -(1 : ℝ) * psiX f X = -psiX f X := by ring
  rw [h, e1, e2]
  rfl

theorem Kn_ne {n : ℕ} (hn : n ≠ 0) (L : ℂ) : Kn A σ n L ≠ 0 := by
  have hd : (A.degree : ℂ) ≠ 0 := by exact_mod_cast (by linarith [S.hd1] : A.degree ≠ 0)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold Kn
  refine mul_ne_zero (div_ne_zero (by simp [Real.pi_ne_zero]) hd)
    (mul_ne_zero ?_ (Complex.exp_ne_zero _))
  exact Complex.cpow_ne_zero_iff.2 (Or.inl hn')

theorem ray_neg_meas (ℓ : Fin 2) {n : ℕ} (hn : n ≠ 0) :
    AEStronglyMeasurable (fun X : ℝ => RayInt f X (Lneg A) (alphaL A ℓ) A.degree σ n (psiX f X))
      (volume.restrict (Ioi (1:ℝ))) := by
  refine ((Tm_meas A S.hf c σ (-1) ℓ n).const_mul (Kn A σ n (Lneg A))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  rw [S.Tm_neg ℓ (lt_trans one_pos hX) hn, ← mul_assoc, inv_mul_cancel₀ (S.Kn_ne hn _), one_mul]

theorem Tm_neg_bdd (ℓ : Fin 2) {n : ℕ} (hn : n ≠ 0) :
    ∃ B : ℝ, ∀ X : ℝ, 1 ≤ X → ‖Tm A f X c σ (-1) ℓ n‖ ≤ B := by
  obtain ⟨B, hB⟩ := rayI_unif S.hd1 S.hf (logB A) (S.hp0 ℓ) hn
  refine ⟨‖Kn A σ n (Lneg A)‖ * B, fun X hX => ?_⟩
  rw [S.Tm_neg ℓ (by linarith) hn, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB X hX) (norm_nonneg _)

theorem Tm_pos_bdd : ∃ K : Fin 2 → ℝ, ∀ ℓ : Fin 2, ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 →
    ‖Tm A f X c σ 1 ℓ n‖ ≤ ‖Kn A σ n (Lpos A)‖ * (K ℓ * (n : ℝ) ^ (-f.lowexp)) := by
  choose K hK using fun ℓ : Fin 2 => rayJ_bound S.hf S.hd1.le (logB A) (S.hp0 ℓ)
  refine ⟨K, fun ℓ X hX n hn => ?_⟩
  rw [S.Tm_pos ℓ (by linarith) hn, norm_mul]
  exact mul_le_mul_of_nonneg_left (hK ℓ X hX n hn) (norm_nonneg _)

theorem Rm_bdd : ∃ B : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 →
    ‖Rm A cp cm f X c σ n‖ ≤ B * (n : ℝ) ^ (σ + c - 1) :=
  Rm_unif S.hf cp cm S.hH S.hc S.hc' S.h1 S.hσc.le S.h3

theorem termN_bdd {n : ℕ} (hn : n ≠ 0) :
    ∃ B : ℝ, ∀ X : ℝ, 1 ≤ X → ‖termN A cp cm f c σ n X‖ ≤ B := by
  choose B hB using fun ℓ : Fin 2 => S.Tm_neg_bdd ℓ hn
  obtain ⟨K, hK⟩ := S.Tm_pos_bdd
  obtain ⟨Bm, hBm⟩ := S.Rm_bdd
  refine ⟨∑ ℓ : Fin 2, (‖cp ℓ‖ * B ℓ + ‖cm ℓ‖ * (‖Kn A σ n (Lpos A)‖ * (K ℓ * (n : ℝ) ^ (-f.lowexp)))) +
    Bm * (n : ℝ) ^ (σ + c - 1), fun X hX => ?_⟩
  unfold termN
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun ℓ _ => ?_)) (hBm X hX n hn))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB ℓ X hX) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK ℓ X hX n hn) (norm_nonneg _)

theorem termN_meas (n : ℕ) :
    AEStronglyMeasurable (termN A cp cm f c σ n) (volume.restrict (Ioi (1:ℝ))) := by
  unfold termN
  refine (Finset.aestronglyMeasurable_fun_sum _ fun ℓ _ => ?_).add (Rm_meas A cp cm S.hf c σ n)
  exact ((Tm_meas A S.hf c σ (-1) ℓ n).const_mul _).add ((Tm_meas A S.hf c σ 1 ℓ n).const_mul _)

theorem XMn_holo {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (XMn A cp cm f c σ n) {u | 0 < u.re} := by
  obtain ⟨B, hB⟩ := S.termN_bdd hn
  exact xmellin_holo (S.termN_meas n) hB

end Setup

end Selberg.GapTwo
