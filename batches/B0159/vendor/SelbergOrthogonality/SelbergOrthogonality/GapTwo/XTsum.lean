module

public import SelbergOrthogonality.GapTwo.RayPoly
public import SelbergOrthogonality.GapTwo.TermN
public import SelbergOrthogonality.GapTwo.RmBound
public import SelbergOrthogonality.GapTwo.XMeas

@[expose] public section

noncomputable section

open Real Complex MeasureTheory Set Filter Topology ComplexConjugate

namespace Selberg.GapTwo.XTS

def Qneg (A : Archimedean) (σ : ℝ) : ℝ :=
  ‖(2 * π / A.degree : ℂ)‖ * ‖cexp (σ * ((logB A : ℂ) - I * π * A.degree / 2))‖

def Qpos (A : Archimedean) (σ : ℝ) : ℝ :=
  ‖(2 * π / A.degree : ℂ)‖ * ‖cexp (σ * ((logB A : ℂ) + I * π * A.degree / 2))‖

theorem Qneg_nonneg (A : Archimedean) (σ : ℝ) : 0 ≤ Qneg A σ := by
  unfold Qneg; positivity

theorem Qpos_nonneg (A : Archimedean) (σ : ℝ) : 0 ≤ Qpos A σ := by
  unfold Qpos; positivity

theorem Tm_norm (A : Archimedean) (hd1 : 1 ≤ A.degree) {f : Phase} {dd : ℝ} (hf : f.Good dd)
    {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ} (ℓ : ℕ)
    (hσ₀ : 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c) {sg : ℝ} (hsg : sg = -1 ∨ sg = 1)
    {n : ℕ} (hn : n ≠ 0) :
    ‖Tm A f X c σ sg ℓ n‖ = ‖(2 * π / A.degree : ℂ)‖ *
      ‖cexp (σ * ((logB A : ℂ) + sg * I * π * A.degree / 2))‖ * (n : ℝ) ^ (σ - 1) *
        ‖RayInt f X ((logB A : ℂ) + sg * I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n
          (-sg * psiX f X)‖ := by
  rw [Tm_eq_ray A hd1 hf hX hc hc' ℓ hσ₀ hsg hn, norm_mul, norm_mul, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
    show ((σ : ℂ) - 1).re = σ - 1 by simp]
  ring

theorem Tm_norm_neg (A : Archimedean) (hd1 : 1 ≤ A.degree) {f : Phase} {dd : ℝ}
    (hf : f.Good dd) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ}
    (ℓ : ℕ) (hσ₀ : 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c) {n : ℕ} (hn : n ≠ 0) :
    ‖Tm A f X c σ (-1) ℓ n‖ = Qneg A σ * (n : ℝ) ^ (σ - 1) *
      ‖RayInt f X ((logB A : ℂ) - I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n (psiX f X)‖ := by
  have e1 : (logB A : ℂ) + ((-1 : ℝ) : ℂ) * I * π * A.degree / 2 =
      (logB A : ℂ) - I * π * A.degree / 2 := by
    push_cast; ring
  have e2 : -(-1 : ℝ) * psiX f X = psiX f X := by ring
  rw [Tm_norm A hd1 hf hX hc hc' ℓ hσ₀ (Or.inl rfl) hn, e1, e2, Qneg]

theorem Tm_norm_pos (A : Archimedean) (hd1 : 1 ≤ A.degree) {f : Phase} {dd : ℝ}
    (hf : f.Good dd) {X : ℝ} (hX : 0 < X) {c : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) {σ : ℝ}
    (ℓ : ℕ) (hσ₀ : 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c) {n : ℕ} (hn : n ≠ 0) :
    ‖Tm A f X c σ 1 ℓ n‖ = Qpos A σ * (n : ℝ) ^ (σ - 1) *
      ‖RayInt f X ((logB A : ℂ) + I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n
        (-psiX f X)‖ := by
  have e1 : (logB A : ℂ) + ((1 : ℝ) : ℂ) * I * π * A.degree / 2 =
      (logB A : ℂ) + I * π * A.degree / 2 := by
    push_cast; ring
  have e2 : -(1 : ℝ) * psiX f X = -psiX f X := by ring
  rw [Tm_norm A hd1 hf hX hc hc' ℓ hσ₀ (Or.inr rfl) hn, e1, e2, Qpos]

theorem alphaL_pos {A : Archimedean} {σ c : ℝ} (hd1 : 1 < A.degree) (hσ0 : σ ≤ 0)
    (hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)) (ℓ : Fin 2) :
    0 < (alphaL A ℓ).re - A.degree * σ ∧ 0 < (alphaL A ℓ).re - A.degree * σ - A.degree * c := by
  have hℓ : ((ℓ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ℓ.isLt
  have hdσ : A.degree * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hσ0
  have e : A.degree * (σ + c) = A.degree * σ + A.degree * c := mul_add _ _ _
  rw [alphaL_re]
  constructor <;> linarith

theorem termN_norm_le (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (c σ : ℝ) (n : ℕ)
    (X : ℝ) :
    ‖termN A cp cm f c σ n X‖ ≤ ∑ ℓ : Fin 2, (‖cp ℓ‖ * ‖Tm A f X c σ (-1) ℓ n‖ +
      ‖cm ℓ‖ * ‖Tm A f X c σ 1 ℓ n‖) + ‖Rm A cp cm f X c σ n‖ := by
  unfold termN
  calc _ ≤ ‖∑ ℓ : Fin 2, (cp ℓ * Tm A f X c σ (-1) ℓ n + cm ℓ * Tm A f X c σ 1 ℓ n)‖ +
        ‖Rm A cp cm f X c σ n‖ := norm_add_le _ _
    _ ≤ _ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ => ?_)
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]

theorem termN_meas (A : Archimedean) (cp cm : Fin 2 → ℂ) {f : Phase} {d₀ : ℝ} (hf : f.Good d₀)
    (c σ : ℝ) (n : ℕ) :
    AEStronglyMeasurable (termN A cp cm f c σ n) (volume.restrict (Ioi (1:ℝ))) := by
  have h1 : AEStronglyMeasurable (fun X => ∑ ℓ : Fin 2,
      (cp ℓ * Tm A f X c σ (-1) ℓ n + cm ℓ * Tm A f X c σ 1 ℓ n)) (volume.restrict (Ioi (1:ℝ))) :=
    Finset.aestronglyMeasurable_fun_sum _ fun ℓ _ =>
      ((Tm_meas A hf c σ (-1) ℓ n).const_mul (cp ℓ)).add ((Tm_meas A hf c σ 1 ℓ n).const_mul (cm ℓ))
  exact h1.add (Rm_meas A cp cm hf c σ n)

theorem termN_unif {A : Archimedean} (hd1 : 1 < A.degree) {f : Phase} (hf : f.Good A.degree)
    {c σ : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) (hσ0 : σ ≤ 0)
    (hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)) (cp cm : Fin 2 → ℂ) {B : ℝ}
    (hB : ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 → ‖Rm A cp cm f X c σ n‖ ≤ B * (n : ℝ) ^ (σ + c - 1))
    {n : ℕ} (hn : n ≠ 0) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ‖termN A cp cm f c σ n X‖ ≤ C := by
  have hp := alphaL_pos (c := c) hd1 hσ0 hα
  have hI : ∀ ℓ : Fin 2, ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      ‖RayInt f X ((logB A : ℂ) - I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n (psiX f X)‖ ≤
        C :=
    fun ℓ => rayI_unif hd1 hf (logB A) (hp ℓ).1 hn
  have hJ := fun ℓ : Fin 2 => rayJ_bound hf hd1.le (logB A) (hp ℓ).1
  choose CI hCI using hI
  choose KJ hKJ using hJ
  refine ⟨∑ ℓ : Fin 2, (‖cp ℓ‖ * (Qneg A σ * (n : ℝ) ^ (σ - 1) * CI ℓ) +
      ‖cm ℓ‖ * (Qpos A σ * (n : ℝ) ^ (σ - 1) * (KJ ℓ * (n : ℝ) ^ (-f.lowexp)))) +
      B * (n : ℝ) ^ (σ + c - 1), fun X hX => ?_⟩
  have hX0 : (0:ℝ) < X := by linarith
  refine (termN_norm_le A cp cm f c σ n X).trans
    (add_le_add (Finset.sum_le_sum fun ℓ _ => ?_) (hB X hX n hn))
  rw [Tm_norm_neg A hd1.le hf hX0 hc hc' ℓ (hp ℓ).2 hn,
    Tm_norm_pos A hd1.le hf hX0 hc hc' ℓ (hp ℓ).2 hn]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCI ℓ X hX)
      (mul_nonneg (Qneg_nonneg A σ) (by positivity))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hKJ ℓ X hX n hn)
      (mul_nonneg (Qpos_nonneg A σ) (by positivity))) (norm_nonneg _))

theorem termN_poly {A : Archimedean} (hd1 : 1 < A.degree) {f : Phase} (hf : f.Good A.degree)
    {c σ : ℝ} (hc : -f.lowexp < c) (hc' : c < 0) (hσ0 : σ ≤ 0)
    (hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)) (cp cm : Fin 2 → ℂ) {B : ℝ}
    (hB : ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 → ‖Rm A cp cm f X c σ n‖ ≤ B * (n : ℝ) ^ (σ + c - 1)) :
    ∃ k : ℕ, ∃ n0 : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, n0 ≤ n → n ≠ 0 → ∀ X : ℝ, 1 ≤ X →
      ‖termN A cp cm f c σ n X‖ ≤
        K * (n : ℝ) ^ (max (σ - 1 - f.lowexp) (σ + c - 1)) * (1 + X ^ k) := by
  have hp := alphaL_pos (c := c) hd1 hσ0 hα
  have hI : ∀ ℓ : Fin 2, ∃ k : ℕ, ∃ n0 : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n0 ≤ n → ∀ X : ℝ, 1 ≤ X →
      ‖RayInt f X ((logB A : ℂ) - I * π * A.degree / 2) (alphaL A ℓ) A.degree σ n (psiX f X)‖ ≤
        C * (n : ℝ) ^ (-f.lowexp) * (1 + X ^ k) :=
    fun ℓ => ray_poly hd1 hf (logB A) (hp ℓ).1
  have hJ := fun ℓ : Fin 2 => rayJ_bound hf hd1.le (logB A) (hp ℓ).1
  choose kI nI CI hCI0 hCI using hI
  choose KJ hKJ using hJ
  set β := max (σ - 1 - f.lowexp) (σ + c - 1)
  have hQn := Qneg_nonneg A σ
  have hQp := Qpos_nonneg A σ
  refine ⟨∑ ℓ, kI ℓ, ∑ ℓ, nI ℓ, ∑ ℓ : Fin 2, (‖cp ℓ‖ * (Qneg A σ * CI ℓ) +
      ‖cm ℓ‖ * (Qpos A σ * max (KJ ℓ) 0)) + max B 0,
    add_nonneg (Finset.sum_nonneg fun ℓ _ => add_nonneg
      (mul_nonneg (norm_nonneg _) (mul_nonneg hQn (hCI0 ℓ)))
      (mul_nonneg (norm_nonneg _) (mul_nonneg hQp (le_max_right _ _)))) (le_max_right _ _),
    fun n hn hn0 X hX => ?_⟩
  have hX0 : (0:ℝ) < X := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
  have hnpos : (0:ℝ) < n := by linarith
  have hβ1 : (n : ℝ) ^ (σ - 1 - f.lowexp) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have hβ2 : (n : ℝ) ^ (σ + c - 1) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_max_right _ _)
  have hcomb : (n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-f.lowexp) = (n : ℝ) ^ (σ - 1 - f.lowexp) := by
    rw [← Real.rpow_add hnpos]; ring_nf
  have hXk1 : (1:ℝ) ≤ 1 + X ^ (∑ ℓ, kI ℓ) := by linarith [pow_nonneg hX0.le (∑ ℓ, kI ℓ)]
  have hnβ : 0 ≤ (n : ℝ) ^ β := by positivity
  have hneg : ∀ ℓ : Fin 2, ‖Tm A f X c σ (-1) ℓ n‖ ≤
      Qneg A σ * CI ℓ * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ)) := fun ℓ => by
    have hnI : nI ℓ ≤ n :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ)) hn
    have hkI : kI ℓ ≤ ∑ ℓ, kI ℓ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ℓ)
    have hXk : 1 + X ^ kI ℓ ≤ 1 + X ^ (∑ ℓ, kI ℓ) := by
      gcongr
    rw [Tm_norm_neg A hd1.le hf hX0 hc hc' ℓ (hp ℓ).2 hn0]
    calc Qneg A σ * (n : ℝ) ^ (σ - 1) * ‖RayInt f X ((logB A : ℂ) - I * π * A.degree / 2)
          (alphaL A ℓ) A.degree σ n (psiX f X)‖
        ≤ Qneg A σ * (n : ℝ) ^ (σ - 1) * (CI ℓ * (n : ℝ) ^ (-f.lowexp) * (1 + X ^ kI ℓ)) :=
          mul_le_mul_of_nonneg_left (hCI ℓ n hnI X hX) (mul_nonneg hQn (by positivity))
      _ = Qneg A σ * CI ℓ * ((n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-f.lowexp)) * (1 + X ^ kI ℓ) := by
          ring
      _ ≤ Qneg A σ * CI ℓ * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ)) := by
          rw [hcomb]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hβ1 (mul_nonneg hQn (hCI0 ℓ))) hXk
            (by positivity) (mul_nonneg (mul_nonneg hQn (hCI0 ℓ)) hnβ)
  have hpos : ∀ ℓ : Fin 2, ‖Tm A f X c σ 1 ℓ n‖ ≤
      Qpos A σ * max (KJ ℓ) 0 * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ)) := fun ℓ => by
    rw [Tm_norm_pos A hd1.le hf hX0 hc hc' ℓ (hp ℓ).2 hn0]
    calc Qpos A σ * (n : ℝ) ^ (σ - 1) * ‖RayInt f X ((logB A : ℂ) + I * π * A.degree / 2)
          (alphaL A ℓ) A.degree σ n (-psiX f X)‖
        ≤ Qpos A σ * (n : ℝ) ^ (σ - 1) * (max (KJ ℓ) 0 * (n : ℝ) ^ (-f.lowexp)) :=
          mul_le_mul_of_nonneg_left ((hKJ ℓ X hX n hn0).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
            (mul_nonneg hQp (by positivity))
      _ = Qpos A σ * max (KJ ℓ) 0 * ((n : ℝ) ^ (σ - 1) * (n : ℝ) ^ (-f.lowexp)) * 1 := by ring
      _ ≤ Qpos A σ * max (KJ ℓ) 0 * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ)) := by
          rw [hcomb]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hβ1 (mul_nonneg hQp (le_max_right _ _)))
            hXk1 zero_le_one (mul_nonneg (mul_nonneg hQp (le_max_right _ _)) hnβ)
  have hR : ‖Rm A cp cm f X c σ n‖ ≤ max B 0 * ((n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ))) := by
    calc ‖Rm A cp cm f X c σ n‖ ≤ B * (n : ℝ) ^ (σ + c - 1) := hB X hX n hn0
      _ ≤ max B 0 * (n : ℝ) ^ β :=
          mul_le_mul (le_max_left _ _) hβ2 (by positivity) (le_max_right _ _)
      _ ≤ max B 0 * ((n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hnβ hXk1) (le_max_right _ _)
  calc ‖termN A cp cm f c σ n X‖
      ≤ ∑ ℓ : Fin 2, (‖cp ℓ‖ * ‖Tm A f X c σ (-1) ℓ n‖ + ‖cm ℓ‖ * ‖Tm A f X c σ 1 ℓ n‖) +
          ‖Rm A cp cm f X c σ n‖ := termN_norm_le A cp cm f c σ n X
    _ ≤ ∑ ℓ : Fin 2, ((‖cp ℓ‖ * (Qneg A σ * CI ℓ) + ‖cm ℓ‖ * (Qpos A σ * max (KJ ℓ) 0)) *
          ((n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ)))) +
          max B 0 * ((n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ))) := by
        refine add_le_add (Finset.sum_le_sum fun ℓ _ => ?_) hR
        calc ‖cp ℓ‖ * ‖Tm A f X c σ (-1) ℓ n‖ + ‖cm ℓ‖ * ‖Tm A f X c σ 1 ℓ n‖
            ≤ ‖cp ℓ‖ * (Qneg A σ * CI ℓ * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ))) +
                ‖cm ℓ‖ * (Qpos A σ * max (KJ ℓ) 0 * (n : ℝ) ^ β * (1 + X ^ (∑ ℓ, kI ℓ))) :=
              add_le_add (mul_le_mul_of_nonneg_left (hneg ℓ) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hpos ℓ) (norm_nonneg _))
          _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]; ring

theorem int_poly {s : ℝ} {k : ℕ} (hs : (k : ℝ) < s) :
    IntegrableOn (fun X : ℝ => X ^ (-s - 1) * (1 + X ^ k)) (Ioi 1) := by
  have h1 : IntegrableOn (fun X : ℝ => X ^ (-s - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have h2 : IntegrableOn (fun X : ℝ => X ^ (-s - 1 + (k : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  refine IntegrableOn.congr_fun (h1.add h2) (fun X hX => ?_) measurableSet_Ioi
  have hX0 : (0:ℝ) < X := lt_trans one_pos hX
  show X ^ (-s - 1) + X ^ (-s - 1 + (k : ℝ)) = X ^ (-s - 1) * (1 + X ^ k)
  rw [Real.rpow_add_natCast hX0.ne']
  ring

def Fx (a : Coeff) (A : Archimedean) (cp cm : Fin 2 → ℂ) (f : Phase) (c σ : ℝ) (u : ℂ) (n : ℕ)
    (X : ℝ) : ℂ :=
  conj (a n) * ((X : ℂ) ^ (-u - 1) * termN A cp cm f c σ n X)

end Selberg.GapTwo.XTS

namespace Selberg.GapTwo

open Selberg.GapTwo.XTS

theorem xm_tsum {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hd1 : 1 < A.degree) {f : Phase} (hf : f.Good A.degree) {c σ : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) (hσ0 : σ ≤ 0) (hσc : σ + c < 0)
    (hα : 0 < (A.degree + 1) / 2 - 1 - A.degree * (σ + c)) (cp cm : Fin 2 → ℂ) {δ C : ℝ}
    (hH : ∀ x : ℂ, -δ ≤ x.re → x.re ≤ 0 →
      ‖Hfac A x - ∑ ℓ : Fin 2, (cp ℓ * Bpow A (-1) x + cm ℓ * Bpow A 1 x) *
          Complex.Gamma ((A.degree + 1) / 2 - A.degree * x - I * theta A - ℓ)‖ ≤
        C * (1 + |x.im|) ^ (A.degree * (1 / 2 - x.re) - 2))
    (h1 : -δ ≤ σ + c) (h3 : A.degree * (1 / 2 - (σ + c)) - 2 < -1) :
    ∃ R1 : ℝ, ∀ u : ℂ, R1 < u.re →
      ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * (FX a f X σ - g σ) =
        (1 / (2 * π)) * ∑' n : ℕ, conj (a n) * XMn A cp cm f c σ n u := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨B, hB⟩ := Rm_unif hf cp cm hH hc hc' h1 hσc.le h3
  obtain ⟨k, n0, K, hK0, hpoly⟩ := termN_poly hd1 hf hc hc' hσ0 hα cp cm hB
  set β := max (σ - 1 - f.lowexp) (σ + c - 1) with hβdef
  have hβ : β < -1 := max_lt (by linarith [hf.lowexp_pos]) (by linarith)
  refine ⟨k, fun u hu => ?_⟩
  have hu0 : 0 < u.re := lt_of_le_of_lt (Nat.cast_nonneg k) hu
  have hFint : ∀ n, Integrable (Fx a A cp cm f c σ u n) (volume.restrict (Ioi (1:ℝ))) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : Fx a A cp cm f c σ u 0 = fun _ => 0 := by funext X; simp [Fx]
      rw [this]
      exact integrable_zero _ _ _
    obtain ⟨C', hC'⟩ := termN_unif hd1 hf hc hc' hσ0 hα cp cm hB hn
    exact (xm_integrable (termN_meas A cp cm hf c σ n) hC' hu0).const_mul _
  have hser : Summable fun n : ℕ => ‖a n‖ * (n : ℝ) ^ β := by
    have hs := (h.series ((-β : ℝ) : ℂ) (by simp; linarith)).LSeriesSummable
    refine hs.norm.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.norm_term_eq]
    simp only [hn, ↓reduceIte, Complex.ofReal_re]
    rw [Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]
  have hpI := int_poly (s := u.re) (k := k) hu
  have hFsum : Summable fun n => ∫ X in Ioi (1:ℝ), ‖Fx a A cp cm f c σ u n X‖ := by
    refine Summable.of_norm_bounded_eventually_nat
      (g := fun n => ‖a n‖ * (n : ℝ) ^ β * K * ∫ X in Ioi (1:ℝ), X ^ (-u.re - 1) * (1 + X ^ k))
      ((hser.mul_right K).mul_right _) ?_
    filter_upwards [eventually_ge_atTop (max n0 1)] with n hn
    have hn0 : n0 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : n ≠ 0 := by have := le_trans (le_max_right _ _) hn; omega
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
    refine setIntegral_mono_on (hFint n).norm (hpI.const_mul _) measurableSet_Ioi fun X hX => ?_
    have hX0 : (0:ℝ) < X := lt_trans one_pos hX
    rw [Fx, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_cpow_eq_rpow_re_of_pos hX0,
      show (-u - 1).re = -u.re - 1 by simp]
    calc ‖a n‖ * (X ^ (-u.re - 1) * ‖termN A cp cm f c σ n X‖)
        ≤ ‖a n‖ * (X ^ (-u.re - 1) * (K * (n : ℝ) ^ β * (1 + X ^ k))) := by
          gcongr
          exact hpoly n hn0 hn1 X hX.le
      _ = _ := by ring
  have hpt : ∀ X ∈ Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * (FX a f X σ - g σ) =
      (1 / (2 * π)) * ∑' n, Fx a A cp cm f c σ u n X := by
    intro X hX
    have hv : FX a f X σ - g σ =
        (1 / (2 * π)) * ∑' n : ℕ, conj (a n) * termN A cp cm f c σ n X :=
      voronoi_split h ha hd hf (lt_trans one_pos hX) hc hc' hσc hα cp cm
    have hF : ∀ n, Fx a A cp cm f c σ u n X =
        (X : ℂ) ^ (-u - 1) * (conj (a n) * termN A cp cm f c σ n X) := fun n => by
      rw [Fx]; ring
    rw [hv, tsum_congr hF, tsum_mul_left]
    ring
  calc ∫ X in Ioi (1:ℝ), (X : ℂ) ^ (-u - 1) * (FX a f X σ - g σ)
      = ∫ X in Ioi (1:ℝ), (1 / (2 * π)) * ∑' n, Fx a A cp cm f c σ u n X :=
        setIntegral_congr_fun measurableSet_Ioi hpt
    _ = (1 / (2 * π)) * ∑' n, ∫ X in Ioi (1:ℝ), Fx a A cp cm f c σ u n X := by
        rw [integral_const_mul, integral_tsum_of_summable_integral_norm hFint hFsum]
    _ = (1 / (2 * π)) * ∑' n : ℕ, conj (a n) * XMn A cp cm f c σ n u := by
        congr 1
        refine tsum_congr fun n => ?_
        unfold Fx XMn
        rw [integral_const_mul]

end Selberg.GapTwo
