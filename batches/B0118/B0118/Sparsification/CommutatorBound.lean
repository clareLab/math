module

public import B0118.Sparsification.NeighbourAverage

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

def restrictPairs (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)]
    (w : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if A i j then w i j else 0

theorem restrictPairs_apply (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)]
    (w : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    restrictPairs A w i j = if A i j then w i j else 0 :=
  rfl

theorem dirichletEnergy_nonneg {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (f : Fin n → ℝ) : 0 ≤ dirichletEnergy w f :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (sq_nonneg _)) zero_le_two

theorem dirichletEnergy_mono {a b : Matrix (Fin n) (Fin n) ℝ} (hab : ∀ i j, a i j ≤ b i j)
    (f : Fin n → ℝ) : dirichletEnergy a f ≤ dirichletEnergy b f :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hab i j) (sq_nonneg _)) zero_le_two

theorem dirichletEnergy_add_smul (w h : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (f : Fin n → ℝ) :
    dirichletEnergy (w + c • h) f = dirichletEnergy w f + c * dirichletEnergy h f := by
  unfold dirichletEnergy
  rw [mul_div_assoc', ← add_div]
  congr 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem sq_sum_commutator_le {w X h : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hX : ∀ i j, X j i = -X i j) {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k)
    (hsupp : ∀ i j, h i j ≠ 0 → A i j) (habs : ∀ i j, |h i j| ≤ w i j) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ f, |dirichletEnergy h f| ≤ δ * dirichletEnergy (restrictPairs A w) f)
    (f : Fin n → ℝ) :
    (∑ i, ∑ j, X i j * ((f i - f j) * h i j)) ^ 2 ≤
      (36 * δ ^ 2 + 16 / K) * (dirichletEnergy w f * rowEnergy w X) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hwA : ∀ i j, 0 ≤ restrictPairs A w i j := fun i j => by
    rw [restrictPairs_apply]
    split_ifs
    · exact hw.2.2 i j
    · exact le_rfl
  have hwAle : ∀ i j, restrictPairs A w i j ≤ w i j := fun i j => by
    rw [restrictPairs_apply]
    split_ifs
    · exact le_rfl
    · exact hw.2.2 i j
  have hRE := rowEnergy_nonneg hw X
  have hEf : 0 ≤ dirichletEnergy w f := dirichletEnergy_nonneg hw.2.2 f
  have hE2 : ∑ i, ∑ j, (if A i j then w i j * (X i j - (neighbourMean N K X i / 2 -
      neighbourMean N K X j / 2)) ^ 2 else 0) ≤ 4 / K * rowEnergy w X :=
    (sum_ite_sq_sub_half_le hw.1 hX hA hw.2.2 (neighbourMean N K X)).trans
      (sum_ite_sq_sub_neighbourMean_le hw hX hK hN)
  have hsplit : ∑ i, ∑ j, X i j * ((f i - f j) * h i j) =
      2 * dirichletForm h f (fun i => neighbourMean N K X i / 2) +
        ∑ i, ∑ j, h i j * (f i - f j) *
          (X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2)) := by
    simp only [dirichletForm]
    rw [show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hβ := sq_dirichletForm_le hδ (dirichletEnergy_nonneg hwA) hspec f
    (fun i => neighbourMean N K X i / 2)
  have hEAf : dirichletEnergy (restrictPairs A w) f ≤ dirichletEnergy w f :=
    dirichletEnergy_mono hwAle f
  have hEAg : dirichletEnergy (restrictPairs A w) (fun i => neighbourMean N K X i / 2) ≤
      (1 / 2 + 4 / K) * rowEnergy w X := by
    have hterm : ∀ i j, restrictPairs A w i j *
        (neighbourMean N K X i / 2 - neighbourMean N K X j / 2) ^ 2 ≤
        2 * (w i j * X i j ^ 2) + 2 * (if A i j then w i j * (X i j - (neighbourMean N K X i / 2 -
          neighbourMean N K X j / 2)) ^ 2 else 0) := by
      intro i j
      rw [restrictPairs_apply]
      split_ifs
      · nlinarith [mul_nonneg (hw.2.2 i j) (sq_nonneg (X i j + (X i j -
          (neighbourMean N K X i / 2 - neighbourMean N K X j / 2))))]
      · nlinarith [mul_nonneg (hw.2.2 i j) (sq_nonneg (X i j))]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) => Finset.sum_le_sum fun j
      (_ : j ∈ univ) => hterm i j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hX2 := sum_mul_sq_le_half_rowEnergy hw hX
    simp only [dirichletEnergy]
    rw [div_le_iff₀ two_pos]
    nlinarith [hsum, hX2, hE2]
  have hfirst : (2 * dirichletForm h f (fun i => neighbourMean N K X i / 2)) ^ 2 ≤
      4 * δ ^ 2 * (dirichletEnergy w f * ((1 / 2 + 4 / K) * rowEnergy w X)) := by
    have hA0 : 0 ≤ dirichletEnergy (restrictPairs A w) f := dirichletEnergy_nonneg hwA f
    have hB0 : 0 ≤ dirichletEnergy (restrictPairs A w) (fun i => neighbourMean N K X i / 2) :=
      dirichletEnergy_nonneg hwA _
    have hprod : dirichletEnergy (restrictPairs A w) f *
        dirichletEnergy (restrictPairs A w) (fun i => neighbourMean N K X i / 2) ≤
        dirichletEnergy w f * ((1 / 2 + 4 / K) * rowEnergy w X) :=
      mul_le_mul hEAf hEAg hB0 hEf
    calc (2 * dirichletForm h f (fun i => neighbourMean N K X i / 2)) ^ 2
        = 4 * dirichletForm h f (fun i => neighbourMean N K X i / 2) ^ 2 := by ring
      _ ≤ 4 * (δ ^ 2 * dirichletEnergy (restrictPairs A w) f *
          dirichletEnergy (restrictPairs A w) (fun i => neighbourMean N K X i / 2)) := by
        linarith [hβ]
      _ = 4 * δ ^ 2 * (dirichletEnergy (restrictPairs A w) f *
          dirichletEnergy (restrictPairs A w) (fun i => neighbourMean N K X i / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)
  have hcs : (∑ i, ∑ j, h i j * (f i - f j) *
      (X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2))) ^ 2 ≤
      (∑ i, ∑ j, |h i j| * (f i - f j) ^ 2) * ∑ i, ∑ j, |h i j| *
        (X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2)) ^ 2 :=
    sq_sum_mul_le h (fun i j => f i - f j)
      (fun i j => X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2))
  have hU : ∑ i, ∑ j, |h i j| * (f i - f j) ^ 2 ≤ 2 * dirichletEnergy w f := by
    simp only [dirichletEnergy]
    rw [show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (habs i j) (sq_nonneg _)
  have hV : ∑ i, ∑ j, |h i j| * (X i j - (neighbourMean N K X i / 2 -
      neighbourMean N K X j / 2)) ^ 2 ≤ 4 / K * rowEnergy w X := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) hE2
    split_ifs with hAij
    · exact mul_le_mul_of_nonneg_right (habs i j) (sq_nonneg _)
    · have h0 : h i j = 0 := by
        by_contra hne
        exact hAij (hsupp i j hne)
      rw [h0, abs_zero, zero_mul]
  have hU0 : 0 ≤ ∑ i, ∑ j, |h i j| * (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hsecond : (∑ i, ∑ j, h i j * (f i - f j) *
      (X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2))) ^ 2 ≤
      8 / K * (dirichletEnergy w f * rowEnergy w X) := by
    refine hcs.trans ?_
    calc (∑ i, ∑ j, |h i j| * (f i - f j) ^ 2) * ∑ i, ∑ j, |h i j| *
          (X i j - (neighbourMean N K X i / 2 - neighbourMean N K X j / 2)) ^ 2
        ≤ (2 * dirichletEnergy w f) * (4 / K * rowEnergy w X) :=
          mul_le_mul hU hV (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by linarith)
      _ = _ := by ring
  rw [hsplit]
  have hP : 0 ≤ dirichletEnergy w f * rowEnergy w X := mul_nonneg hEf hRE
  have hδK : 4 * δ ^ 2 * (1 / 2 + 4 / K) ≤ 18 * δ ^ 2 := by
    have : 4 / (K : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hKr]
      linarith
    nlinarith [sq_nonneg δ]
  have hfirst' : (2 * dirichletForm h f (fun i => neighbourMean N K X i / 2)) ^ 2 ≤
      18 * δ ^ 2 * (dirichletEnergy w f * rowEnergy w X) := by
    refine hfirst.trans ?_
    calc 4 * δ ^ 2 * (dirichletEnergy w f * ((1 / 2 + 4 / K) * rowEnergy w X))
        = 4 * δ ^ 2 * (1 / 2 + 4 / K) * (dirichletEnergy w f * rowEnergy w X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδK hP
  have key : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  refine (key _ _).trans ?_
  calc _ ≤ 2 * (18 * δ ^ 2 * (dirichletEnergy w f * rowEnergy w X)) +
        2 * (8 / K * (dirichletEnergy w f * rowEnergy w X)) := by linarith [hfirst', hsecond]
    _ = _ := by ring

theorem sq_sum_commutator_weight_le {w X : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (hX : ∀ i j, X j i = -X i j) (f : Fin n → ℝ) :
    (∑ i, ∑ j, X i j * ((f i - f j) * w i j)) ^ 2 ≤ dirichletEnergy w f * rowEnergy w X := by
  have hcs : (∑ i, ∑ j, w i j * (f i - f j) * X i j) ^ 2 ≤
      (∑ i, ∑ j, |w i j| * (f i - f j) ^ 2) * ∑ i, ∑ j, |w i j| * X i j ^ 2 :=
    sq_sum_mul_le w (fun i j => f i - f j) X
  have e : ∑ i, ∑ j, X i j * ((f i - f j) * w i j) = ∑ i, ∑ j, w i j * (f i - f j) * X i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hU : ∑ i, ∑ j, |w i j| * (f i - f j) ^ 2 = 2 * dirichletEnergy w f := by
    simp only [dirichletEnergy]
    rw [show ∀ x : ℝ, 2 * (x / 2) = x from fun x => by ring]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [abs_of_nonneg (hw.2.2 i j)]
  have hV : ∑ i, ∑ j, |w i j| * X i j ^ 2 ≤ rowEnergy w X / 2 := by
    simp only [abs_of_nonneg (hw.2.2 _ _)]
    exact sum_mul_sq_le_half_rowEnergy hw hX
  rw [e]
  refine hcs.trans ?_
  rw [hU]
  have hEf : 0 ≤ dirichletEnergy w f := dirichletEnergy_nonneg hw.2.2 f
  calc 2 * dirichletEnergy w f * ∑ i, ∑ j, |w i j| * X i j ^ 2
      ≤ 2 * dirichletEnergy w f * (rowEnergy w X / 2) :=
        mul_le_mul_of_nonneg_left hV (by linarith)
    _ = _ := by ring

end

end B0118
