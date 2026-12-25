module

public import B0118.Sparsification.CommutatorBound
public import B0118.Sparsification.SquareRoot
public import B0118.Sparsification.Factorization
public import B0118.Comparison.InterchangeComparison
public import B0118.Laplacian.VectorComparison
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n p : ℕ}

theorem exists_orthogonal_spectral {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), (∀ a, 0 ≤ lam a) ∧ Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧ B = U * diagonal lam * Uᵀ := by
  have hU := (hB.1.eigenvectorUnitary).2
  have h1 : star (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.star_mul_self_of_mem hU
  have h2 : (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      star (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.mul_star_self_of_mem hU
  have h3 := hB.1.spectral_theorem
  refine ⟨hB.1.eigenvectorUnitary, hB.1.eigenvalues, hB.eigenvalues_nonneg, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using h1
  · simpa [Matrix.star_eq_conjTranspose] using h2
  · simpa [Matrix.star_eq_conjTranspose, RCLike.ofReal_real_eq_id] using h3

theorem laplacian_isSymm {b : Matrix (Fin n) (Fin n) ℝ} (hb : b.IsSymm) :
    (laplacian b).IsSymm := by
  unfold laplacian
  refine IsSymm.sub ?_ hb
  exact isSymm_diagonal _

theorem posSemidef_laplacian_sub {v w : Matrix (Fin n) (Fin n) ℝ} (hv : v.IsSymm)
    (hw : w.IsSymm) (h : ∀ g, dirichletEnergy v g ≤ dirichletEnergy w g) :
    (laplacian w - laplacian v).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun g => ?_
  · rw [isHermitian_iff_isSymm]
    exact (laplacian_isSymm hw).sub (laplacian_isSymm hv)
  · simp only [star_trivial]
    rw [sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec w hw,
      dotProduct_laplacian_mulVec v hv]
    linarith [h g]

theorem posSemidef_laplacian {b : Matrix (Fin n) (Fin n) ℝ} (hb : b.IsSymm)
    (h : ∀ g, 0 ≤ dirichletEnergy b g) : (laplacian b).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun g => ?_
  · rw [isHermitian_iff_isSymm]
    exact laplacian_isSymm hb
  · simp only [star_trivial]
    rw [dotProduct_laplacian_mulVec b hb]
    exact h g

theorem sub_mul_laplacian_apply (b : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (i j : Fin n) :
    (f i - f j) * laplacian b i j = -((f i - f j) * b i j) := by
  by_cases hij : i = j
  · subst hij
    simp
  · simp [laplacian, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]

theorem rowEnergy_eq_sum (w X : Matrix (Fin n) (Fin n) ℝ) :
    rowEnergy w X = ∑ k, 2 * dirichletEnergy w (fun i => X i k) := by
  have e : ∀ k, 2 * dirichletEnergy w (fun i => X i k) =
      ∑ i, ∑ j, w i j * (X i k - X j k) ^ 2 := by
    intro k
    unfold dirichletEnergy
    ring
  simp only [e, rowEnergy, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

theorem sum_mul_mul_eq_sum_dirichletEnergy {b : Matrix (Fin n) (Fin n) ℝ} (hb : b.IsSymm)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, X i j * (laplacian b * X) i j = ∑ k, dirichletEnergy b (fun i => X i k) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dotProduct_laplacian_mulVec b hb]
  simp only [dotProduct, mulVec, Matrix.mul_apply]

theorem sum_sq_sqrt_le {w h : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (hh : h.IsSymm)
    {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k)
    (hsupp : ∀ i j, h i j ≠ 0 → A i j) (habs : ∀ i j, |h i j| ≤ w i j) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ f, |dirichletEnergy h f| ≤ δ * dirichletEnergy (restrictPairs A w) f)
    (hη : 0 < η) (hηδ : 4 * (δ ^ 2 + 1 / K) ≤ η ^ 2) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, laplacian (w + (1 / η) • h) = R * Rᵀ ∧
      (∀ k, ∑ i, R i k = 0) ∧ (∀ i j, R j i = R i j) ∧
      ∀ f, ∑ i, ∑ j, R i j ^ 2 * (f i - f j) ^ 2 ≤ 40 * dirichletEnergy w f := by
  have hη0 : η ≠ 0 := hη.ne'
  set b := w + (1 / η) • h with hb
  have hbs : b.IsSymm := hw.1.add (hh.smul _)
  have hwA : ∀ i j, restrictPairs A w i j ≤ w i j := fun i j => by
    rw [restrictPairs_apply]
    split_ifs
    · exact le_rfl
    · exact hw.2.2 i j
  have hδη : δ ≤ η / 2 := by
    have hK0 : (0 : ℝ) ≤ 1 / K := by positivity
    nlinarith [sq_nonneg (δ - η / 2), sq_nonneg (δ + η / 2)]
  have hEb : ∀ g, dirichletEnergy w g / 2 ≤ dirichletEnergy b g := by
    intro g
    rw [hb, dirichletEnergy_add_smul]
    have h1 := (abs_le.1 (hspec g)).1
    have h2 := dirichletEnergy_mono hwA g
    have h3 := dirichletEnergy_nonneg hw.2.2 g
    have h4 : 0 ≤ dirichletEnergy (restrictPairs A w) g := by
      refine dirichletEnergy_nonneg (fun i j => ?_) g
      rw [restrictPairs_apply]
      split_ifs
      · exact hw.2.2 i j
      · exact le_rfl
    have h5 : -(δ * dirichletEnergy (restrictPairs A w) g) / η ≤
        1 / η * dirichletEnergy h g := by
      rw [div_le_iff₀ hη]
      have : 1 / η * dirichletEnergy h g * η = dirichletEnergy h g := by field_simp
      linarith
    have h6 : δ * dirichletEnergy (restrictPairs A w) g / η ≤
        dirichletEnergy w g / 2 := by
      rw [div_le_iff₀ hη]
      nlinarith [mul_le_mul hδη h2 h4 (by linarith)]
    have h7 : -(δ * dirichletEnergy (restrictPairs A w) g) / η =
        -(δ * dirichletEnergy (restrictPairs A w) g / η) := by ring
    linarith
  have hBpsd : (laplacian b).PosSemidef :=
    posSemidef_laplacian hbs fun g => le_trans (by linarith [dirichletEnergy_nonneg hw.2.2 g])
      (hEb g)
  obtain ⟨U, lam, hlam, hU, hU', hBdec⟩ := exists_orthogonal_spectral hBpsd
  set D := diagonal fun a => Real.sqrt (lam a) with hD
  refine ⟨U * D * Uᵀ, ?_, ?_, ?_, ?_⟩
  · rw [hBdec, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
      diagonal_transpose]
    have e : U * diagonal (fun a => Real.sqrt (lam a)) * Uᵀ *
        (U * (diagonal (fun a => Real.sqrt (lam a)) * Uᵀ)) =
        U * (diagonal (fun a => Real.sqrt (lam a)) * (Uᵀ * U) *
          diagonal (fun a => Real.sqrt (lam a))) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    have hs : ∀ a, Real.sqrt (lam a) * Real.sqrt (lam a) = lam a :=
      fun a => Real.mul_self_sqrt (hlam a)
    rw [e, hU, Matrix.mul_one]
    simp only [diagonal_mul_diagonal, hs]
  · have hB1 : laplacian b *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      funext i
      simp [laplacian, mulVec, dotProduct, Matrix.diagonal_apply]
    have hc : ∀ a, lam a * (Uᵀ *ᵥ fun _ => (1 : ℝ)) a = 0 := by
      intro a
      have e1 : Uᵀ *ᵥ (laplacian b *ᵥ fun _ => (1 : ℝ)) =
          diagonal lam *ᵥ (Uᵀ *ᵥ fun _ => (1 : ℝ)) := by
        simp only [hBdec, mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [hB1, mulVec_zero] at e1
      have e2 := congrFun e1 a
      rw [mulVec_diagonal] at e2
      exact e2.symm
    have hc' : ∀ a, Real.sqrt (lam a) * (Uᵀ *ᵥ fun _ => (1 : ℝ)) a = 0 := by
      intro a
      rcases mul_eq_zero.1 (hc a) with h0 | h0
      · rw [h0, Real.sqrt_zero, zero_mul]
      · rw [h0, mul_zero]
    have hR1 : (U * D * Uᵀ) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      have e3 : diagonal (fun a => Real.sqrt (lam a)) *ᵥ (Uᵀ *ᵥ fun _ => (1 : ℝ)) = 0 := by
        funext a
        rw [mulVec_diagonal, hc' a]
        rfl
      rw [← mulVec_mulVec, ← mulVec_mulVec, hD, e3, mulVec_zero]
    intro k
    have hsym : ∀ i, (U * D * Uᵀ) i k = (U * D * Uᵀ) k i := by
      intro i
      have : (U * D * Uᵀ)ᵀ = U * D * Uᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
          diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.transpose_apply (U * D * Uᵀ) k i, this]
    have := congrFun hR1 k
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at this
    exact (Finset.sum_congr rfl fun i _ => hsym i).trans this
  · intro i j
    have : (U * D * Uᵀ)ᵀ = U * D * Uᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD,
        diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.transpose_apply (U * D * Uᵀ) i j, this]
  · intro f
    have hE0 : 0 ≤ dirichletEnergy w f := dirichletEnergy_nonneg hw.2.2 f
    have key := sum_sq_mul_sub_sq_le_of_spectral hlam hU hU' hBdec f (c := Real.sqrt 40) hE0
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)] at key
    refine key fun X hX => ?_
    have hX' : ∀ i j, X j i = -X i j := fun i j => by
      rw [← Matrix.transpose_apply X i j, hX, Matrix.neg_apply]
    have hterm : ∀ i j, X i j * ((f i - f j) * laplacian b i j) =
        -(X i j * ((f i - f j) * w i j)) - 1 / η * (X i j * ((f i - f j) * h i j)) := by
      intro i j
      rw [sub_mul_laplacian_apply, hb]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsplit : ∑ i, ∑ j, X i j * ((f i - f j) * laplacian b i j) =
        -(∑ i, ∑ j, X i j * ((f i - f j) * w i j)) -
          1 / η * ∑ i, ∑ j, X i j * ((f i - f j) * h i j) := by
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have ha := sq_sum_commutator_weight_le hw hX' f
    have hc := sq_sum_commutator_le hw hX' hK hA hN hsupp habs hδ hspec f
    have hR0 := rowEnergy_nonneg hw X
    have hP : 0 ≤ dirichletEnergy w f * rowEnergy w X := mul_nonneg hE0 hR0
    have hK0 : (0 : ℝ) ≤ 1 / K := by positivity
    have hcoef : 36 * δ ^ 2 + 16 / K ≤ 9 * η ^ 2 := by
      have : (16 : ℝ) / K ≤ 36 * (1 / K) := by
        rw [show (16 : ℝ) / K = 16 * (1 / K) by ring]
        nlinarith
      nlinarith
    have aux : ∀ T : ℝ, T ^ 2 ≤ (36 * δ ^ 2 + 16 / K) * (dirichletEnergy w f * rowEnergy w X) →
        (1 / η * T) ^ 2 ≤ 9 * (dirichletEnergy w f * rowEnergy w X) := by
      intro T hT
      have e : (1 / η * T) ^ 2 = T ^ 2 / η ^ 2 := by ring
      rw [e, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hcoef hP]
    have hc' := aux _ hc
    have hrow : rowEnergy w X ≤ 4 * ∑ i, ∑ j, X i j * (laplacian b * X) i j := by
      rw [rowEnergy_eq_sum, sum_mul_mul_eq_sum_dirichletEnergy hbs, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by linarith [hEb fun i => X i k]
    rw [hsplit]
    have key2 : ∀ a c : ℝ, (-a - c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := fun a c => by
      nlinarith [sq_nonneg (a - c)]
    refine (key2 _ _).trans ?_
    calc _ ≤ 2 * (dirichletEnergy w f * rowEnergy w X) +
          2 * (9 * (dirichletEnergy w f * rowEnergy w X)) := by linarith [ha, hc']
      _ = 20 * dirichletEnergy w f * rowEnergy w X := by ring
      _ ≤ 20 * dirichletEnergy w f * (4 * ∑ i, ∑ j, X i j * (laplacian b * X) i j) :=
          mul_le_mul_of_nonneg_left hrow (by linarith)
      _ = _ := by ring

theorem neg_sum_mul_swapEnergy_le_of_partialColouring (hp : 2 ≤ p)
    {w h : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w) (hh : h.IsSymm)
    {K : ℕ} (hK : 0 < K) {N : Fin n → Finset (Fin n)}
    {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (hN : ∀ i j, A i j → (N i).card = K ∧ ∀ k ∈ N i, w i j ≤ w i k)
    (hsupp : ∀ i j, h i j ≠ 0 → A i j) (habs : ∀ i j, |h i j| ≤ w i j) {δ η : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ f, |dirichletEnergy h f| ≤ δ * dirichletEnergy (restrictPairs A w) f)
    (hη : 0 < η) (hηδ : 4 * (δ ^ 2 + 1 / K) ≤ η ^ 2) (ψ : (Fin n → Fin p) → ℂ) :
    -∑ i, ∑ j, h i j * swapEnergy p ψ i j ≤
      (2920 * p + 1) * η * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
  have hη0 : η ≠ 0 := hη.ne'
  obtain ⟨R, hRR, hR1, hRs, hRf⟩ :=
    sum_sq_sqrt_le hw hh hK hA hN hsupp habs hδ hspec hη hηδ
  set v : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 0 else 2 * R i j ^ 2
    with hv
  have hvw : IsWeight v := by
    refine ⟨?_, fun i => by simp [hv], fun i j => ?_⟩
    · ext i j
      simp only [hv, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        simp
      · simp only [hij, Ne.symm hij, ↓reduceIte]
        rw [hRs]
    · simp only [hv, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · positivity
  have hw40 : IsWeight ((40 : ℝ) • w) :=
    ⟨hw.1.smul _, fun i => by simp [hw.2.1 i], fun i j => by
      simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) (hw.2.2 i j)⟩
  have hEv : ∀ g, dirichletEnergy v g ≤ dirichletEnergy ((40 : ℝ) • w) g := by
    intro g
    have e1 : dirichletEnergy v g = ∑ i, ∑ j, R i j ^ 2 * (g i - g j) ^ 2 := by
      unfold dirichletEnergy
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hv, Matrix.of_apply]
      split_ifs with hij
      · subst hij
        simp
      · ring
    have e2 : dirichletEnergy ((40 : ℝ) • w) g = 40 * dirichletEnergy w g := by
      have := dirichletEnergy_add_smul 0 w 40 g
      rw [zero_add] at this
      rw [this]
      simp [dirichletEnergy]
    rw [e1, e2]
    exact hRf g
  have hPSD := posSemidef_laplacian_sub hvw.1 hw40.1 hEv
  have hcomp := sum_mul_swapEnergy_le (kronReductionInequality p) (by omega) hvw hw40 hPSD ψ
  have hfac := neg_sum_mul_swapEnergy_le hp _ R hRR hR1 ψ
  have hd : ∀ i j, 0 ≤ swapEnergy p ψ i j := swapEnergy_nonneg ψ
  have e3 : ∑ i, ∑ j, v i j * swapEnergy p ψ i j =
      2 * ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hv, Matrix.of_apply]
    split_ifs with hij
    · subst hij
      simp [swapEnergy_self]
    · ring
  have e4 : ∑ i, ∑ j, ((40 : ℝ) • w) i j * swapEnergy p ψ i j =
      40 * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have e5 : ∑ i, ∑ j, (w + (1 / η) • h) i j * swapEnergy p ψ i j =
      ∑ i, ∑ j, w i j * swapEnergy p ψ i j +
        1 / η * ∑ i, ∑ j, h i j * swapEnergy p ψ i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  rw [e3, e4] at hcomp
  rw [e5] at hfac
  have hQw : 0 ≤ ∑ i, ∑ j, w i j * swapEnergy p ψ i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hw.2.2 i j) (hd i j)
  have hS0 : 0 ≤ ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hd i k)
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hb1 : -(1 / η * ∑ i, ∑ j, h i j * swapEnergy p ψ i j) ≤
      (2920 * p + 1) * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
    have : (p : ℝ) * ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k ≤
        2920 * p * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by
      have h2 : ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k ≤
          2920 * ∑ i, ∑ j, w i j * swapEnergy p ψ i j := by linarith
      calc (p : ℝ) * ∑ i, ∑ k, R i k ^ 2 * swapEnergy p ψ i k
          ≤ p * (2920 * ∑ i, ∑ j, w i j * swapEnergy p ψ i j) :=
            mul_le_mul_of_nonneg_left h2 hp0
        _ = _ := by ring
    nlinarith
  have e6 : -∑ i, ∑ j, h i j * swapEnergy p ψ i j =
      η * -(1 / η * ∑ i, ∑ j, h i j * swapEnergy p ψ i j) := by
    field_simp
  rw [e6]
  calc η * -(1 / η * ∑ i, ∑ j, h i j * swapEnergy p ψ i j)
      ≤ η * ((2920 * p + 1) * ∑ i, ∑ j, w i j * swapEnergy p ψ i j) :=
        mul_le_mul_of_nonneg_left hb1 hη.le
    _ = _ := by ring

end

end B0118
