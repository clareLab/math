module

public import B0155.Labelled.Intertwining
public import B0155.Chain.Rates
public import B0155.Chain.Symmetry
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

def transpositionRates (k : ℕ) (σ τ : Equiv.Perm (Fin k)) : ℝ :=
  ∑ a, ∑ b, if a < b ∧ τ = σ * Equiv.swap a b then 1 else 0

def labelRates (n k : ℕ) (x y : Fin k ↪ Fin n) : ℝ :=
  ∑ a, ∑ b, if a < b ∧ y = (Equiv.swap a b).toEmbedding.trans x then 1 else 0

variable {n k : ℕ}

theorem generator_labelRates_mulVec (f : (Fin k ↪ Fin n) → ℝ) (x : Fin k ↪ Fin n) :
    (generator (labelRates n k) *ᵥ f) x =
      ∑ a, ∑ b, if a < b then f x - f ((Equiv.swap a b).toEmbedding.trans x) else 0 := by
  rw [generator_mulVec_apply]
  unfold labelRates
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, true_and, ite_mul, one_mul, zero_mul, ite_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hab]

theorem generator_transpositionRates_mulVec (f : Equiv.Perm (Fin k) → ℝ) (σ : Equiv.Perm (Fin k)) :
    (generator (transpositionRates k) *ᵥ f) σ =
      ∑ a, ∑ b, if a < b then f σ - f (σ * Equiv.swap a b) else 0 := by
  rw [generator_mulVec_apply]
  unfold transpositionRates
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, true_and, ite_mul, one_mul, zero_mul, ite_true]
    rw [Finset.sum_ite_eq']
    simp
  · simp [hab]

theorem transpositionRates_symm (σ τ : Equiv.Perm (Fin k)) :
    transpositionRates k σ τ = transpositionRates k τ σ := by
  unfold transpositionRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : τ = σ * Equiv.swap a b ↔ σ = τ * Equiv.swap a b := by
    constructor <;> intro h <;> rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
  exact if_congr (and_congr_right' h) rfl rfl

theorem transpositionRates_mul_left (π σ τ : Equiv.Perm (Fin k)) :
    transpositionRates k (π * σ) (π * τ) = transpositionRates k σ τ := by
  unfold transpositionRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : π * τ = π * σ * Equiv.swap a b ↔ τ = σ * Equiv.swap a b := by
    rw [mul_assoc]
    exact mul_right_inj π
  exact if_congr (and_congr_right' h) rfl rfl

theorem isReversibleRates_transpositionRates : IsReversibleRates (transpositionRates k) := by
  refine ⟨transpositionRates_symm, fun σ τ => ?_⟩
  unfold transpositionRates
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> norm_num

theorem labelRates_symm (x y : Fin k ↪ Fin n) : labelRates n k x y = labelRates n k y x := by
  unfold labelRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h : y = (Equiv.swap a b).toEmbedding.trans x ↔ x = (Equiv.swap a b).toEmbedding.trans y := by
    constructor <;> intro h <;> rw [h] <;> ext i <;> simp
  exact if_congr (and_congr_right' h) rfl rfl

theorem isReversibleRates_labelRates : IsReversibleRates (labelRates n k) := by
  refine ⟨labelRates_symm, fun x y => ?_⟩
  unfold labelRates
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  split_ifs <;> norm_num

theorem one_toEmbedding_trans (x : Fin k ↪ Fin n) :
    (1 : Equiv.Perm (Fin k)).toEmbedding.trans x = x := by
  ext i
  rfl

theorem generator_transpositionRates_mulVec_comp (x : Fin k ↪ Fin n)
    (g : (Fin k ↪ Fin n) → ℝ) :
    generator (transpositionRates k) *ᵥ (g ∘ fun π => π.toEmbedding.trans x) =
      (generator (labelRates n k) *ᵥ g) ∘ fun π => π.toEmbedding.trans x := by
  funext π
  simp only [Function.comp_apply, generator_transpositionRates_mulVec,
    generator_labelRates_mulVec]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (π * Equiv.swap a b).toEmbedding.trans x =
      (Equiv.swap a b).toEmbedding.trans (π.toEmbedding.trans x) := by
    ext i
    rfl
  rw [e]

theorem transitionMatrix_labelRates_mulVec (u : ℝ) (g : (Fin k ↪ Fin n) → ℝ)
    (x : Fin k ↪ Fin n) :
    (transitionMatrix (generator (labelRates n k)) u *ᵥ g) x =
      ∑ π, transitionMatrix (generator (transpositionRates k)) u 1 π *
        g (π.toEmbedding.trans x) := by
  have e := congrFun (transitionMatrix_mulVec_comp (generator_transpositionRates_mulVec_comp x)
    u g) 1
  simp only [Function.comp_apply, one_toEmbedding_trans] at e
  rw [← e]
  rfl

theorem transitionMatrix_transpositionRates_diag (u : ℝ) (σ : Equiv.Perm (Fin k)) :
    transitionMatrix (generator (transpositionRates k)) u σ σ =
      transitionMatrix (generator (transpositionRates k)) u 1 1 := by
  have h := transitionMatrix_apply_equiv (Equiv.mulLeft σ)
    (fun x y => transpositionRates_mul_left σ x y) u 1 1
  simpa using h

theorem transitionMatrix_transpositionRates_le (u : ℝ) (π : Equiv.Perm (Fin k)) :
    transitionMatrix (generator (transpositionRates k)) u 1 π ≤
      transitionMatrix (generator (transpositionRates k)) u 1 1 := by
  obtain ⟨P, hPd⟩ : ∃ P, P = transitionMatrix (generator (transpositionRates k)) u := ⟨_, rfl⟩
  obtain ⟨P', hP'd⟩ : ∃ P', P' = transitionMatrix (generator (transpositionRates k)) (u / 2) :=
    ⟨_, rfl⟩
  rw [← hPd]
  have hP : P = P' * P' := by
    rw [hPd, hP'd, ← transitionMatrix_add]
    congr 1
    ring
  have hdiag : ∀ σ, P σ σ = P 1 1 := fun σ => by
    rw [hPd]
    exact transitionMatrix_transpositionRates_diag u σ
  have hs : P'.IsSymm := by
    rw [hP'd]
    exact transitionMatrix_isSymm (generator_isSymm isReversibleRates_transpositionRates.1) _
  have hsq : ∀ σ, ∑ ν, P' σ ν ^ 2 = P σ σ := by
    intro σ
    rw [hP, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [sq, hs.apply σ ν]
  have h1 : P 1 π ^ 2 ≤ P 1 1 ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun ν => P' 1 ν) fun ν => P' ν π
    have e1 : ∑ ν, P' 1 ν * P' ν π = P 1 π := by rw [hP, Matrix.mul_apply]
    have e2 : ∑ ν, P' ν π ^ 2 = P 1 1 := by
      rw [← hdiag π, ← hsq π]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [hs.apply ν π]
    rw [e1, hsq 1, e2] at hcs
    nlinarith [hcs]
  have h0 : 0 ≤ P 1 1 := by
    rw [← hsq 1]
    exact Finset.sum_nonneg fun ν _ => sq_nonneg _
  nlinarith [h1, h0]

theorem trace_transitionMatrix_transpositionRates (u : ℝ) :
    Matrix.trace (transitionMatrix (generator (transpositionRates k)) u) =
      (k.factorial : ℝ) * transitionMatrix (generator (transpositionRates k)) u 1 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, transitionMatrix_transpositionRates_diag u]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem sum_mul_transitionMatrix_labelRates_le (u : ℝ) {f : (Fin k ↪ Fin n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x, f x * (transitionMatrix (generator (labelRates n k)) u *ᵥ f) x ≤
      ∑ x, f x * (transitionMatrix (generator (transpositionRates k)) u 1 1 *
        ∑ π : Equiv.Perm (Fin k), f (π.toEmbedding.trans x)) := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hf x)
  rw [transitionMatrix_labelRates_mulVec, Finset.mul_sum]
  exact Finset.sum_le_sum fun π _ =>
    mul_le_mul_of_nonneg_right (transitionMatrix_transpositionRates_le u π) (hf _)

theorem sum_sum_sum_sum_comm {α β γ δ M : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ i, ∑ j, ∑ a, ∑ b, F i j a b = ∑ a, ∑ b, ∑ i, ∑ j, F i j a b :=
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, F i j a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, F i j a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F i j a b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem generator_interchange_labelRates_commute (w : Matrix (Fin n) (Fin n) ℝ) :
    generator (interchangeRates k w) * generator (labelRates n k) =
      generator (labelRates n k) * generator (interchangeRates k w) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun g => ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  funext x
  simp only [generator_interchangeRates_mulVec, generator_labelRates_mulVec]
  have hL : ∀ i j, (if i < j then w i j * ((∑ a, ∑ b, if a < b then
      g x - g ((Equiv.swap a b).toEmbedding.trans x) else 0) -
      ∑ a, ∑ b, if a < b then g (x.trans (Equiv.swap i j).toEmbedding) -
        g ((Equiv.swap a b).toEmbedding.trans (x.trans (Equiv.swap i j).toEmbedding)) else 0)
      else 0) = ∑ a, ∑ b, if i < j ∧ a < b then w i j * (g x -
        g ((Equiv.swap a b).toEmbedding.trans x) - g (x.trans (Equiv.swap i j).toEmbedding) +
        g ((Equiv.swap a b).toEmbedding.trans (x.trans (Equiv.swap i j).toEmbedding))) else 0 := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, ite_true, true_and, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    · simp [hij]
  have hR : ∀ a b, (if a < b then (∑ i, ∑ j, if i < j then
      w i j * (g x - g (x.trans (Equiv.swap i j).toEmbedding)) else 0) -
      ∑ i, ∑ j, if i < j then w i j * (g ((Equiv.swap a b).toEmbedding.trans x) -
        g (((Equiv.swap a b).toEmbedding.trans x).trans (Equiv.swap i j).toEmbedding)) else 0
      else 0) = ∑ i, ∑ j, if i < j ∧ a < b then w i j * (g x -
        g ((Equiv.swap a b).toEmbedding.trans x) - g (x.trans (Equiv.swap i j).toEmbedding) +
        g ((Equiv.swap a b).toEmbedding.trans (x.trans (Equiv.swap i j).toEmbedding))) else 0 := by
    intro a b
    by_cases hab : a < b
    · simp only [hab, ite_true, and_true, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e : ((Equiv.swap a b).toEmbedding.trans x).trans (Equiv.swap i j).toEmbedding =
          (Equiv.swap a b).toEmbedding.trans (x.trans (Equiv.swap i j).toEmbedding) := rfl
      rw [e]
      split_ifs <;> ring
    · simp [hab]
  simp only [hL, hR]
  exact sum_sum_sum_sum_comm _

end

end B0155
