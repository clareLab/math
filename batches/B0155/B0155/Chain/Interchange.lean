module

public import B0155.Chain.Product
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ}

theorem unitRates_apply (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) :
    unitRates G i j = if G.Adj i j then 1 else 0 := by
  unfold unitRates
  congr

theorem unitRates_nonneg (G : SimpleGraph (Fin n)) (i j : Fin n) : 0 ≤ unitRates G i j := by
  classical
  rw [unitRates_apply]
  split_ifs <;> norm_num

theorem unitRates_isSymm (G : SimpleGraph (Fin n)) : (unitRates G).IsSymm := by
  classical
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [unitRates_apply, unitRates_apply]
  exact if_congr (G.adj_comm j i) rfl rfl

theorem isReversibleRates_interchange_unitRates (k : ℕ) (G : SimpleGraph (Fin n)) :
    IsReversibleRates (interchangeRates k (unitRates G)) :=
  isReversibleRates_interchangeRates (unitRates_nonneg G)

theorem isReversibleRates_independentWalks_unitRates (k : ℕ) (G : SimpleGraph (Fin n)) :
    IsReversibleRates (independentWalksRates k (unitRates G)) :=
  isReversibleRates_independentWalksRates (unitRates_isSymm G) (unitRates_nonneg G)

def rightTranslation {k : ℕ} (ρ : Equiv.Perm (Fin k)) : (Fin k ↪ Fin n) ≃ (Fin k ↪ Fin n) where
  toFun y := ρ.toEmbedding.trans y
  invFun y := ρ.symm.toEmbedding.trans y
  left_inv y := by ext i; simp
  right_inv y := by ext i; simp

theorem coe_rightTranslation {k : ℕ} (ρ : Equiv.Perm (Fin k)) (y : Fin k ↪ Fin n) :
    ((rightTranslation ρ y : Fin k ↪ Fin n) : Fin k → Fin n) = y ∘ ρ :=
  rfl

theorem interchangeRates_rightTranslation {k : ℕ} (w : Matrix (Fin n) (Fin n) ℝ)
    (ρ : Equiv.Perm (Fin k)) (y z : Fin k ↪ Fin n) :
    interchangeRates k w (rightTranslation ρ y) (rightTranslation ρ z) =
      interchangeRates k w y z := by
  unfold interchangeRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ((rightTranslation ρ z : Fin k ↪ Fin n) : Fin k → Fin n) =
      Equiv.swap a b ∘ (rightTranslation ρ y : Fin k ↪ Fin n) ↔
      (z : Fin k → Fin n) = Equiv.swap a b ∘ y := by
    rw [coe_rightTranslation, coe_rightTranslation]
    constructor
    · intro h
      funext i
      have := congrFun h (ρ.symm i)
      simpa using this
    · intro h
      rw [h]
      rfl
  exact if_congr (and_congr_right' (and_congr h1 (rightTranslation ρ).injective.ne_iff)) rfl rfl

theorem interchange_transitive (w : Matrix (Fin n) (Fin n) ℝ) (x : Fin n ↪ Fin n) :
    ∃ e : (Fin n ↪ Fin n) ≃ (Fin n ↪ Fin n), e (Function.Embedding.refl _) = x ∧
      ∀ y z, interchangeRates n w (e y) (e z) = interchangeRates n w y z := by
  refine ⟨rightTranslation (Equiv.ofBijective x x.injective.bijective_of_finite), ?_,
    interchangeRates_rightTranslation w _⟩
  ext i
  rfl

theorem worstCaseDistance_interchange (w : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    worstCaseDistance (generator (interchangeRates n w)) t =
      totalVariation (transitionMatrix (generator (interchangeRates n w)) t
        (Function.Embedding.refl _)) (fun _ => 1 / (Fintype.card (Fin n ↪ Fin n) : ℝ)) :=
  worstCaseDistance_eq_of_transitive _ (interchange_transitive w) t

def restrictLast (m : ℕ) (x : Fin (m + 1) ↪ Fin (m + 1)) : Fin m ↪ Fin (m + 1) :=
  Fin.castSuccEmb.trans x

theorem restrictLast_injective (m : ℕ) : Function.Injective (restrictLast m) := by
  intro x y h
  have hc : ∀ i : Fin m, x (Fin.castSucc i) = y (Fin.castSucc i) := fun i =>
    DFunLike.congr_fun h i
  have hl : x (Fin.last m) = y (Fin.last m) := by
    by_contra hne
    obtain ⟨j, hj⟩ := x.injective.bijective_of_finite.2 (y (Fin.last m))
    have hjl : j ≠ Fin.last m := fun hjl => hne (hjl ▸ hj)
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hjl
    rw [hc i] at hj
    exact Fin.castSucc_ne_last i (y.injective hj)
  refine Function.Embedding.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => exact hl
  | cast i => exact hc i

theorem restrictLast_bijective (m : ℕ) : Function.Bijective (restrictLast m) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨restrictLast_injective m, ?_⟩
  rw [Fintype.card_embedding_eq, Fintype.card_embedding_eq]
  simp [Nat.descFactorial_eq_div (Nat.le_succ m)]

theorem interchangeRates_restrictLast (m : ℕ) (w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x y : Fin (m + 1) ↪ Fin (m + 1)) :
    interchangeRates m w (restrictLast m x) (restrictLast m y) =
      interchangeRates (m + 1) w x y := by
  unfold interchangeRates
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : ((restrictLast m y : Fin m ↪ Fin (m + 1)) : Fin m → Fin (m + 1)) =
      Equiv.swap a b ∘ (restrictLast m x : Fin m ↪ Fin (m + 1)) ↔
      (y : Fin (m + 1) → Fin (m + 1)) = Equiv.swap a b ∘ x := by
    constructor
    · intro h
      have : restrictLast m y = restrictLast m (x.trans (Equiv.swap a b).toEmbedding) :=
        DFunLike.coe_injective h
      exact congrArg DFunLike.coe (restrictLast_injective m this)
    · intro h
      funext i
      exact congrFun h (Fin.castSucc i)
  exact if_congr (and_congr_right' (and_congr h1 (restrictLast_injective m).ne_iff)) rfl rfl

theorem worstCaseDistance_interchange_restrictLast (m : ℕ)
    (w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) :
    worstCaseDistance (generator (interchangeRates m w)) t =
      worstCaseDistance (generator (interchangeRates (m + 1) w)) t :=
  worstCaseDistance_equiv (Equiv.ofBijective _ (restrictLast_bijective m))
    (interchangeRates_restrictLast m w) t

theorem mixingTime_interchange_restrictLast (m : ℕ)
    (w : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ε : ℝ) :
    mixingTime (generator (interchangeRates m w)) ε =
      mixingTime (generator (interchangeRates (m + 1) w)) ε :=
  mixingTime_equiv (Equiv.ofBijective _ (restrictLast_bijective m))
    (interchangeRates_restrictLast m w) ε

theorem generator_unitRates_mulVec_int (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℤ) (c : ℤ) (h : ∀ i, ∑ r, (if G.Adj i r then f i - f r else 0) = c * f i) :
    generator (unitRates G) *ᵥ (fun i => (f i : ℝ)) = (c : ℝ) • fun i => (f i : ℝ) := by
  funext i
  rw [generator_mulVec_apply (S := Fin n) (unitRates G) (fun i => (f i : ℝ)) i, Pi.smul_apply,
    smul_eq_mul]
  have h' := congrArg (fun z : ℤ => (z : ℝ)) (h i)
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [unitRates_apply]
  split_ifs <;> simp

theorem generator_interchange_unitRates_mulVec_int {k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : (Fin k ↪ Fin n) → ℤ) (c : ℤ)
    (h : ∀ x, ∑ a, ∑ b, (if a < b ∧ G.Adj a b then
      f x - f (x.trans (Equiv.swap a b).toEmbedding) else 0) = c * f x) :
    generator (interchangeRates k (unitRates G)) *ᵥ (fun x => (f x : ℝ)) =
      (c : ℝ) • fun x => (f x : ℝ) := by
  funext x
  rw [generator_interchangeRates_mulVec, Pi.smul_apply, smul_eq_mul]
  have h' := congrArg (fun z : ℤ => (z : ℝ)) (h x)
  push_cast at h'
  rw [← h']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [unitRates_apply]
  by_cases hab : a < b <;> by_cases hG : G.Adj a b <;> simp [hab, hG]

theorem totalVariation_ge_of_abs_le_one {S : Type} [Fintype S] (μ ν H : S → ℝ)
    (hH : ∀ s, |H s| ≤ 1) : (∑ s, (μ s - ν s) * H s) / 2 ≤ totalVariation μ ν := by
  unfold totalVariation
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum fun s _ => ?_
  calc (μ s - ν s) * H s ≤ |(μ s - ν s) * H s| := le_abs_self _
    _ = |μ s - ν s| * |H s| := abs_mul _ _
    _ ≤ |μ s - ν s| * 1 := mul_le_mul_of_nonneg_left (hH s) (abs_nonneg _)
    _ = |μ s - ν s| := mul_one _

end

end B0155
