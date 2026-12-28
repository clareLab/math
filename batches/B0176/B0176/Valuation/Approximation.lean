module

public import B0176.Valuation.BoundedCosets
public import B0176.Valuation.IntegralFactorization

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}

def CoefficientBound (v : AddValuation K (WithTop Γ)) (δ : Γ) (y : Fin m → Series K X) : Prop :=
  ∀ i w, (δ : WithTop Γ) ≤ v ((y i).coeff w)

theorem CoefficientBound.add {δ : Γ} {y z : Fin m → Series K X}
    (hy : CoefficientBound v δ y) (hz : CoefficientBound v δ z) :
    CoefficientBound v δ (y + z) :=
  fun i w => v.map_le_add (hy i w) (hz i w)

theorem CoefficientBound.sub {δ : Γ} {y z : Fin m → Series K X}
    (hy : CoefficientBound v δ y) (hz : CoefficientBound v δ z) :
    CoefficientBound v δ (y - z) := by
  intro i w
  rw [Pi.sub_apply, coeff_sub, sub_eq_add_neg]
  exact v.map_le_add (hy i w) (by rw [v.map_neg]; exact hz i w)

theorem CoefficientBound.mono {δ δ' : Γ} {y : Fin m → Series K X}
    (hy : CoefficientBound v δ y) (h : δ' ≤ δ) : CoefficientBound v δ' y :=
  fun i w => (WithTop.coe_le_coe.mpr h).trans (hy i w)

variable (P : Mat (Series K X) m r)

def constantImage (v : AddValuation K (WithTop Γ)) (δ : Γ) (j : Fin r) : AddSubgroup K where
  carrier := {z | ∃ u, CoefficientBound v δ (P *ᵥ u) ∧ ConstantsVanish j (coeffs u) ∧
    (u j).coeff [] = z}
  zero_mem' := ⟨0, fun i w => by
    rw [Matrix.mulVec_zero, Pi.zero_apply, coeff_zero, v.map_zero]
    exact le_top, fun _ _ => rfl, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, hu0, rfl⟩ ⟨y, hy, hy0, rfl⟩
    refine ⟨u + y, by rw [Matrix.mulVec_add]; exact hu.add hy, fun i hi => ?_, rfl⟩
    change coeffs u (i, []) + coeffs y (i, []) = 0
    rw [hu0 i hi, hy0 i hi, zero_add]
  neg_mem' := by
    rintro _ ⟨u, hu, hu0, rfl⟩
    refine ⟨-u, fun i w => ?_, fun i hi => ?_, rfl⟩
    · rw [Matrix.mulVec_neg, Pi.neg_apply, coeff_neg, v.map_neg]
      exact hu i w
    · change -coeffs u (i, []) = 0
      rw [hu0 i hi, neg_zero]

theorem mul_mem_constantImage {δ δ' : Γ} {j : Fin r} {a z : K}
    (ha : (δ' : WithTop Γ) ≤ δ + v a) (hz : z ∈ constantImage P v δ j) :
    a * z ∈ constantImage P v δ' j := by
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨fun i => u i * C a, fun i w => ?_, fun i hi => ?_, ?_⟩
  · rw [mulVec_mul_C, coeff_mul_C, v.map_mul]
    exact ha.trans (add_le_add_left (hu i w) _)
  · change (u i * C a).coeff [] = 0
    rw [coeff_mul_C, show (u i).coeff [] = 0 from hu0 i hi, zero_mul]
  · rw [coeff_mul_C, mul_comm]

variable {T : Set Γ}

theorem constantImage_bound (hT : BddAbove T) (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (j : Fin r) :
    (∀ δ : T, constantImage P v δ.val j = ⊥) ∨
      ∃ a : K, a ≠ 0 ∧ ∀ δ : T, a ∈ constantImage P v δ.val j := by
  by_cases h : ∀ δ : T, constantImage P v δ.val j = ⊥
  · exact Or.inl h
  push Not at h
  obtain ⟨δ, hδ⟩ := h
  have hn : ¬ constantImage P v δ.val j ≤ ⊥ := fun h => hδ (bot_unique h)
  obtain ⟨z, hz, hz0⟩ := Set.not_subset.mp hn
  change z ≠ 0 at hz0
  obtain ⟨β, hβ⟩ := hT
  obtain ⟨b, hb⟩ := hsurj (β - δ.val)
  refine Or.inr ⟨b * z, mul_ne_zero (ne_zero_of_val_eq hb) hz0, fun ε => ?_⟩
  apply mul_mem_constantImage P _ hz
  rw [hb, ← WithTop.coe_add, add_comm, sub_add_cancel]
  exact WithTop.coe_le_coe.mpr (hβ ε.property)

def Approximable (T : Set Γ) (v : AddValuation K (WithTop Γ)) (y : Fin m → Series K X)
    (k : ℕ) (d : Fin r → K) : Prop :=
  ∀ δ : T, ∃ u, CoefficientBound v δ.val (y + P *ᵥ u) ∧
    ∀ i : Fin r, (i : ℕ) < k → (u i).coeff [] = d i

def ConstantCosetsIntersect (T : Set Γ) (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ (j : Fin r) (c : T → K), (∀ δ ε, δ ≤ ε → c ε - c δ ∈ constantImage P v δ.val j) →
    ∃ z, ∀ δ, z - c δ ∈ constantImage P v δ.val j

theorem constantCosetsIntersect_of_bounded (hT : BddAbove T) (hb : BoundedBallChainsIntersect v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) : ConstantCosetsIntersect P T v := by
  intro j c hmem
  let H := fun δ : T => constantImage P v δ.val j
  have hH : ∀ δ, IsIntegerModule v (H δ) := fun δ a ha _ hz =>
    mul_mem_constantImage P (le_add_of_nonneg_right ha) hz
  exact exists_mem_bounded_cosets hb c H hH
    (fun δ ε => ⟨c (max δ ε), hmem _ _ (le_max_left _ _), hmem _ _ (le_max_right _ _)⟩)
    (constantImage_bound P hT hsurj j)

theorem Approximable.extend (hT : ConstantCosetsIntersect P T v)
    {y : Fin m → Series K X} {k : ℕ} {d : Fin r → K}
    (h : Approximable P T v y k d) (hk : k < r) :
    ∃ d', Approximable P T v y (k + 1) d' ∧ ∀ i : Fin r, (i : ℕ) < k → d' i = d i := by
  let j : Fin r := ⟨k, hk⟩
  choose u hu hu0 using h
  let H := fun δ : T => constantImage P v δ.val j
  let c := fun δ => (u δ j).coeff []
  have hmem : ∀ δ ε, δ ≤ ε → c ε - c δ ∈ H δ := by
    intro δ ε hle
    refine ⟨u ε - u δ, ?_, fun i hi => ?_, rfl⟩
    · have h' := ((hu ε).mono hle).sub (hu δ)
      rw [add_sub_add_left_eq_sub] at h'
      rw [Matrix.mulVec_sub]
      exact h'
    · change (u ε i).coeff [] - (u δ i).coeff [] = 0
      rw [hu0 ε i hi, hu0 δ i hi, sub_self]
  obtain ⟨z, hz⟩ := hT j c hmem
  refine ⟨fun i => if i = j then z else d i, fun δ => ?_, fun i hi => ?_⟩
  · obtain ⟨a, ha, ha0, haz⟩ := hz δ
    refine ⟨u δ + a, ?_, fun i hi => ?_⟩
    · rw [Matrix.mulVec_add, ← add_assoc]
      exact (hu δ).add ha
    · rw [Pi.add_apply, coeff_add]
      dsimp only
      split_ifs with he
      · subst i
        rw [haz]
        change c δ + (z - c δ) = z
        abel
      · have hi' : (i : ℕ) < k := lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e => he (Fin.ext e))
        rw [hu0 δ i hi', show (a i).coeff [] = 0 from ha0 i hi', add_zero]
  · exact ite_eq_right (ne_of_lt (show i < j from hi))

end B0176.Series
