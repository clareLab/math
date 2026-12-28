module

public import B0176.Series.AlgebraicallyClosed
public import B0176.Series.FiniteExtension

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {k : Type u} [Field k] {K : Type v} [Field K] {X : Type w} {a b r : ℕ}

theorem innerRank_le_of_constants (φ : k →+* K) (A : Mat (Series k X) a b)
    (P : Mat (Series K X) a r) (Q : Mat (Series K X) r b) (hPQ : A.map (map φ) = P * Q)
    (hct : ∀ (y : Fin a → Series k X) (f : Fin r → Series K X),
      (fun i => map φ (y i)) = P *ᵥ f → ∀ j, (f j).coeff [] ∈ Set.range φ) : innerRank A ≤ r := by
  let M : Set (Fin a → Series k X) := {y | ∃ f, (fun i => map φ (y i)) = P *ᵥ f}
  let T : Set (Fin a → Series k X) := {y | ∃ f, coeffVec f [] = 0 ∧
    (fun i => map φ (y i)) = P *ᵥ f}
  have hmul : ∀ {y}, y ∈ T → ∀ c : k, (fun i => y i * C c) ∈ T := by
    rintro y ⟨f, hf, he⟩ c
    refine ⟨fun j => f j * C (φ c), ?_, ?_⟩
    · funext i
      change (f i * C (φ c)).coeff [] = 0
      rw [coeff_mul_C, show (f i).coeff [] = 0 from congrFun hf i, zero_mul]
    · rw [mulVec_mul_C, ← he]
      funext i
      ext w
      simp only [coeff_map, coeff_mul_C, map_mul]
  have htail : ∀ {y}, y ∈ T → coeffVec y [] = 0 ∧
      ∀ x, (fun i => rightQuotient x (y i)) ∈ M := by
    rintro y ⟨f, hf, he⟩
    constructor
    · have h0 := coeffVec_mulVec_nil P f
      rw [hf, Matrix.mulVec_zero, ← he] at h0
      funext i
      apply φ.injective
      exact (congrFun h0 i).trans (map_zero φ).symm
    · intro x
      refine ⟨fun j => rightQuotient x (f j), ?_⟩
      rw [← rightQuotient_mulVec_of_nil P hf, ← he]
      rfl
  have hrel : ∀ {l : ℕ} (u : Fin l → Fin a → Series k X), (∀ j, u j ∈ M) → r < l →
      ∃ c ≠ (0 : Fin l → k), (fun i => ∑ j, u j i * C (c j)) ∈ T := by
    intro l y hy hl
    have hex : ∀ j, ∃ f, (fun i => map φ (y j i)) = P *ᵥ f := hy
    choose f hf using hex
    choose c hc using fun j => hct _ _ (hf j)
    have hli : ¬ LinearIndependent k c := by
      intro hi
      have := hi.fintype_card_le_finrank
      rw [Module.finrank_fin_fun, Fintype.card_fin] at this
      exact hl.not_ge this
    rw [Fintype.linearIndependent_iff] at hli
    push Not at hli
    obtain ⟨d, hd, j, hj⟩ := hli
    let V : Mat (Series K X) r l := Matrix.of fun i t => f t i
    let Y : Mat (Series k X) a l := Matrix.of fun i t => y t i
    have he : Y.map (map φ) = P * V := Matrix.ext fun i t => congrFun (hf t) i
    refine ⟨d, fun h => hj (congrFun h j), V *ᵥ fun j => C (φ (d j)), ?_, ?_⟩
    · rw [coeffVec_mulVec_C]
      funext i
      have h := congrArg φ (congrFun hd i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hc,
        Pi.zero_apply, map_zero] at h
      simpa only [Matrix.mulVec, dotProduct, coeffMatrix, Matrix.of_apply, V, Pi.zero_apply,
        mul_comm] using h
    · change (fun i => map φ ((Y *ᵥ fun j => C (d j)) i)) = _
      rw [map_mulVec, he, Matrix.mulVec_mulVec]
      simp only [map_C]
  obtain ⟨l, U, hl, hgen⟩ := exists_generators_of_relations (M := M) (T := T)
    hmul htail hrel
  have hh : ∀ t, (fun i => A i t) ∈ M :=
    fun t => ⟨fun j => Q j t, funext fun i => congrFun (congrFun hPQ i) t⟩
  choose f hf using fun t => hgen _ (hh t)
  exact (innerRank_le_of_eq_mul U (Matrix.of fun j t => f t j)
    (Matrix.ext fun i t => congrFun (hf t) i)).trans hl

theorem exists_field_for_constants [Algebra k K] [Algebra.IsAlgebraic k K]
    (P : Mat (Series K X) a r) (hP : ∀ u, P *ᵥ u = 0 → u = 0) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ (y : Fin a → Series E X) (f : Fin r → Series K X),
      (fun i => map (algebraMap E K) (y i)) = P *ᵥ f →
        ∀ j, (f j).coeff [] ∈ Set.range (algebraMap E K) := by
  classical
  obtain ⟨F, g, hg⟩ := exists_constant_formula P hP
  let e : F × Fin a → F × Fin a → K := fun p q => if p = q then 1 else 0
  let v : (F × Fin a) × Fin r → K := fun p => g (e p.1) p.2
  let E := IntermediateField.adjoin k (Set.range v)
  have he : ∀ p, v p ∈ E := fun p => IntermediateField.subset_adjoin k _ ⟨p, rfl⟩
  refine ⟨E, inferInstance, fun y f hy j => ?_⟩
  have h : (f j).coeff [] = g (fun p => coeffVec (P *ᵥ f) p.1.1 p.2) j := congrFun (hg f) j
  rw [h, ← hy, LinearMap.pi_apply_eq_sum_univ g, Finset.sum_apply]
  refine ⟨∑ p : F × Fin a, (y p.2).coeff p.1.1 * (⟨v (p, j), he _⟩ : E), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, Pi.smul_apply, smul_eq_mul]
  rfl

end B0176.Series
