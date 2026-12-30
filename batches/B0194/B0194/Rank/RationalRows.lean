module

public import B0194.Rank.RowElimination

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

variable {R D : Type*} [Ring R] [DivisionRing D]

def HasRowPresentation (φ : R →+* D) (T : Set D) : Prop :=
  ∀ (ι κ : Type u) [Fintype ι] [Fintype κ] (M : Matrix ι κ D),
    (∀ i j, M i j ∈ T) → ∃ (α ν : Type u) (_ : Fintype α) (_ : Fintype ν)
      (A : Matrix α κ R) (B : Matrix α ν R),
      LinearMap.range M.vecMulLinear = rowRelations (A.map φ) (B.map φ)

variable {φ : R →+* D} {T : Set D}

theorem HasRowPresentation.eliminate (h : HasRowPresentation.{u} φ T)
    {ι κ μ : Type u} [Fintype ι] [Fintype κ] [Fintype μ] (A : Matrix ι κ D)
    (B : Matrix ι μ D) (ha : ∀ i j, A i j ∈ T) (hb : ∀ i j, B i j ∈ T) :
    ∃ (α ν : Type u) (_ : Fintype α) (_ : Fintype ν)
      (M : Matrix α κ R) (C : Matrix α ν R),
      rowRelations A B = rowRelations (M.map φ) (C.map φ) := by
  obtain ⟨α, ν, _, _, M, C, he⟩ := h _ _ (fromCols A B) (by
    rintro i (j | j)
    · exact ha i j
    · exact hb i j)
  refine ⟨α, μ ⊕ ν, inferInstance, inferInstance, M.submatrix id Sum.inl,
    fromCols (M.submatrix id Sum.inr) C, ?_⟩
  rw [fromCols_map, ← Matrix.submatrix_map, ← Matrix.submatrix_map]
  exact rowRelations_eliminate A B (M.map φ) (C.map φ) he

theorem HasRowPresentation.insert_schur (h : HasRowPresentation.{u} φ T) (hz : 0 ∈ T)
    {a b c d v : D} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
    (hu : d * v = 1) (hv : v * d = 1) :
    HasRowPresentation.{u} φ (insert (a - b * v * c) T) := by
  classical
  intro ι κ _ _ M hm
  let A : Matrix ι κ D := fun i j => if M i j ∈ T then M i j else a
  let B : Matrix ι κ D := fun i j => if M i j ∈ T then 0 else b
  let P (x : D) := diagonal fun _ : κ => x
  have hp (x : D) (hx : x ∈ T) (i j) : P x i j ∈ T := by
    by_cases hij : i = j <;> simp [P, hij, hx, hz]
  have h1 : P d * P v = 1 := by simp [P, diagonal_mul_diagonal, hu]
  have h2 : P v * P d = 1 := by simp [P, diagonal_mul_diagonal, hv]
  have he : A - B * P v * P c = M := by
    ext i j
    simp only [Matrix.sub_apply, P, Matrix.mul_diagonal]
    by_cases hij : M i j ∈ T
    · simp [A, B, hij]
    · have h' := (Set.mem_insert_iff.mp (hm i j)).resolve_right hij
      simp only [A, B, ite_eq_right hij]
      exact h'.symm
  rw [← he, ← rowRelations_schur A B (P c) _ _ h1 h2]
  apply h.eliminate
  · rintro (i | i) j
    · change A i j ∈ T
      unfold A
      split <;> assumption
    · exact hp c hc i j
  · rintro (i | i) j
    · change B i j ∈ T
      unfold B
      split <;> assumption
    · exact hp d hd i j

theorem hasRowPresentation_closure (φ : R →+* D) :
    HasRowPresentation.{u} φ (Subfield.closure (Set.range φ)) := by
  classical
  let P (x : D) : Prop := ∀ U : Set D, Set.range φ ⊆ U → HasRowPresentation.{u} φ U →
    ∃ V : Set D, U ⊆ V ∧ HasRowPresentation.{u} φ V ∧ x ∈ V
  have hm (r : R) : P (φ r) := fun U ht h => ⟨U, Set.Subset.rfl, h, ht ⟨r, rfl⟩⟩
  have hz : P 0 := by simpa using hm 0
  have hs {x y : D} (hx : P x) (hy : P y) : P (x - y) := by
    intro T ht h
    obtain ⟨U, hu, hU, ha⟩ := hx T ht h
    obtain ⟨V, hv, hV, hb⟩ := hy U (ht.trans hu) hU
    have h1 := hv (hu (ht ⟨1, map_one φ⟩))
    have he := hV.insert_schur (hv (hu (ht ⟨0, map_zero φ⟩))) (hv ha) hb h1 h1
      (one_mul 1) (one_mul 1)
    rw [mul_one, mul_one] at he
    exact ⟨_, (hu.trans hv).trans (Set.subset_insert _ _), he, Set.mem_insert _ _⟩
  have hall (x : D) (hx : x ∈ Subfield.closure (Set.range φ)) : P x := by
    induction hx using Subfield.closure_induction with
    | mem _ h => obtain ⟨r, rfl⟩ := h; exact hm r
    | one => simpa using hm 1
    | add _ _ _ _ ha hb => simpa using hs ha (hs hz hb)
    | neg _ _ ha => simpa using hs hz ha
    | mul x y _ _ hx hy =>
      intro T ht h
      obtain ⟨U, hu, hU, ha⟩ := hx T ht h
      obtain ⟨V, hv, hV, hb⟩ := hy U (ht.trans hu) hU
      have h0 := hv (hu (ht ⟨0, map_zero φ⟩))
      have h1 : (-1 : D) ∈ V := hv (hu (ht ⟨-1, by simp⟩))
      have hh : (-1 : D) * -1 = 1 := by simp
      have he := hV.insert_schur h0 h0 (hv ha) hb h1 hh hh
      simp only [mul_neg_one, neg_mul, zero_sub, neg_neg] at he
      exact ⟨_, (hu.trans hv).trans (Set.subset_insert _ _), he, Set.mem_insert _ _⟩
    | inv x _ hx =>
      by_cases hn : x = 0
      · simpa [hn] using hz
      intro T ht h
      obtain ⟨U, hu, hU, ha⟩ := hx T ht h
      have h0 := hu (ht ⟨0, map_zero φ⟩)
      have h1 : (-1 : D) ∈ U := hu (ht ⟨-1, by simp⟩)
      have he := hU.insert_schur h0 h0 h1 (hu (ht ⟨1, map_one φ⟩)) ha
        (mul_inv_cancel₀ hn) (inv_mul_cancel₀ hn)
      simp only [neg_one_mul, mul_one, zero_sub, neg_neg] at he
      exact ⟨_, hu.trans (Set.subset_insert _ _), he, Set.mem_insert _ _⟩
  intro ι κ _ _ M hM
  have he (s : Finset (ι × κ)) :
      ∃ U : Set D, Set.range φ ⊆ U ∧ HasRowPresentation.{u} φ U ∧ ∀ t ∈ s, M t.1 t.2 ∈ U := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Set.range φ, Set.Subset.rfl, ?_, by simp⟩
      intro α β _ _ A ha
      choose B hb using ha
      refine ⟨α, β, inferInstance, inferInstance, Matrix.of B, 0, ?_⟩
      rw [show (Matrix.of B).map φ = A from Matrix.ext hb, Matrix.map_zero _ (map_zero φ)]
      ext x
      rw [mem_rowRelations]
      exact ⟨fun ⟨v, hv⟩ => ⟨v, Matrix.vecMul_zero _, hv⟩,
        fun ⟨v, _, hv⟩ => ⟨v, hv⟩⟩
    | @insert t s _ ih =>
      obtain ⟨U, hu, hU, hm'⟩ := ih
      obtain ⟨V, hv, hV, ha⟩ := hall _ (hM t.1 t.2) U hu hU
      refine ⟨V, hu.trans hv, hV, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha
      exact hv (hm' x hx)
  obtain ⟨U, _, hU, hm'⟩ := he Finset.univ
  exact hU ι κ M fun i j => hm' (i, j) (Finset.mem_univ _)

end B0194
