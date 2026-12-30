module

public import B0194.Rank.Linearization
public import B0194.Rank.FiniteCenter
public import B0194.Rank.SchurComplement

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped Classical

universe u

variable {G : Type u} [Group G] {k : Subfield ℂ}

theorem toComplexHom_injective (k : Subfield ℂ) (G : Type*) [Group G] :
    Function.Injective (toComplexHom k G) := by
  intro x y he
  ext g
  change (x.coeff g : ℂ) = (y.coeff g : ℂ)
  rw [← coeff_toComplex, ← coeff_toComplex]
  exact congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g) he

theorem map_toComplexHom_injective {ι κ : Type*} (k : Subfield ℂ) (G : Type*) [Group G] :
    Function.Injective (fun A : Matrix ι κ (MonoidAlgebra k G) =>
      A.map (toComplexHom k G)) := by
  intro A B he
  exact Matrix.ext fun i j => toComplexHom_injective k G
    (congrArg (fun X : Matrix ι κ (MonoidAlgebra ℂ G) => X i j) he)

theorem lift_toComplexHom {ι κ : Type*} (M : Matrix ι κ (MonoidAlgebra ℂ G))
    (h : ∀ i j, M i j ∈ (toComplexHom k G).range) :
    ∃ B : Matrix ι κ (MonoidAlgebra k G), B.map (toComplexHom k G) = M := by
  choose B hb using fun i j => show ∃ b, toComplexHom k G b = M i j from h i j
  exact ⟨Matrix.of B, Matrix.ext hb⟩

theorem linearMatrix_over (T : TreeAction G) (o : T.V) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) :
    let M := A.map (toComplexHom k G)
    let ν := LinearAux T o M
    ∃ L : Matrix (Fin m ⊕ ν) (Fin n ⊕ ν) (MonoidAlgebra k G),
      L.map (toComplexHom k G) = linearMatrix T o M ∧
        ∀ p : SylvesterRank (MonoidAlgebra k G),
          p.rankOf L = p.rank A + Fintype.card ν := by
  intro M ν
  let f := toComplexHom k G
  have hb (i : Fin m) (a : ν) : linearOut T o M i a ∈ f.range := by
    unfold linearOut
    split
    · refine ⟨MonoidAlgebra.single (a.1.2 : G) ((A a.1.1.1 a.1.1.2).coeff a.1.2), ?_⟩
      change toComplex k _ = MonoidAlgebra.single (a.1.2 : G)
        ((toComplex k (A a.1.1.1 a.1.1.2)).coeff a.1.2)
      rw [coeff_toComplex, toComplex, MonoidAlgebra.map_single]
      rfl
    exact f.range.zero_mem
  have hc (a : ν) (j : Fin n) : linearIn T o M a j ∈ f.range := by
    unfold linearIn
    split
    · exact f.range.neg_mem f.range.one_mem
    exact f.range.zero_mem
  have hu (a b : ν) : linearChain T o M a b ∈ f.range := by
    obtain ⟨x, i⟩ := a
    obtain ⟨y, j⟩ := b
    unfold linearChain
    by_cases h : x = y
    · subst y
      rw [blockDiagonal'_apply_eq, pathMatrix]
      split
      · exact f.range.one_mem
      split
      · exact f.range.neg_mem f.range.one_mem
      exact f.range.zero_mem
    rw [blockDiagonal'_apply_ne _ _ _ h]
    exact f.range.zero_mem
  have hv (a b : ν) : linearChainInverse T o M a b ∈ f.range := by
    obtain ⟨x, i⟩ := a
    obtain ⟨y, j⟩ := b
    unfold linearChainInverse
    by_cases h : x = y
    · subst y
      rw [blockDiagonal'_apply_eq, pathInverse]
      split
      · exact f.range.one_mem
      exact f.range.zero_mem
    rw [blockDiagonal'_apply_ne _ _ _ h]
    exact f.range.zero_mem
  obtain ⟨B, hB⟩ := lift_toComplexHom _ hb
  obtain ⟨C, hC⟩ := lift_toComplexHom _ hc
  obtain ⟨U, hU⟩ := lift_toComplexHom _ hu
  obtain ⟨V, hV⟩ := lift_toComplexHom _ hv
  have hUV : U * V = 1 := by
    apply map_toComplexHom_injective k G
    dsimp only
    rw [Matrix.map_mul, hU, hV, linearChain_mul_inverse,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hVU : V * U = 1 := by
    apply map_toComplexHom_injective k G
    dsimp only
    rw [Matrix.map_mul, hV, hU, linearChainInverse_mul,
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fromBlocks (A + B * V * C) B C U, ?_, fun p => ?_⟩
  · have he : (A + B * V * C).map f = A.map f + (B * V * C).map f :=
      Matrix.ext fun i j => map_add f _ _
    change (fromBlocks _ _ _ _).map f = _
    rw [fromBlocks_map, he, Matrix.map_mul, Matrix.map_mul]
    unfold f
    rw [hB, hV, hC, hU]
    exact congrArg (fun X => fromBlocks X (linearOut T o M) (linearIn T o M)
      (linearChain T o M)) (sub_eq_iff_eq_add.mp (linear_schur T o M)).symm
  rw [p.rankOf_schur _ _ _ _ _ hUV hVU, add_sub_cancel_right, p.rankOf_fin]

theorem rank_le_of_incidence_over (T : TreeAction G) (p : SylvesterRank (MonoidAlgebra k G))
    (h : ∀ (ρ ε : Type u) (κ : Type) [Fintype ρ] [Fintype ε] [Fintype κ]
      (row : ρ → T.V) (loc : κ → T.V) (edge : ε → T.V × T.V)
      (L : Matrix ρ (κ ⊕ ε) (MonoidAlgebra k G)),
      IsIncidence T row loc edge (L.map (toComplexHom k G)) →
        p.rankOf L ≤ vnRank (L.map (toComplexHom k G))) {m n : ℕ}
    (A : Mat (MonoidAlgebra k G) m n) : p.rank A ≤ tau k A := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  obtain ⟨L, he, hr⟩ := linearMatrix_over T o A
  let M := A.map (toComplexHom k G)
  have ht := h _ _ _ (linearRow T o M) (fun _ => o) (linearEdge T o M) L
    (by rw [he]; exact isIncidence_linearMatrix T o M)
  rw [hr, he, vnRank_linearMatrix] at ht
  exact le_of_add_le_add_right ht

end B0194
