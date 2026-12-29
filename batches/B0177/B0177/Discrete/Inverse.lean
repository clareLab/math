module

public import B0177.Discrete.Amalgam

@[expose] public noncomputable section

namespace B0177

open Matrix UpperTriangular

universe u

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A]

theorem exists_extension_preserving_denominators (r : SylvesterRank A) (x : A) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B) (s : SylvesterRank B) (φ : A →ₐ[K] B),
      r.InducedBy φ.toRingHom s ∧ (∀ d, r.HasDenominator d → s.HasDenominator d) ∧
        ∃ b, φ x * b * φ x = φ x := by
  have hcompat : ∀ (m n : ℕ) (M : RM (UpperTriangular K) m n),
      (r.matrixRing (Fin 2)).rank (M.map (toMatrixRing x)) =
        (pairRank K (r.rankOf x) (r.rankOf_nonneg x) (r.rankOf_le_one x)).rank (M.map toPair) :=
    fun m n M => toMatrixRing_compatible r x M
  obtain ⟨W, _, _, w, j₁, j₂, hj, -, hw₁, _, hw⟩ := exists_amalgam_algebra_discrete
    (A₁ := Matrix (Fin 2) (Fin 2) A) (A₂ := Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K)
    (S := UpperTriangular K) (toMatrixRing x) toPair (r.matrixRing (Fin 2))
    (pairRank K (r.rankOf x) (r.rankOf_nonneg x) (r.rankOf_le_one x)) K
    (toMatrixRing_algebraMap x) toPair_algebraMap hcompat
  set e : W := j₁ (single 0 0 1)
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem, ← map_mul, single_mul_single_same, mul_one]
  let _inst : Algebra K he.Corner := cornerAlgebra he K
  have hmem : ∀ a : A, j₁ (single 0 0 a) ∈ Subsemigroup.corner e := fun a =>
    mem_corner he (by rw [← map_mul, single_mul_single_same, one_mul])
      (by rw [← map_mul, single_mul_single_same, mul_one])
  let φ : A →+* he.Corner :=
    { toFun := fun a => ⟨j₁ (single 0 0 a), hmem a⟩
      map_one' := rfl
      map_mul' := fun a b => Subtype.ext (by
        show j₁ (single 0 0 (a * b)) = j₁ (single 0 0 a) * j₁ (single 0 0 b)
        rw [← map_mul, single_mul_single_same])
      map_zero' := Subtype.ext (by
        show j₁ (single 0 0 0) = 0
        rw [single_zero, map_zero])
      map_add' := fun a b => Subtype.ext (by
        show j₁ (single 0 0 (a + b)) = j₁ (single 0 0 a) + j₁ (single 0 0 b)
        rw [single_add, map_add]) }
  have hcomm : ∀ c : K, φ (algebraMap K A c) = algebraMap K he.Corner c := by
    intro c
    apply Subtype.ext
    show j₁ (single 0 0 (algebraMap K A c)) = algebraMap K W c * e
    rw [show single (0 : Fin 2) (0 : Fin 2) (algebraMap K A c) =
        algebraMap K (Matrix (Fin 2) (Fin 2) A) c * single 0 0 1 by
      rw [← Algebra.smul_def, Matrix.smul_single, Algebra.algebraMap_eq_smul_one], map_mul,
      AlgHom.commutes]
  have hE : w.rankOf e = 1 / 2 := by
    have h : w.rank (((Matrix.of fun _ _ => (1 : A) : RM A 1 1).map singleZeroZero).map j₁) =
        (r.matrixRing (Fin 2)).rank
          ((Matrix.of fun _ _ => (1 : A) : RM A 1 1).map singleZeroZero) := hw₁ _
    rw [matrixRing_rank_singleZeroZero, ← SylvesterRank.rankOf, r.rankOf_one] at h
    exact h
  have hpos : 0 < w.rankOf (cornerVal he 1) := by
    rw [cornerVal_one, hE]
    norm_num
  refine ⟨he.Corner, inferInstance, _inst, w.comapScaled (cornerVal he) hpos,
    { φ with commutes' := hcomm }, ?_, ?_, ?_⟩
  · intro m n X
    rw [SylvesterRank.comapScaled_rank, cornerVal_one, hE]
    have h : (X.map φ).map (cornerVal he) = (X.map singleZeroZero).map j₁ := by
      ext i j
      rfl
    show w.rank ((X.map φ).map (cornerVal he)) / (1 / 2) = r.rank X
    have h3 : w.rank ((X.map singleZeroZero).map j₁) =
        (r.matrixRing (Fin 2)).rank (X.map singleZeroZero) := hw₁ _
    rw [h, h3, matrixRing_rank_singleZeroZero]
    ring
  · intro d hd m n X
    rw [SylvesterRank.comapScaled_rank, cornerVal_one, hE, IntegralMultiple,
      show ∀ y : ℝ, d * (y / (1 / 2)) = 2 * d * y from fun y => by ring]
    exact hw _ hd.matrixRing (hd.pair K x) (X.map (cornerVal he))
  · set e₀ : UpperTriangular K := ⟨0, 0, 1⟩
    have h₁ : toMatrixRing x e₀ = single 0 1 x := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrixRing, e₀, single]
    have h₂ : j₁ (single 0 1 x) = j₂ (toPair e₀) := by
      rw [← h₁]
      exact congrArg (fun f : UpperTriangular K →+* W => f e₀) hj
    set y₂ : Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K := (!![0, 0; 1, 0], 0)
    have hn : toPair e₀ * y₂ * toPair e₀ = toPair e₀ := by
      refine Prod.ext ?_ ?_
      · show !![(0 : K), 1; 0, 0] * !![0, 0; 1, 0] * !![(0 : K), 1; 0, 0] = !![0, 1; 0, 0]
        rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
        simp
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [toPair, e₀, y₂]
    have hb : j₁ (single 0 1 1) * j₂ y₂ * e ∈ Subsemigroup.corner e :=
      mem_corner he (by rw [← mul_assoc, ← mul_assoc, ← map_mul, single_mul_single_same, one_mul])
        (by rw [mul_assoc, he.eq])
    refine ⟨⟨j₁ (single 0 1 1) * j₂ y₂ * e, hb⟩, Subtype.ext ?_⟩
    show j₁ (single 0 0 x) * (j₁ (single 0 1 1) * j₂ y₂ * e) * j₁ (single 0 0 x) =
      j₁ (single 0 0 x)
    refine mul_inner_mul_eq (v := j₁ (single 1 0 1)) (z := j₁ (single 0 1 x)) ?_ ?_ ?_ ?_ ?_
    · rw [← map_mul, single_mul_single_same, mul_one]
    · rw [← map_mul, single_mul_single_same, mul_one]
    · rw [← map_mul, single_mul_single_same, mul_one]
    · rw [← map_mul, single_mul_single_same, one_mul]
    · rw [h₂, ← map_mul, ← map_mul, hn]

end B0177
