module

public import B0177.Realization.TriangularBlock
public import B0177.Realization.MatrixRing
public import B0177.Realization.UpperTriangular
public import B0177.Amalgamation.Amalgam
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u

variable {K : Type u} [Field K] {A : Type u} [Ring A] [Algebra K A]

namespace UpperTriangular

def toMatrixRing (x : A) : UpperTriangular K →+* Matrix (Fin 2) (Fin 2) A where
  toFun s := !![algebraMap K A s.d₁, algebraMap K A s.e * x; 0, algebraMap K A s.d₂]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    have hx : ∀ c : K, x * algebraMap K A c = algebraMap K A c * x :=
      fun c => (Algebra.commutes c x).symm
    show !![algebraMap K A (s * t).d₁, algebraMap K A (s * t).e * x; 0, algebraMap K A (s * t).d₂] =
      !![algebraMap K A s.d₁, algebraMap K A s.e * x; 0, algebraMap K A s.d₂] *
        !![algebraMap K A t.d₁, algebraMap K A t.e * x; 0, algebraMap K A t.d₂]
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_mul, mul_assoc, hx]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' s t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_mul]

def toPair : UpperTriangular K →+* Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K where
  toFun s := (!![s.d₁, s.e; 0, s.d₂], !![s.d₁, 0; 0, s.d₂])
  map_one' := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp
  map_zero' := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  map_add' s t := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem toMatrixRing_algebraMap (x : A) (c : K) :
    toMatrixRing x (algebraMap K (UpperTriangular K) c) =
      algebraMap K (Matrix (Fin 2) (Fin 2) A) c := by
  rw [Matrix.algebraMap_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrixRing, algebraMap_def]

theorem toPair_algebraMap (c : K) :
    toPair (algebraMap K (UpperTriangular K) c) =
      algebraMap K (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) c := by
  rw [Prod.algebraMap_apply, Matrix.algebraMap_eq_diagonal]
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [toPair, algebraMap_def]

end UpperTriangular

def pairEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv := by
    rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp

open UpperTriangular

theorem comp_toMatrixRing {m n : ℕ} (M : RM (UpperTriangular K) m n) (x : A) :
    (Matrix.comp _ _ _ _ A (M.map (toMatrixRing x))).submatrix (pairEquiv m) (pairEquiv n) =
      fromBlocks ((M.map d₁).map (algebraMap K A))
        ((M.map e).map (algebraMap K A) * Matrix.diagonal (fun _ => x)) 0
        ((M.map d₂).map (algebraMap K A)) := by
  ext (i | i) (j | j) <;> simp [pairEquiv, Matrix.comp_apply, toMatrixRing, Matrix.mul_diagonal]

theorem comp_toPair_fst {m n : ℕ} (M : RM (UpperTriangular K) m n) :
    (Matrix.comp _ _ _ _ K (M.map
      (⇑(RingHom.fst (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K)) ∘ ⇑toPair))).submatrix
      (pairEquiv m) (pairEquiv n) =
      fromBlocks ((M.map d₁).map (algebraMap K K))
        ((M.map e).map (algebraMap K K) * Matrix.diagonal (fun _ => (1 : K))) 0
        ((M.map d₂).map (algebraMap K K)) := by
  ext (i | i) (j | j) <;> simp [pairEquiv, Matrix.comp_apply, toPair]

theorem comp_toPair_snd {m n : ℕ} (M : RM (UpperTriangular K) m n) :
    (Matrix.comp _ _ _ _ K (M.map
      (⇑(RingHom.snd (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K)) ∘ ⇑toPair))).submatrix
      (pairEquiv m) (pairEquiv n) =
      fromBlocks ((M.map d₁).map (algebraMap K K)) 0 0 ((M.map d₂).map (algebraMap K K)) := by
  ext (i | i) (j | j) <;> simp [pairEquiv, Matrix.comp_apply, toPair]

variable (K) in
def pairRank (c : ℝ) (h₀ : 0 ≤ c) (h₁ : c ≤ 1) :
    SylvesterRank (Matrix (Fin 2) (Fin 2) K × Matrix (Fin 2) (Fin 2) K) :=
  SylvesterRank.convexComb
    (((fieldRank K).matrixRing (Fin 2)).comap (RingHom.fst _ _))
    (((fieldRank K).matrixRing (Fin 2)).comap (RingHom.snd _ _)) c h₀ h₁

theorem toMatrixRing_compatible (r : SylvesterRank A) (x : A) {m n : ℕ}
    (M : RM (UpperTriangular K) m n) :
    (r.matrixRing (Fin 2)).rank (M.map (toMatrixRing x)) =
      (pairRank K (r.rankOf x) (r.rankOf_nonneg x) (r.rankOf_le_one x)).rank (M.map toPair) := by
  obtain ⟨g, hg⟩ := exists_rank_upperTriangular_formula (M.map d₁) (M.map e) (M.map d₂)
  have hA := hg A r x
  have hK := hg K (fieldRank K) 1
  rw [(fieldRank K).rankOf_one, mul_one] at hK
  have hKs : (fieldRank K).rankOn (fromBlocks ((M.map d₁).map (algebraMap K K)) 0 0
      ((M.map d₂).map (algebraMap K K))) = (M.map d₁).rank + (M.map d₂).rank := by
    rw [(fieldRank K).rankOn_fromBlocks_zero, (fieldRank K).rankOn_map_algebraMap,
      (fieldRank K).rankOn_map_algebraMap]
  rw [pairRank, SylvesterRank.convexComb_rank, SylvesterRank.matrixRing_rank]
  simp only [SylvesterRank.comap, SylvesterRank.matrixRing_rank, Matrix.map_map]
  rw [← r.rankOn_submatrix_equiv _ (pairEquiv m) (pairEquiv n), comp_toMatrixRing, hA,
    ← (fieldRank K).rankOn_submatrix_equiv (Matrix.comp _ _ _ _ K (M.map
      (⇑(RingHom.fst (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K)) ∘ ⇑toPair)))
      (pairEquiv m) (pairEquiv n),
    ← (fieldRank K).rankOn_submatrix_equiv (Matrix.comp _ _ _ _ K (M.map
      (⇑(RingHom.snd (Matrix (Fin 2) (Fin 2) K) (Matrix (Fin 2) (Fin 2) K)) ∘ ⇑toPair)))
      (pairEquiv m) (pairEquiv n), comp_toPair_fst, comp_toPair_snd, hK, hKs]
  simp only [Fintype.card_fin]
  ring
theorem mul_inner_mul_eq {W : Type*} [Ring W] {X₁ u v Y e z : W} (hz : z = X₁ * u)
    (huv : u * v = e) (hXe : X₁ * e = X₁) (heX : e * X₁ = X₁) (hzYz : z * Y * z = z) :
    X₁ * (u * Y * e) * X₁ = X₁ := by
  calc X₁ * (u * Y * e) * X₁ = X₁ * u * Y * (e * X₁) := by noncomm_ring
    _ = z * Y * (X₁ * (u * v)) := by rw [← hz, heX, huv, hXe]
    _ = z * Y * z * v := by rw [hz]; noncomm_ring
    _ = X₁ := by rw [hzYz, hz, mul_assoc, huv, hXe]

def singleZeroZero : A →ₙ+* Matrix (Fin 2) (Fin 2) A where
  toFun a := single 0 0 a
  map_mul' a b := by rw [single_mul_single_same]
  map_zero' := by
    ext i j
    simp [single]
  map_add' a b := by
    ext i j
    simp only [single, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp

theorem singleZeroZero_apply (a : A) : singleZeroZero a = single 0 0 a := rfl

theorem matrixRing_rank_singleZeroZero (r : SylvesterRank A) {m n : ℕ} (X : RM A m n) :
    (r.matrixRing (Fin 2)).rank (X.map singleZeroZero) = r.rank X / 2 := by
  have h : (Matrix.comp _ _ _ _ A (X.map singleZeroZero)).submatrix (pairEquiv m)
      (pairEquiv n) = fromBlocks X 0 0 0 := by
    ext (i | i) (j | j) <;> simp [pairEquiv, Matrix.comp_apply, singleZeroZero_apply, single]
  rw [SylvesterRank.matrixRing_rank, ← r.rankOn_submatrix_equiv _ (pairEquiv m) (pairEquiv n), h,
    r.rankOn_fromBlocks_zero, r.rankOn_zero, add_zero, r.rankOn_fin, Fintype.card_fin]
  norm_num

theorem exists_extension_inner_inverse (r : SylvesterRank A) (x : A) :
    ∃ (B : Type u) (_ : Ring B) (_ : Algebra K B) (s : SylvesterRank B) (φ : A →ₐ[K] B),
      r.InducedBy φ.toRingHom s ∧ ∃ b, φ x * b * φ x = φ x := by
  have hcompat : ∀ (m n : ℕ) (M : RM (UpperTriangular K) m n),
      (r.matrixRing (Fin 2)).rank (M.map (toMatrixRing x)) =
        (pairRank K (r.rankOf x) (r.rankOf_nonneg x) (r.rankOf_le_one x)).rank (M.map toPair) :=
    fun m n M => toMatrixRing_compatible r x M
  obtain ⟨W, _, _, w, j₁, j₂, hj, -, hw₁, hw₂⟩ := exists_amalgam_algebra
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
    { φ with commutes' := hcomm }, ?_, ?_⟩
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
