module

public import B0194.Rank.ModelRepresentation

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {n : I → ℕ} (ω : Ultrafilter I)
  [∀ i, Nonempty (Fin (n i))] (σ : ∀ i, G → Mat k (n i) (n i))

abbrev MatrixLimit (ω : Ultrafilter I) (D : Type*) [DivisionRing D] (n : I → ℕ)
    [∀ i, Nonempty (Fin (n i))] := RankUltraproduct ω D (fun i => Fin (n i))

def modelValue (x : MonoidAlgebra k G) : MatrixLimit ω D n :=
  RankUltraproduct.mk ω D _ fun i => (modelBlock (σ i) x).map φ

theorem modelValue_zero : modelValue φ ω σ 0 = 0 := by
  simp [modelValue, modelBlock_zero, Matrix.map_zero _ (map_zero φ),
    show (fun i => (0 : Mat D (n i) (n i))) = 0 from rfl]

theorem modelValue_add (x y : MonoidAlgebra k G) :
    modelValue φ ω σ (x + y) = modelValue φ ω σ x + modelValue φ ω σ y := by
  unfold modelValue
  rw [← map_add]
  exact congrArg _ (funext fun i => by
    rw [modelBlock_add, Pi.add_apply]
    exact Matrix.ext fun _ _ => map_add φ _ _)

theorem rowRank_single_map {N : ℕ} (g : G) (a : k) (B : Mat k N N) :
    rowRank ((B.map fun c => single g (a * c)).map φ) ≤ B.rank := by
  let ψ := φ.comp (singleOneRingHom : k →+* MonoidAlgebra k G)
  have he : (B.map fun c => single g (a * c)).map φ =
      Matrix.diagonal (fun _ => φ (single g a)) * B.map ψ := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.map_apply, Matrix.map_apply]
    change _ = _ * φ (single 1 _)
    rw [← map_mul, single_mul_single, mul_one]
  rw [he, ← rowRank_map_field ψ B]
  exact (rowRank_mul_le _ _).2

theorem modelValue_mul_single (hs : IsMatrixModel ω n σ) (g h : G) (a b : k) :
    modelValue φ ω σ (single g a * single h b) =
      modelValue φ ω σ (single g a) * modelValue φ ω σ (single h b) := by
  unfold modelValue
  rw [single_mul_single, ← map_mul, RankUltraproduct.mk_eq_iff]
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) (hs.2.2 g h)
  rw [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Pi.mul_apply, ← Matrix.map_mul, modelBlock_mul_single, modelBlock_single]
  let B := σ i (g * h) - σ i g * σ i h
  have he : ((σ i (g * h)).map fun c => single (g * h) (a * b * c)).map φ -
      ((σ i g * σ i h).map fun c => single (g * h) (a * b * c)).map φ =
      (B.map fun c => single (g * h) (a * b * c)).map φ := by
    ext
    simp only [B, Matrix.sub_apply, Matrix.map_apply, mul_sub, single_sub, map_sub]
  rw [he]
  exact_mod_cast rowRank_single_map φ (g * h) (a * b) B

def modelHom (hs : IsMatrixModel ω n σ) : MonoidAlgebra k G →+* MatrixLimit ω D n where
  toFun := modelValue φ ω σ
  map_zero' := modelValue_zero φ ω σ
  map_add' := modelValue_add φ ω σ
  map_one' := by
    unfold modelValue
    rw [← map_one (RankUltraproduct.mk ω D (fun i => Fin (n i)))]
    exact congrArg _ (funext fun i => by
      rw [modelBlock_one _ (hs.2.1 i), Matrix.map_one _ (map_zero φ) (map_one φ)]
      rfl)
  map_mul' x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, modelValue_zero, zero_mul]
    | add x z hx hz => rw [add_mul, modelValue_add, modelValue_add, add_mul, hx, hz]
    | single g a =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, modelValue_zero, mul_zero]
      | add y z hy hz => rw [mul_add, modelValue_add, modelValue_add, mul_add, hy, hz]
      | single h b => exact modelValue_mul_single φ ω σ hs g h a b

theorem tendsto_modelHom (hs : IsMatrixModel ω n σ) {l m : ℕ} (A : Mat (MonoidAlgebra k G) l m) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i) A) : ℝ) / n i) ω
      (𝓝 ((RankUltraproduct.rank ω D (fun i => Fin (n i))).rank (A.map (modelHom φ ω σ hs)))) := by
  let B : Mat (∀ i, Mat D (n i) (n i)) l m :=
    fun a b i => (modelBlock (σ i) (A a b)).map φ
  refine (RankUltraproduct.tendsto_rank ω D (fun i => Fin (n i)) B).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Fintype.card_fin, ← modelExpansion_map]
  rfl

end B0194
