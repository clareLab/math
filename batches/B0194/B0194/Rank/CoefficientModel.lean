module

public import B0194.Rank.FieldModel
public import B0194.Rank.ModelLimit

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

variable {G k K D I : Type*} [Group G] [Field k] [Field K] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {N : ℕ} (σ : K →+ Mat k N N)

def coefficientBlock : MonoidAlgebra K G →+ Mat (MonoidAlgebra k G) N N where
  toFun x := fun i j => x.coeff.sum fun g c => single g (σ c i j)
  map_zero' := by ext i j; simp
  map_add' x y := by
    refine Matrix.ext fun i j => ?_
    simp only [coeff_add]
    exact Finsupp.sum_add_index' (fun g => by simp)
      (fun g a b => by rw [map_add, Matrix.add_apply, single_add])

omit [Group G] in
theorem coefficientBlock_single (g : G) (a : K) :
    coefficientBlock σ (single g a) = (σ a).map (single g) := by
  refine Matrix.ext fun i j => ?_
  change ((single g a).coeff.sum fun h c => single h (σ c i j)) = single g (σ a i j)
  simp [Finsupp.sum_single_index]

theorem coefficientBlock_one (h : σ 1 = 1) : coefficientBlock (G := G) σ 1 = 1 := by
  rw [MonoidAlgebra.one_def, coefficientBlock_single, h]
  exact Matrix.map_one _ (by simp) (by simp [MonoidAlgebra.one_def])

theorem coefficientBlock_mul_single (g h : G) (a b : K) :
    coefficientBlock σ (single g a) * coefficientBlock σ (single h b) =
      (σ a * σ b).map (single (g * h)) := by
  rw [coefficientBlock_single, coefficientBlock_single]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, single_mul_single]
  let f : k →+ MonoidAlgebra k G :=
    { toFun := single (g * h)
      map_zero' := by simp
      map_add' := fun _ _ => single_add _ _ _ }
  exact (map_sum f (fun l => σ a i l * σ b l j) Finset.univ).symm

def coefficientExpansion {m n : ℕ} (A : Mat (MonoidAlgebra K G) m n) :
    Matrix (Fin m × Fin N) (Fin n × Fin N) (MonoidAlgebra k G) :=
  fun i j => coefficientBlock σ (A i.1 j.1) i.2 j.2

variable {d : I → ℕ} {ω : Ultrafilter I} [∀ i, Nonempty (Fin (d i))]
  {s : ∀ i, K →+ Mat k (d i) (d i)}

def coefficientValue (ω : Ultrafilter I) (s : ∀ i, K →+ Mat k (d i) (d i)) :
    MonoidAlgebra K G →+ MatrixLimit ω D d where
  toFun x := RankUltraproduct.mk ω D _ fun i => (coefficientBlock (s i) x).map φ
  map_zero' := by
    rw [← map_zero (RankUltraproduct.mk ω D (fun i => Fin (d i)))]
    exact congrArg _ (funext fun i => by rw [map_zero, Matrix.map_zero _ (map_zero φ)]; rfl)
  map_add' x y := by
    rw [← map_add]
    exact congrArg _ (funext fun i => by
      rw [map_add, Pi.add_apply]
      exact Matrix.ext fun _ _ => map_add φ _ _)

theorem coefficientValue_mul (hs : IsFieldModel ω d s) (g h : G) (a b : K) :
    coefficientValue φ ω s (single g a * single h b) =
      coefficientValue φ ω s (single g a) * coefficientValue φ ω s (single h b) := by
  simp only [coefficientValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [single_mul_single, ← map_mul, RankUltraproduct.mk_eq_iff]
  refine squeeze_zero (fun i => by positivity) (fun i => ?_) (hs.2.2 a b)
  rw [Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Pi.mul_apply, ← Matrix.map_mul, coefficientBlock_mul_single, coefficientBlock_single]
  let B := s i (a * b) - s i a * s i b
  have he : ((s i (a * b)).map (single (g * h))).map φ -
      ((s i a * s i b).map (single (g * h))).map φ =
      (B.map fun c => single (g * h) (1 * c)).map φ := by
    ext
    simp only [B, Matrix.sub_apply, Matrix.map_apply, one_mul, single_sub, map_sub]
  rw [he]
  exact_mod_cast rowRank_single_map φ (g * h) 1 B

def coefficientHom (hs : IsFieldModel ω d s) : MonoidAlgebra K G →+* MatrixLimit ω D d where
  __ := coefficientValue φ ω s
  map_one' := by
    simp only [coefficientValue]
    rw [← map_one (RankUltraproduct.mk ω D (fun i => Fin (d i)))]
    exact congrArg _ (funext fun i => by
      rw [coefficientBlock_one _ (hs.2.1 i), Matrix.map_one _ (map_zero φ) (map_one φ)]
      rfl)
  map_mul' x y := by
    change coefficientValue φ ω s (x * y) = coefficientValue φ ω s x * coefficientValue φ ω s y
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add x z hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
    | single g a =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add y z hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
      | single h b => exact coefficientValue_mul φ hs g h a b

def coefficientRank (hs : IsFieldModel ω d s) : SylvesterRank (MonoidAlgebra K G) :=
  (RankUltraproduct.rank ω D (fun i => Fin (d i))).comap (coefficientHom φ hs)

theorem tendsto_coefficientRank (hs : IsFieldModel ω d s) {m n : ℕ}
    (A : Mat (MonoidAlgebra K G) m n) :
    Tendsto (fun i => (rowRank ((coefficientExpansion (s i) A).map φ) : ℝ) / d i) ω
      (𝓝 ((coefficientRank φ hs).rank A)) := by
  let B : Mat (∀ i, Mat D (d i) (d i)) m n :=
    fun a b i => (coefficientBlock (s i) (A a b)).map φ
  refine (RankUltraproduct.tendsto_rank ω D (fun i => Fin (d i)) B).congr'
    (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [Fintype.card_fin]
  rfl

end B0194
