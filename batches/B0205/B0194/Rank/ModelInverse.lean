module

public import B0194.Rank.ModelLimit
public import B0194.Rank.RegularEmbedding
public import B0194.Rank.ModelKernel

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Matrix

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {n : I → ℕ} (ω : Ultrafilter I)
  [∀ i, Nonempty (Fin (n i))] (σ : ∀ i, G → Mat k (n i) (n i))

theorem modelValue_defect (hs : IsMatrixModel ω n σ) (x : MonoidAlgebra k G) :
    modelValue φ ω (fun i => modelDefect (σ i)) x = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact modelValue_zero _ _ _
  | add x y hx hy => rw [modelValue_add, hx, hy, zero_add]
  | single g a =>
    rw [modelValue, RankUltraproduct.mk_eq_zero_iff]
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) (hs.2.2 g g⁻¹)
    rw [Fintype.card_fin, mul_inv_cancel, hs.2.1, modelBlock_single]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast rowRank_single_map φ g a (modelDefect (σ i) g)

theorem exists_mul_add_mul_eq_one {N : ℕ} (A B : Mat D N N)
    (h : ∀ c : Fin N → D, c ᵥ* A = 0 → c ᵥ* B = 0 → c = 0) :
    ∃ C F : Mat D N N, A * C + B * F = 1 := by
  let M := Matrix.fromCols A B
  have hk : LinearMap.ker M.toLinearMapRight' = ⊥ := by
    refine eq_bot_iff.mpr fun c hc => ?_
    have he : c ᵥ* Matrix.fromCols A B = 0 := hc
    rw [Matrix.vecMul_fromCols] at he
    exact h c (funext fun j => congrFun he (.inl j)) (funext fun j => congrFun he (.inr j))
  obtain ⟨f, hf⟩ := M.toLinearMapRight'.exists_leftInverse_of_injective hk
  let C := f.toMatrixRight'
  have he : M * C = 1 := by
    apply Matrix.toLinearMapRight'.injective
    rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one]
    have hc : C.toLinearMapRight' = f := LinearMap.toMatrixRight'.symm_apply_apply _
    rw [hc, hf]
  refine ⟨C.toRows₁, C.toRows₂, ?_⟩
  rw [← Matrix.fromCols_mul_fromRows, Matrix.fromRows_toRows]
  exact he

theorem modelHom_isUnit [UniqueProds G] (ho : LeftOre (MonoidAlgebra k G))
    (hi : Function.Injective φ) (hg : Subfield.closure (Set.range φ) = ⊤)
    (hs : IsMatrixModel ω n σ) (x : MonoidAlgebra k G) (hx : x ≠ 0) :
    IsUnit (modelHom φ ω σ hs x) := by
  choose C F he using fun i => exists_mul_add_mul_eq_one _ _
    (vecMul_modelBlock_map_eq_zero (σ i) x φ hx ho hi hg)
  let q := RankUltraproduct.mk ω D (fun i => Fin (n i))
  have hh : modelHom φ ω σ hs x * q C +
      modelValue φ ω (fun i => modelDefect (σ i)) x * q F = 1 := by
    change q (fun i => (modelBlock (σ i) x).map φ) * q C +
      q (fun i => (modelBlock (modelDefect (σ i)) x).map φ) * q F = 1
    rw [← map_mul, ← map_mul, ← map_add, ← map_one q]
    exact congrArg q (funext he)
  rw [modelValue_defect φ ω σ hs x, zero_mul, add_zero] at hh
  let A := Matrix.of fun (_ _ : Fin 1) => modelHom φ ω σ hs x
  let B := Matrix.of fun (_ _ : Fin 1) => q C
  have hab : A * B = 1 := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, hh]
  let r := RankUltraproduct.rank ω D (fun i => Fin (n i))
  have hl := r.rank_mul_le_left A B
  rw [hab, r.rank_one_eq] at hl
  apply isUnit_of_scalar_matrix
  exact (RankUltraproduct.isUnit_iff _ _ _ A).mpr (le_antisymm (r.rank_le_width A) hl)

end B0194
