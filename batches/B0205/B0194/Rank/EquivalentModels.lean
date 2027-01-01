module

public import B0194.Rank.InvertibleApproximation
public import B0194.Rank.ModelDomination

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  {ω : Ultrafilter I} {d : I → ℕ} {σ ρ : ∀ i, G → Mat k (d i) (d i)}

theorem matrixLimit_eq_iff [∀ i, Nonempty (Fin (d i))]
    (X Y : ∀ i, Mat k (d i) (d i)) :
    RankUltraproduct.mk ω k (fun i => Fin (d i)) X =
      RankUltraproduct.mk ω k (fun i => Fin (d i)) Y ↔
      Tendsto (fun i => ((X i - Y i).rank : ℝ) / d i) ω (𝓝 0) := by
  rw [RankUltraproduct.mk_eq_iff]
  simp only [Fintype.card_fin, Matrix.rank_eq_finrank_span_row, rowRank]
  rfl

theorem IsMatrixModel.of_rank_sub (hs : IsMatrixModel ω d σ) (ho : ∀ i, ρ i 1 = 1)
    (he : ∀ g, Tendsto (fun i => ((ρ i g - σ i g).rank : ℝ) / d i) ω (𝓝 0)) :
    IsMatrixModel ω d ρ := by
  let : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0, hs.1 i⟩⟩
  let f := RankUltraproduct.mk ω k (fun i => Fin (d i))
  have hf (g : G) : f (fun i => ρ i g) = f (fun i => σ i g) :=
    (matrixLimit_eq_iff _ _).mpr (he g)
  refine ⟨hs.1, ho, fun g u => ?_⟩
  have hm := (matrixLimit_eq_iff (ω := ω) (fun i => σ i (g * u))
    ((fun i => σ i g) * (fun i => σ i u))).mpr (hs.2.2 g u)
  rw [map_mul] at hm
  refine (matrixLimit_eq_iff (fun i => ρ i (g * u)) ((fun i => ρ i g) * (fun i => ρ i u))).mp ?_
  rw [map_mul, hf, hf, hf]
  exact hm

theorem modelHom_eq_of_rank_sub [∀ i, Nonempty (Fin (d i))] (φ : MonoidAlgebra k G →+* D)
    (hs : IsMatrixModel ω d σ) (hr : IsMatrixModel ω d ρ)
    (he : ∀ g, Tendsto (fun i => ((ρ i g - σ i g).rank : ℝ) / d i) ω (𝓝 0)) :
    modelHom φ ω ρ hr = modelHom φ ω σ hs := by
  refine RingHom.ext fun x => ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single g a =>
    change modelValue φ ω ρ _ = modelValue φ ω σ _
    unfold modelValue
    rw [RankUltraproduct.mk_eq_iff]
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) (he g)
    rw [Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hh : (modelBlock (ρ i) (single g a)).map φ - (modelBlock (σ i) (single g a)).map φ =
        ((ρ i g - σ i g).map fun c => single g (a * c)).map φ := by
      ext
      simp only [modelBlock_single, Matrix.sub_apply, Matrix.map_apply, mul_sub, single_sub,
        map_sub]
    rw [hh]
    exact_mod_cast rowRank_single_map φ g a (ρ i g - σ i g)

theorem IsMatrixModel.invertible_approximation (hs : IsMatrixModel ω d σ) :
    ∃ ρ : ∀ i, G → Mat k (d i) (d i), IsMatrixModel ω d ρ ∧ (∀ i g, IsUnit (ρ i g)) ∧
      (∀ g, Tendsto (fun i => ((ρ i g - σ i g).rank : ℝ) / d i) ω (𝓝 0)) := by
  obtain ⟨ρ, hu, ho, he⟩ := hs.exists_invertible
  exact ⟨ρ, hs.of_rank_sub ho he, hu, he⟩

end B0194
