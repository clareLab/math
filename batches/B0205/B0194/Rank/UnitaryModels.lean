module

public import B0194.Rank.MatrixTrace
public import B0194.Rank.ModelImage

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open Matrix hiding single
open scoped Classical InnerProductSpace

variable {G Q I : Type*} [Group G] [Group Q] {q : G →* Q}
  {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat ℂ (d i) (d i)}

theorem IsMatrixModel.exists_rank {k : Type*} [Field k]
    {ρ : ∀ i, G → Mat k (d i) (d i)} (h : IsMatrixModel ω d ρ) :
    ∃ r : SylvesterRank (MonoidAlgebra k G), ∀ m n (A : Mat (MonoidAlgebra k G) m n),
      Tendsto (fun i => ((modelMatrix (ρ i) A).rank : ℝ) / d i) ω (𝓝 (r.rank A)) := by
  let φ := (MonoidAlgebra.lift k k G 1).toRingHom
  obtain ⟨r, hr⟩ := exists_model_rank φ ω d ρ h
  refine ⟨r, fun m n A => (hr m n A).congr' (Eventually.of_forall fun i => ?_)⟩
  have he : (φ : MonoidAlgebra k G → k) = augmentation :=
    funext fun x => (augmentation_eq_lift x).symm
  dsimp only
  rw [← modelExpansion_map, he, modelExpansion_augmentation, rank_eq_finrank_span_row]
  rfl

structure UnitaryModel (q : G →* Q) (ω : Ultrafilter I) (d : I → ℕ)
    (σ : ∀ i, G → Mat ℂ (d i) (d i)) : Prop where
  model : IsMatrixModel ω d σ
  unitary : ∀ i g, σ i g ∈ unitaryGroup (Fin (d i)) ℂ
  trace_limit : ∀ g, Tendsto (fun i => (σ i g).trace / (d i : ℂ)) ω
    (𝓝 (if q g = 1 then 1 else 0))

theorem UnitaryModel.trace_pair (h : UnitaryModel q ω d σ) (g u : G) :
    Tendsto (fun i => ((σ i g)ᴴ * σ i u).trace / (d i : ℂ)) ω
      (𝓝 (if q g = q u then 1 else 0)) := by
  let t := g⁻¹ * u
  have ht := h.trace_limit t
  rw [show (q t = 1) = (q g = q u) by simp [t, inv_mul_eq_one]] at ht
  suffices Tendsto (fun i => ((σ i g)ᴴ * σ i u).trace / (d i : ℂ) -
      (σ i t).trace / (d i : ℂ)) ω (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using this.add ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hc := (h.model.2.2 g t).const_mul (2 : ℝ)
  rw [mul_zero] at hc
  refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hc
  have hg := h.unitary i g
  have hu : (σ i g)ᴴ * σ i u ∈ unitaryGroup (Fin (d i)) ℂ := by
    rw [← star_eq_conjTranspose]
    exact mul_mem (Unitary.star_mem hg) (h.unitary i u)
  have he : (σ i g)ᴴ * σ i g = 1 := Unitary.star_mul_self_of_mem hg
  have hr := rank_mul_le_right (σ i g)ᴴ (σ i (g * t) - σ i g * σ i t)
  rw [show g * t = u from mul_inv_cancel_left g u, mul_sub, ← Matrix.mul_assoc,
    he, Matrix.one_mul] at hr
  rw [← sub_div, norm_div, Complex.norm_natCast, ← mul_div_assoc,
    show g * t = u from mul_inv_cancel_left g u]
  exact div_le_div_of_nonneg_right ((unitary_trace_sub_le _ _ hu (h.unitary i t)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (by norm_num))) (by positivity)

variable {N : ℕ}

def modelSum (ρ : G → Mat ℂ N N) (x : MonoidAlgebra ℂ G) : Mat ℂ N N :=
  (modelBlock ρ x).map augmentation

theorem modelSum_zero (ρ : G → Mat ℂ N N) : modelSum ρ 0 = 0 := by
  rw [modelSum, modelBlock_zero, Matrix.map_zero _ augmentation_zero]

theorem modelSum_add (ρ : G → Mat ℂ N N) (x y : MonoidAlgebra ℂ G) :
    modelSum ρ (x + y) = modelSum ρ x + modelSum ρ y := by
  rw [modelSum, modelBlock_add]
  exact Matrix.ext fun _ _ => augmentation_add _ _

theorem modelSum_single (ρ : G → Mat ℂ N N) (g : G) (a : ℂ) :
    modelSum ρ (single g a) = a • ρ g := by
  rw [modelSum, modelBlock_single]
  exact Matrix.ext fun _ _ => augmentation_single _ _

theorem UnitaryModel.trace_inner (h : UnitaryModel q ω d σ) {ι : Type*} [Fintype ι]
    (j : ι) (x : MonoidAlgebra ℂ G) (y : ι → MonoidAlgebra ℂ G) :
    Tendsto (fun i => ((modelSum (σ i) x)ᴴ * modelSum (σ i) (y j)).trace / (d i : ℂ)) ω
      (𝓝 ⟪markedColumn q (Pi.single j x), markedColumn q y⟫_ℂ) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [modelSum_zero, markedColumn_zero]
  | add x z hx hz =>
    simpa only [modelSum_add, conjTranspose_add, Matrix.add_mul, trace_add, add_div,
      Pi.single_add, markedColumn_add, inner_add_left] using hx.add hz
  | single g a =>
    rw [markedColumn_single, lp.inner_single_left, markedColumn_apply, RCLike.inner_apply]
    generalize y j = z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp [modelSum_zero, mapDomain_zero]
    | add z w hz hw =>
      simpa only [modelSum_add, Matrix.mul_add, trace_add, add_div, mapDomain_add,
        coeff_add, Finsupp.add_apply, add_mul] using hz.add hw
    | single u b =>
      simp only [modelSum_single, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        trace_smul, smul_eq_mul, mul_div_assoc, mapDomain_single, coeff_single,
        Finsupp.single_apply]
      simpa [mul_assoc, mul_comm, mul_left_comm, eq_comm] using
        ((h.trace_pair g u).const_mul b).const_mul (star a)

end B0194
