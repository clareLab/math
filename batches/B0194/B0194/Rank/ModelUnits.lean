module

public import B0194.Rank.RankFactorization
public import B0194.Rank.InvertibleSum

@[expose] public noncomputable section

namespace B0194

open Filter Topology MonoidAlgebra
open scoped Classical

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  {φ : MonoidAlgebra k G →+* D} (hf : IsHughesFree k G D φ) (hl : LocallyIndicable G)
  {ω : Ultrafilter I} {d : I → ℕ} {σ : ∀ i, G → Mat k (d i) (d i)}
  (hs : IsMatrixModel ω d σ)

include hf hl hs in
theorem IsHughesFree.tendsto_scalar_model {x : MonoidAlgebra k G} (hx : x ≠ 0) :
    Tendsto (fun i => (rowRank (twistedModel φ (σ i)
      (Matrix.of fun (_ _ : Fin 1) => x)) : ℝ) / d i) ω (𝓝 1) := by
  let A := fun g => Matrix.of fun (_ _ : Fin 1) => x.coeff g
  let X := Matrix.of fun (_ _ : Fin 1) => x
  have ht : x.coeff.support.Nonempty := by
    by_contra ht
    have hz := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp ht)
    exact hx (by ext g; simp [hz])
  have he : groupMatrix A x.coeff.support = X := Matrix.ext fun _ _ => sum_coeff_single x
  have h := hf.model_limit_of_factorization hl ht A X 1
    (by rw [he, Matrix.mul_one]) (fun g hg => one_le_rowRank_scalar
      (Finsupp.mem_support_iff.mp hg)) hs
  rw [he, Nat.cast_one] at h
  exact h

variable [∀ i, Nonempty (Fin (d i))]

include hf hl in
theorem IsHughesFree.modelHom_isUnit {x : MonoidAlgebra k G} (hx : x ≠ 0) :
    IsUnit (modelHom φ ω σ hs x) := by
  apply isUnit_of_scalar_matrix
  rw [RankUltraproduct.isUnit_iff, Nat.cast_one]
  exact tendsto_nhds_unique (tendsto_modelHom φ ω σ hs (Matrix.of fun (_ _ : Fin 1) => x))
    (hf.tendsto_scalar_model hl hs hx)

include hf hl in
theorem IsHughesFree.modelHom_injective : Function.Injective (modelHom φ ω σ hs) := by
  let s := RankUltraproduct.rank ω D (fun i => Fin (d i))
  have : Nontrivial (MatrixLimit ω D d) := by
    refine ⟨0, 1, fun he => ?_⟩
    exact zero_ne_one (s.scalarRank_zero.symm.trans ((congrArg s.scalarRank he).trans
      s.scalarRank_one))
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra he
  exact (hf.modelHom_isUnit hl hs he).ne_zero hx

end B0194
