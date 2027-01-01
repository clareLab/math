module

public import B0194.Rank.UltraproductRank
public import B0194.Groups.FoxCalculus

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra Filter Topology
open scoped Classical

variable {G k D I : Type*} [Group G] [Field k] [DivisionRing D]
  (φ : MonoidAlgebra k G →+* D) {N : ℕ} (σ : G → Mat k N N)

def modelBlock (x : MonoidAlgebra k G) : Mat (MonoidAlgebra k G) N N :=
  fun i j => x.coeff.sum fun g c => single g (c * σ g i j)

theorem modelBlock_zero : modelBlock σ 0 = 0 := by
  apply Matrix.ext
  intro i j
  simp [modelBlock]

theorem modelBlock_add (x y : MonoidAlgebra k G) :
    modelBlock σ (x + y) = modelBlock σ x + modelBlock σ y := by
  refine Matrix.ext fun i j => ?_
  simp only [modelBlock, coeff_add, Matrix.add_apply]
  exact Finsupp.sum_add_index' (fun g => by simp)
    (fun g a b => by rw [add_mul, single_add])

omit [Group G] in
theorem modelBlock_single (g : G) (a : k) :
    modelBlock σ (single g a) = (σ g).map (fun c => single g (a * c)) := by
  refine Matrix.ext fun i j => ?_
  simp [modelBlock, Finsupp.sum_single_index]

theorem modelBlock_map (x : MonoidAlgebra k G) (i j : Fin N) :
    φ (modelBlock σ x i j) = x.coeff.sum fun g c => φ (single g (c * σ g i j)) := by
  rw [modelBlock, map_finsuppSum]

theorem modelBlock_one (h : σ 1 = 1) : modelBlock σ 1 = 1 := by
  rw [MonoidAlgebra.one_def, modelBlock_single, h]
  exact Matrix.map_one _ (by simp) (by simp [MonoidAlgebra.one_def])

theorem modelBlock_mul_single (g h : G) (a b : k) :
    modelBlock σ (single g a) * modelBlock σ (single h b) =
      (σ g * σ h).map (fun c => single (g * h) (a * b * c)) := by
  rw [modelBlock_single, modelBlock_single]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, single_mul_single, Finset.mul_sum]
  let f : k →+ MonoidAlgebra k G :=
    { toFun := single (g * h)
      map_zero' := by simp
      map_add' := fun _ _ => single_add _ _ _ }
  change _ = f (∑ l, _)
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    congrArg (single (g * h)) (mul_mul_mul_comm _ _ _ _)

def modelExpansion {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    Matrix (Fin m × Fin N) (Fin n × Fin N) (MonoidAlgebra k G) :=
  fun p q => modelBlock σ (A p.1 q.1) p.2 q.2

theorem modelExpansion_map {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    (modelExpansion σ A).map φ = twistedModel φ σ A :=
  Matrix.ext fun _ _ => modelBlock_map φ σ _ _ _

theorem modelExpansion_augmentation {m n : ℕ} (A : Mat (MonoidAlgebra k G) m n) :
    (modelExpansion σ A).map augmentation = modelMatrix σ A := by
  refine Matrix.ext fun p q => ?_
  simp only [Matrix.map_apply, modelExpansion, modelBlock, modelMatrix]
  rw [augmentation_eq_lift, map_finsuppSum]
  simp [lift_single]

end B0194
