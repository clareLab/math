module

public import B0194.Rank.CyclicDivisionRank
public import B0194.Rank.CyclicRegular
public import B0194.Rank.DivisionGraph

@[expose] public noncomputable section

namespace B0194

open MonoidAlgebra
open scoped Classical

variable {G E D C : Type*} [Group G] [DivisionRing E] [DivisionRing D] [Group C]
  (φ : MonoidAlgebra E G →+* D) {H : Subgroup G} (χ : H →* Multiplicative ℤ)
  (b : Multiplicative ℤ →* C)

def cyclicBlock (x : MonoidAlgebra E H) : Matrix C C D :=
  fun i j => x.coeff.sum fun g a => if b (χ g) * j = i then φ (single g.val a) else 0

theorem cyclicBlock_add (x y : MonoidAlgebra E H) :
    cyclicBlock φ χ b (x + y) = cyclicBlock φ χ b x + cyclicBlock φ χ b y := by
  refine Matrix.ext fun i j => ?_
  simp only [cyclicBlock, coeff_add, Matrix.add_apply]
  refine Finsupp.sum_add_index' (fun g => by simp) (fun g a c => ?_)
  by_cases h : b (χ g) * j = i <;> simp [h, single_add]

theorem cyclicBlock_single (g : H) (a : E) (i j : C) :
    cyclicBlock φ χ b (single g a) i j =
      if b (χ g) * j = i then φ (single g.val a) else 0 := by
  simp [cyclicBlock, Finsupp.sum_single_index]

variable [Fintype C]

theorem cyclicBlock_mul (x y : MonoidAlgebra E H) :
    cyclicBlock φ χ b (x * y) = cyclicBlock φ χ b x * cyclicBlock φ χ b y := by
  have hz : cyclicBlock φ χ b 0 = 0 := by ext; simp [cyclicBlock]
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, hz, Matrix.zero_mul]
  | add x z hx hz' => rw [add_mul, cyclicBlock_add, cyclicBlock_add, Matrix.add_mul, hx, hz']
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => rw [mul_zero, hz, Matrix.mul_zero]
    | add y z hy hz' => rw [mul_add, cyclicBlock_add, cyclicBlock_add, Matrix.mul_add, hy, hz']
    | single h c =>
      refine Matrix.ext fun i j => ?_
      rw [single_mul_single, cyclicBlock_single, Matrix.mul_apply]
      simp only [cyclicBlock_single, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, map_mul, mul_assoc, ite_mul, zero_mul, Subgroup.coe_mul]
      rw [← map_mul, single_mul_single]

def cyclicRepresentation : MonoidAlgebra E H →+* Matrix C C D where
  toFun := cyclicBlock φ χ b
  map_zero' := by ext; simp [cyclicBlock]
  map_one' := by
    refine Matrix.ext fun i j => ?_
    rw [MonoidAlgebra.one_def, cyclicBlock_single, map_one, map_one, one_mul,
      Subgroup.coe_one, ← MonoidAlgebra.one_def, map_one, Matrix.one_apply, eq_comm (a := j)]
  map_add' := cyclicBlock_add φ χ b
  map_mul' := cyclicBlock_mul φ χ b

theorem cyclicRepresentation_single (g : H) (a : E) (i j : C) :
    cyclicRepresentation φ χ b (single g a) i j =
      if b (χ g) * j = i then φ (single g.val a) else 0 :=
  cyclicBlock_single φ χ b g a i j

omit [Group G] in
theorem exists_groupMatrix {m n : ℕ} (X : Mat (MonoidAlgebra E G) m n) :
    ∃ (T : Finset G) (A : G → Mat E m n), X = groupMatrix A T := by
  let T := Finset.univ.biUnion fun p : Fin m × Fin n => (X p.1 p.2).coeff.support
  refine ⟨T, fun g i j => (X i j).coeff g, Matrix.ext fun i j => ?_⟩
  have hs : (X i j).coeff.support ⊆ T := fun _ h =>
    Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, h⟩
  refine (sum_coeff_single (X i j)).symm.trans ?_
  exact Finset.sum_subset hs fun g _ hg => by
    rw [Finsupp.notMem_support_iff.mp hg, single_zero]

end B0194
