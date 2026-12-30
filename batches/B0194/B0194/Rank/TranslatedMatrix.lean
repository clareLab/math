module

public import B0194.Rank.SubgroupComparison
public import B0194.Rank.IntersectionEstimate

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix MonoidAlgebra
open scoped Classical

variable {G : Type*} [Group G] {H K : Subgroup G} {ι κ μ ν α β : Type*}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α] [Fintype β]

def groupDiagonal (ι : Type*) (g : G) : Matrix ι ι (MonoidAlgebra ℂ G) :=
  diagonal fun _ => single g 1

theorem conjugate_diagonal (i : K →* H) (g : G) (hg : ∀ t, (i t : G) * g = g * t.val)
    (A : Matrix ι κ (MonoidAlgebra ℂ K)) :
    ((A.map (mapDomain i)).map (mapDomain H.subtype)) * groupDiagonal κ g =
      groupDiagonal ι g * A.map (mapDomain K.subtype) := by
  refine Matrix.ext fun a b => ?_
  rw [groupDiagonal, groupDiagonal, mul_diagonal, diagonal_mul]
  simp only [Matrix.map_apply]
  induction A a b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [mapDomain_add, add_mul, mul_add, hx, hy]
  | single t x =>
    rw [mapDomain_single, mapDomain_single, mapDomain_single, single_mul_single,
      single_mul_single, mul_one, one_mul]
    exact congrArg (fun s => single s x) (hg t)

theorem AgreesOnSubgroup.relativeRank_translated
    {p : SylvesterRank (MonoidAlgebra ℂ G)} (h : AgreesOnSubgroup p H)
    {i : K →* H} (hi : Function.Injective i) (g : G) (hg : ∀ t, (i t : G) * g = g * t.val)
    (A : Matrix ι κ (MonoidAlgebra ℂ K)) (B : Matrix ι μ (MonoidAlgebra ℂ K))
    (C : Matrix α ν (MonoidAlgebra ℂ H)) (D : Matrix α β (MonoidAlgebra ℂ H))
    (M : Matrix ν κ (MonoidAlgebra ℂ H))
    {W : InvariantSubspace κ K} {Y : InvariantSubspace ν H}
    (hm : ∀ x ∈ (induced hi W).1, convolveCLM M x ∈ Y.1) :
    let f := mapDomainRingHom ℂ H.subtype
    p.relativeRank (fromCols (A.map (mapDomain K.subtype)) (B.map (mapDomain K.subtype)))
      (D.map f) (fromCols (C.map f * (M.map f * groupDiagonal κ g)) 0) ≤
      dimDist dim (projectedKernel A B) W + dimDist dim (projectedKernel C D) Y := by
  intro f
  let L := fromCols ((A.map (mapDomain i)).map f) ((B.map (mapDomain i)).map f)
  let N := fromCols (A.map (mapDomain K.subtype)) (B.map (mapDomain K.subtype))
  let P := fromBlocks (groupDiagonal κ g) 0 0 (groupDiagonal μ g)
  have he : L * P = groupDiagonal ι g * N := by
    unfold L P N
    rw [fromCols_mul_fromBlocks, Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_zero,
      add_zero, zero_add]
    exact congrArg₂ fromCols (conjugate_diagonal i g hg A) (conjugate_diagonal i g hg B)
  have hx := p.relativeRank_mul_right L (D.map f)
    (fromCols (C.map f * M.map f) (0 : Matrix α μ _)) N P _ he
  unfold P at hx
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    Matrix.mul_assoc] at hx
  refine hx.trans ?_
  refine (h.relativeRank _ _ C D M).le.trans ?_
  rw [← induced_projectedKernel hi, ← dimDist_induced hi (projectedKernel A B) W]
  exact dimension_sub_inf_le _ _ hm _ _

end B0194
