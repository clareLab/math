module

public import B0199.Pieces.Duality
public import B0199.Algebra.Projections

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))
  (hP : PolarisationP A) {i j : Fin D.length}
  (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0)

include hP hxy

theorem left_nondegenerate :
    ∀ x ∈ D.part i, (∀ y ∈ D.part j, weilD p A.weil x y = 0) → x = 0 := fun x hx h => by
  have : x ∈ leftKernelPart D i j := ⟨hx, h⟩
  rwa [leftKernelPart_eq_bot D hP hxy, Submodule.mem_bot] at this

theorem right_nondegenerate :
    ∀ y ∈ D.part j, (∀ x ∈ D.part i, (weilD p A.weil).flip y x = 0) → y = 0 := fun y hy h => by
  have : y ∈ rightKernelPart D i j := ⟨hy, fun x hx => h x hx⟩
  rwa [rightKernelPart_eq_bot D hP hxy, Submodule.mem_bot] at this

def leftProjection : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  pairedProjection (weilD p A.weil) (D.part i) (D.part j) (left_nondegenerate D hP hxy)
    (finrank_part_eq_of_pairing D hP hxy)

def rightProjection : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) :=
  pairedProjection (weilD p A.weil).flip (D.part j) (D.part i) (right_nondegenerate D hP hxy)
    (finrank_part_eq_of_pairing D hP hxy).symm

theorem leftProjection_mem (x : SpaceP p (2 * A.dimension * (p - 1))) :
    leftProjection D hP hxy x ∈ D.part i :=
  pairedProjection_mem _ _ _ _ _ x

theorem rightProjection_mem (x : SpaceP p (2 * A.dimension * (p - 1))) :
    rightProjection D hP hxy x ∈ D.part j :=
  pairedProjection_mem _ _ _ _ _ x

theorem leftProjection_self {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ D.part i) :
    leftProjection D hP hxy x = x :=
  pairedProjection_self _ _ _ _ _ hx

theorem rightProjection_self {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ D.part j) :
    rightProjection D hP hxy x = x :=
  pairedProjection_self _ _ _ _ _ hx

theorem weilD_leftProjection (x : SpaceP p (2 * A.dimension * (p - 1)))
    {y : SpaceP p (2 * A.dimension * (p - 1))} (hy : y ∈ D.part j) :
    weilD p A.weil (leftProjection D hP hxy x) y = weilD p A.weil x y :=
  pairedProjection_pair _ _ _ _ _ x y hy

theorem weilD_rightProjection {x : SpaceP p (2 * A.dimension * (p - 1))} (hx : x ∈ D.part i)
    (y : SpaceP p (2 * A.dimension * (p - 1))) :
    weilD p A.weil x (rightProjection D hP hxy y) = weilD p A.weil x y :=
  pairedProjection_pair (weilD p A.weil).flip (D.part j) (D.part i) _ _ y x hx

theorem isEquivariantP_leftProjection :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (leftProjection D hP hxy) := by
  have hi := isStableUnder_actionFamily.mp (D.simple i).1
  have hj := isStableUnder_actionFamily.mp (D.simple j).1
  refine ⟨fun g x => ?_, fun x => ?_⟩
  · exact pairedProjection_commute _ _ _ _ _ (tensorD p A.rep g) (cyclotomicP p L g : ℚ_[p])
      (hi.1 g) (fun y hy => ⟨_, hj.1 g⁻¹ y hy, tensorD_inv_apply g y⟩) (weilD_tensorD hP g) x
  · exact pairedProjection_commute _ _ _ _ _ (zetaOp p (2 * A.dimension)) 1 hi.2
      (fun y hy => ⟨_, pow_mem_of_stable hj.2 _ y hy, zetaOp_pow_apply y⟩)
      (fun x y => by rw [weilD_zetaOp, one_mul]) x

theorem isEquivariantP_rightProjection :
    IsEquivariantP p (tensorD p A.rep) (zetaOp p (2 * A.dimension)) (rightProjection D hP hxy) := by
  have hi := isStableUnder_actionFamily.mp (D.simple i).1
  have hj := isStableUnder_actionFamily.mp (D.simple j).1
  refine ⟨fun g x => ?_, fun x => ?_⟩
  · exact pairedProjection_commute _ _ _ _ _ (tensorD p A.rep g) (cyclotomicP p L g : ℚ_[p])
      (hj.1 g) (fun y hy => ⟨_, hi.1 g⁻¹ y hy, tensorD_inv_apply g y⟩)
      (fun x y => weilD_tensorD hP g y x) x
  · exact pairedProjection_commute _ _ _ _ _ (zetaOp p (2 * A.dimension)) 1 hj.2
      (fun y hy => ⟨_, pow_mem_of_stable hi.2 _ y hy, zetaOp_pow_apply y⟩)
      (fun x y => by
        change weilD p A.weil _ _ = 1 * weilD p A.weil y x
        rw [weilD_zetaOp, one_mul]) x

end B0199.Cyclic
