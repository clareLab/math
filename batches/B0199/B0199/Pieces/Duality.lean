module

public import B0199.Pieces.Blocks
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  {A : CyclicRealization p F L}
  (D : Decomposition (actionFamily p (fun g => tensorD p A.rep g) (zetaOp p (2 * A.dimension))))

theorem tensorD_inv_apply (g : Gal(L/F)) (y : SpaceP p (2 * A.dimension * (p - 1))) :
    tensorD p A.rep g (tensorD p A.rep g⁻¹ y) = y := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

theorem zetaOp_pow_apply (y : SpaceP p (2 * A.dimension * (p - 1))) :
    zetaOp p (2 * A.dimension) ((zetaOp p (2 * A.dimension) ^ (p - 1)) y) = y := by
  rw [← mul_apply_eq_comp, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le,
    zetaOp_pow_prime, one_apply_eq_self]

theorem weilD_tensorD (hP : PolarisationP A) (g : Gal(L/F))
    (x y : SpaceP p (2 * A.dimension * (p - 1))) :
    weilD p A.weil (tensorD p A.rep g x) (tensorD p A.rep g y) =
      (cyclotomicP p L g : ℚ_[p]) * weilD p A.weil x y :=
  weilD_tensorMap p A.weil (A.rep g) _ (hP.2.2.1 g) x y

def leftKernelPart (i j : Fin D.length) :
    Submodule ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) where
  carrier := {x | x ∈ D.part i ∧ ∀ y ∈ D.part j, weilD p A.weil x y = 0}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun y hy => by
    rw [map_add, LinearMap.add_apply, ha.2 y hy, hb.2 y hy, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun y _ => by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, fun y hy => by
    rw [map_smul, LinearMap.smul_apply, hx.2 y hy, smul_zero]⟩

def rightKernelPart (i j : Fin D.length) :
    Submodule ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) where
  carrier := {y | y ∈ D.part j ∧ ∀ x ∈ D.part i, weilD p A.weil x y = 0}
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, fun x hx => by
    rw [map_add, ha.2 x hx, hb.2 x hx, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun x _ => by rw [map_zero]⟩
  smul_mem' := fun c y hy => ⟨Submodule.smul_mem _ c hy.1, fun x hx => by
    rw [map_smul, hy.2 x hx, smul_zero]⟩

theorem leftKernelPart_eq_bot (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) :
    leftKernelPart D i j = ⊥ := by
  have hi := isStableUnder_actionFamily.mp (D.simple i).1
  have hj := isStableUnder_actionFamily.mp (D.simple j).1
  have hst : IsStableUnder (actionFamily p (fun g => tensorD p A.rep g)
      (zetaOp p (2 * A.dimension))) (leftKernelPart D i j) := by
    rw [isStableUnder_actionFamily]
    refine ⟨fun g x hx => ⟨hi.1 g x hx.1, fun y hy => ?_⟩,
      fun x hx => ⟨hi.2 x hx.1, fun y hy => ?_⟩⟩
    · rw [← tensorD_inv_apply g y, weilD_tensorD hP, hx.2 _ (hj.1 _ y hy), mul_zero]
    · rw [← zetaOp_pow_apply y, weilD_zetaOp, hx.2 _ (pow_mem_of_stable hj.2 _ y hy)]
  rcases (D.simple i).2.2 _ (fun x (hx : x ∈ leftKernelPart D i j) => hx.1) hst with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx, y, hy, hne⟩ := hxy
    have : x ∈ leftKernelPart D i j := h ▸ hx
    exact hne (this.2 y hy)

theorem rightKernelPart_eq_bot (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) :
    rightKernelPart D i j = ⊥ := by
  have hi := isStableUnder_actionFamily.mp (D.simple i).1
  have hj := isStableUnder_actionFamily.mp (D.simple j).1
  have hst : IsStableUnder (actionFamily p (fun g => tensorD p A.rep g)
      (zetaOp p (2 * A.dimension))) (rightKernelPart D i j) := by
    rw [isStableUnder_actionFamily]
    refine ⟨fun g y hy => ⟨hj.1 g y hy.1, fun x hx => ?_⟩,
      fun y hy => ⟨hj.2 y hy.1, fun x hx => ?_⟩⟩
    · rw [← tensorD_inv_apply g x, weilD_tensorD hP, hy.2 _ (hi.1 _ x hx), mul_zero]
    · rw [← zetaOp_pow_apply x, weilD_zetaOp, hy.2 _ (pow_mem_of_stable hi.2 _ x hx)]
  rcases (D.simple j).2.2 _ (fun y (hy : y ∈ rightKernelPart D i j) => hy.1) hst with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx, y, hy, hne⟩ := hxy
    have : y ∈ rightKernelPart D i j := h ▸ hy
    exact hne (this.2 x hx)

def partPairing (i j : Fin D.length) : D.part i →ₗ[ℚ_[p]] D.part j →ₗ[ℚ_[p]] ℚ_[p] :=
  (weilD p A.weil).compl₁₂ (D.part i).subtype (D.part j).subtype

theorem partPairing_injective (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) :
    Function.Injective (partPairing D i j) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have hmem : x.1 ∈ leftKernelPart D i j := ⟨x.2, fun y hy => by
    have := LinearMap.congr_fun hx ⟨y, hy⟩
    simpa [partPairing] using this⟩
  rw [leftKernelPart_eq_bot D hP hxy, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

theorem partPairing_flip_injective (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) :
    Function.Injective (partPairing D i j).flip := by
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  have hmem : y.1 ∈ rightKernelPart D i j := ⟨y.2, fun x hx => by
    have := LinearMap.congr_fun hy ⟨x, hx⟩
    simpa [partPairing] using this⟩
  rw [rightKernelPart_eq_bot D hP hxy, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

theorem finrank_part_eq_of_pairing (hP : PolarisationP A) {i j : Fin D.length}
    (hxy : ∃ x ∈ D.part i, ∃ y ∈ D.part j, weilD p A.weil x y ≠ 0) :
    Module.finrank ℚ_[p] (D.part i) = Module.finrank ℚ_[p] (D.part j) := by
  refine le_antisymm ?_ ?_
  · calc Module.finrank ℚ_[p] (D.part i)
        ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] (D.part j)) :=
          LinearMap.finrank_le_finrank_of_injective (partPairing_injective D hP hxy)
      _ = Module.finrank ℚ_[p] (D.part j) := Subspace.dual_finrank_eq
  · calc Module.finrank ℚ_[p] (D.part j)
        ≤ Module.finrank ℚ_[p] (Module.Dual ℚ_[p] (D.part i)) :=
          LinearMap.finrank_le_finrank_of_injective (partPairing_flip_injective D hP hxy)
      _ = Module.finrank ℚ_[p] (D.part i) := Subspace.dual_finrank_eq

end B0199.Cyclic
