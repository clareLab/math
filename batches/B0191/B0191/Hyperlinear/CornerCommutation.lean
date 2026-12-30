module

public import B0191.Hyperlinear.CornerModels

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology

namespace CornerModel

variable {G : Type} [Group G] {a : G} (M : CornerModel G a)

def Vanishes (X : ∀ i, ComplexMatrix (M.size i)) : Prop :=
  Tendsto (fun i => cornerSq (M.p i) (X i)) (hyperfilter ℕ) (𝓝 0)

theorem nonneg (i : ℕ) (X : ComplexMatrix (M.size i)) : 0 ≤ cornerSq (M.p i) X :=
  div_nonneg (sq_nonneg _) (M.trace_pos i).le

variable {M} {X Y : ∀ i, ComplexMatrix (M.size i)}

theorem Vanishes.add (hx : M.Vanishes X) (hy : M.Vanishes Y) :
    M.Vanishes (fun i => X i + Y i) := by
  have ht := ((Tendsto.const_mul 2 hx).add (Tendsto.const_mul 2 hy))
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _) ?_ ht
  refine Eventually.of_forall fun i => ?_
  dsimp only [cornerSq]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (matrixVector_add_sq_le _ _) (M.trace_pos i).le

theorem Vanishes.neg (hx : M.Vanishes X) : M.Vanishes (fun i => -X i) := by
  refine Tendsto.congr (fun i => ?_) hx
  simp only [cornerSq, matrixVector_norm_sq, Matrix.neg_apply, norm_neg]

theorem Vanishes.sub (hx : M.Vanishes X) (hy : M.Vanishes Y) :
    M.Vanishes (fun i => X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem Vanishes.left (hx : M.Vanishes X) (u : ∀ i, UnitaryMatrix (M.size i)) :
    M.Vanishes (fun i => (u i).val * X i) := by
  refine Tendsto.congr (fun i => ?_) hx
  simp only [cornerSq, matrixVector_mul_left_norm]

theorem Vanishes.right (hx : M.Vanishes X) (u : ∀ i, UnitaryMatrix (M.size i)) :
    M.Vanishes (fun i => X i * (u i).val) := by
  refine Tendsto.congr (fun i => ?_) hx
  simp only [cornerSq, matrixVector_mul_right_norm]

variable (M)

theorem defect_right (g h : G) :
    M.Vanishes (fun i => matrixDefect (M.unitary i) g h * M.p i) :=
  squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _)
    (Eventually.of_forall fun i => le_add_of_nonneg_right (M.nonneg i _)) (M.defect g h)

theorem defect_left (g h : G) :
    M.Vanishes (fun i => M.p i * matrixDefect (M.unitary i) g h) :=
  squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _)
    (Eventually.of_forall fun i => le_add_of_nonneg_left (M.nonneg i _)) (M.defect g h)

def commutator (g : G) (i : ℕ) : ComplexMatrix (M.size i) :=
  (M.unitary i g).val * M.p i - M.p i * (M.unitary i g).val

theorem commutator_product (g h : G) (i : ℕ) :
    M.commutator (g * h) i =
      (matrixDefect (M.unitary i) g h * M.p i - M.p i * matrixDefect (M.unitary i) g h) +
      (M.unitary i g).val * M.commutator h i + M.commutator g i * (M.unitary i h).val := by
  simp only [commutator, matrixDefect, sub_mul, mul_sub, mul_assoc]
  abel

theorem vanishes_generator {g : G} (hg : g ∈ M.generators) :
    M.Vanishes (M.commutator g) := by
  have hc : 0 < (M.generators.card : ℝ) :=
    by exact_mod_cast Finset.card_pos.mpr ⟨g, hg⟩
  have ht := M.energy.const_mul (4 * M.generators.card : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun i => M.nonneg i _) ?_ ht
  refine Eventually.of_forall fun i => ?_
  dsimp only [cornerSq, commutatorEnergy]
  rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  exact div_le_div_of_nonneg_right (Finset.single_le_sum
    (f := fun g => ‖matrixVector (M.commutator g i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hg) (M.trace_pos i).le

theorem vanishes_commutator (g : G) : M.Vanishes (M.commutator g) := by
  have hg : g ∈ Subgroup.closure (M.generators : Set G) := by
    rw [M.generating]
    exact Subgroup.mem_top _
  have h₁ : M.Vanishes (M.commutator 1) := by
    simp [Vanishes, commutator, M.identity, cornerSq, matrixVector_norm_sq]
  induction hg using Subgroup.closure_induction with
  | mem g h => exact M.vanishes_generator h
  | one => exact h₁
  | mul g h _ _ ig ih =>
    have hh := (((M.defect_right g h).sub (M.defect_left g h)).add
      (ih.left (fun i => M.unitary i g))).add (ig.right (fun i => M.unitary i h))
    exact (show M.commutator (g * h) = _ from funext (M.commutator_product g h)).symm ▸ hh
  | inv g _ ih =>
    have h := (((M.defect_right g g⁻¹).sub (M.defect_left g g⁻¹)).add
      (ih.right (fun i => M.unitary i g⁻¹))).neg.left (fun i => (M.unitary i g)⁻¹)
    convert h using 1
    funext i
    have he := M.commutator_product g g⁻¹ i
    rw [mul_inv_cancel, show M.commutator 1 i = 0 by simp [commutator, M.identity]] at he
    rw [neg_eq_of_add_eq_zero_left (show (M.unitary i g).val * M.commutator g⁻¹ i +
      (matrixDefect (M.unitary i) g g⁻¹ * M.p i - M.p i * matrixDefect (M.unitary i) g g⁻¹ +
        M.commutator g i * (M.unitary i g⁻¹).val) = 0 by rw [he]; abel)]
    change _ = star (M.unitary i g).val * ((M.unitary i g).val * M.commutator g⁻¹ i)
    rw [← mul_assoc, (M.unitary i g).property.1, one_mul]

end CornerModel

end

end B0191
