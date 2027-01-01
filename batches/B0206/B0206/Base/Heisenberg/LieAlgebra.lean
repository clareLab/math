module

public import B0206.Base.Lie.BakerCampbellHausdorff
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0206.Base

@[ext]
structure HeisenbergAlgebra where
  x : ℝ
  y : ℝ
  t : ℝ

namespace HeisenbergAlgebra

instance : Zero HeisenbergAlgebra :=
  ⟨⟨0, 0, 0⟩⟩

instance : Add HeisenbergAlgebra :=
  ⟨fun v w => ⟨v.x + w.x, v.y + w.y, v.t + w.t⟩⟩

instance : Neg HeisenbergAlgebra :=
  ⟨fun v => ⟨-v.x, -v.y, -v.t⟩⟩

instance : SMul ℝ HeisenbergAlgebra :=
  ⟨fun c v => ⟨c * v.x, c * v.y, c * v.t⟩⟩

instance : Bracket HeisenbergAlgebra HeisenbergAlgebra :=
  ⟨fun v w => ⟨0, 0, v.x * w.y - v.y * w.x⟩⟩

variable (v w : HeisenbergAlgebra) (c : ℝ)

@[simp] theorem zero_x : (0 : HeisenbergAlgebra).x = 0 := rfl
@[simp] theorem zero_y : (0 : HeisenbergAlgebra).y = 0 := rfl
@[simp] theorem zero_t : (0 : HeisenbergAlgebra).t = 0 := rfl
@[simp] theorem add_x : (v + w).x = v.x + w.x := rfl
@[simp] theorem add_y : (v + w).y = v.y + w.y := rfl
@[simp] theorem add_t : (v + w).t = v.t + w.t := rfl
@[simp] theorem neg_x : (-v).x = -v.x := rfl
@[simp] theorem neg_y : (-v).y = -v.y := rfl
@[simp] theorem neg_t : (-v).t = -v.t := rfl
@[simp] theorem smul_x : (c • v).x = c * v.x := rfl
@[simp] theorem smul_y : (c • v).y = c * v.y := rfl
@[simp] theorem smul_t : (c • v).t = c * v.t := rfl
@[simp] theorem lie_x : ⁅v, w⁆.x = 0 := rfl
@[simp] theorem lie_y : ⁅v, w⁆.y = 0 := rfl
@[simp] theorem lie_t : ⁅v, w⁆.t = v.x * w.y - v.y * w.x := rfl

instance : AddCommGroup HeisenbergAlgebra where
  add_assoc u v w := by ext <;> simp [add_assoc]
  zero_add v := by ext <;> simp
  add_zero v := by ext <;> simp
  add_comm v w := by ext <;> simp [add_comm]
  neg_add_cancel v := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sub_x : (v - w).x = v.x - w.x := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

@[simp] theorem sub_y : (v - w).y = v.y - w.y := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

@[simp] theorem sub_t : (v - w).t = v.t - w.t := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

instance : Module ℝ HeisenbergAlgebra where
  one_smul v := by ext <;> simp
  mul_smul c d v := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c v w := by ext <;> simp [mul_add]
  add_smul c d v := by ext <;> simp [add_mul]
  zero_smul v := by ext <;> simp

instance : LieRing HeisenbergAlgebra where
  add_lie u v w := by ext <;> simp; ring
  lie_add u v w := by ext <;> simp; ring
  lie_self v := by ext <;> simp; ring
  leibniz_lie u v w := by ext <;> simp

instance : LieAlgebra ℝ HeisenbergAlgebra where
  lie_smul c v w := by ext <;> simp; ring

def equivProd : HeisenbergAlgebra ≃ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun v := (v.x, v.y, v.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ HeisenbergAlgebra :=
  equivProd.symm.finiteDimensional

def horizontal : Submodule ℝ HeisenbergAlgebra where
  carrier := {v | v.t = 0}
  add_mem' {v w} hv hw := by
    change v.t = 0 at hv
    change w.t = 0 at hw
    change v.t + w.t = 0
    rw [hv, hw, add_zero]
  zero_mem' := rfl
  smul_mem' c v hv := by
    change v.t = 0 at hv
    change c * v.t = 0
    rw [hv, mul_zero]

def vertical : Submodule ℝ HeisenbergAlgebra where
  carrier := {v | v.x = 0 ∧ v.y = 0}
  add_mem' {v w} hv hw := by
    change v.x = 0 ∧ v.y = 0 at hv
    change w.x = 0 ∧ w.y = 0 at hw
    change v.x + w.x = 0 ∧ v.y + w.y = 0
    rw [hv.1, hv.2, hw.1, hw.2, add_zero]
    exact ⟨rfl, rfl⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c v hv := by
    change v.x = 0 ∧ v.y = 0 at hv
    change c * v.x = 0 ∧ c * v.y = 0
    rw [hv.1, hv.2, mul_zero]
    exact ⟨rfl, rfl⟩

theorem mem_horizontal : v ∈ horizontal ↔ v.t = 0 :=
  Iff.rfl

theorem mem_vertical : v ∈ vertical ↔ v.x = 0 ∧ v.y = 0 :=
  Iff.rfl

theorem isCompl_horizontal_vertical : IsCompl horizontal vertical := by
  refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_horizontal] at hv
    rw [mem_vertical] at hv'
    ext
    · exact hv'.1
    · exact hv'.2
    · exact hv
  · refine Submodule.eq_top_iff'.2 fun v => Submodule.mem_sup.2
      ⟨⟨v.x, v.y, 0⟩, rfl, ⟨0, 0, v.t⟩, ⟨rfl, rfl⟩, ?_⟩
    ext <;> simp

noncomputable def layer : ℕ → Submodule ℝ HeisenbergAlgebra
  | 1 => horizontal
  | 2 => vertical
  | _ => ⊥

theorem isInternal_layer : DirectSum.IsInternal fun j : Fin 2 => layer ((j : ℕ) + 1) :=
  (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : Fin 2) ≠ 1)
    (Set.ext fun k => by fin_cases k <;> simp)).2 isCompl_horizontal_vertical

def horizontalInner : LinearMap.BilinForm ℝ horizontal :=
  LinearMap.mk₂ ℝ (fun v w => (v : HeisenbergAlgebra).x * (w : HeisenbergAlgebra).x +
      (v : HeisenbergAlgebra).y * (w : HeisenbergAlgebra).y)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring)

theorem horizontalInner_apply (v w : horizontal) :
    horizontalInner v w = (v : HeisenbergAlgebra).x * (w : HeisenbergAlgebra).x +
      (v : HeisenbergAlgebra).y * (w : HeisenbergAlgebra).y :=
  rfl

theorem horizontalInner_comm (v w : horizontal) : horizontalInner v w = horizontalInner w v := by
  rw [horizontalInner_apply, horizontalInner_apply]
  ring

theorem horizontalInner_pos (v : horizontal) (hv : v ≠ 0) : 0 < horizontalInner v v := by
  rw [horizontalInner_apply]
  have hvt : (v : HeisenbergAlgebra).t = 0 := v.2
  by_contra hle
  push Not at hle
  have hx : (v : HeisenbergAlgebra).x = 0 := by nlinarith
  have hy : (v : HeisenbergAlgebra).y = 0 := by nlinarith
  exact hv (Subtype.ext (HeisenbergAlgebra.ext hx hy hvt))

theorem exists_lie_eq (u : HeisenbergAlgebra) (hu : u ∈ vertical) :
    ∃ v ∈ horizontal, ∃ w ∈ horizontal, ⁅v, w⁆ = u :=
  ⟨⟨1, 0, 0⟩, rfl, ⟨0, u.t, 0⟩, rfl, by
    rw [mem_vertical] at hu
    ext <;> simp [hu.1, hu.2]⟩

theorem lie_mem_vertical (v w : HeisenbergAlgebra) : ⁅v, w⁆ ∈ vertical :=
  ⟨rfl, rfl⟩

theorem span_lie_horizontal :
    Submodule.span ℝ {z | ∃ x ∈ horizontal, ∃ y ∈ horizontal, ⁅x, y⁆ = z} = vertical := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun u hu => Submodule.subset_span ?_
  · rintro u ⟨v, -, w, -, rfl⟩
    exact lie_mem_vertical v w
  · exact exists_lie_eq u hu

theorem lie_eq_zero_of_mem_vertical (v w : HeisenbergAlgebra) (hw : w ∈ vertical) :
    ⁅v, w⁆ = 0 := by
  rw [mem_vertical] at hw
  ext <;> simp [hw.1, hw.2]

theorem vertical_ne_bot : vertical ≠ ⊥ := by
  intro h
  have hmem : (⟨0, 0, 1⟩ : HeisenbergAlgebra) ∈ (⊥ : Submodule ℝ HeisenbergAlgebra) := by
    rw [← h]
    exact ⟨rfl, rfl⟩
  rw [Submodule.mem_bot] at hmem
  have h1 := congrArg HeisenbergAlgebra.t hmem
  simp at h1

noncomputable def stratification : Stratification HeisenbergAlgebra where
  step := 2
  layer := layer
  isInternal := isInternal_layer
  span_bracket j hj hj2 := by
    obtain rfl : j = 1 := by omega
    exact span_lie_horizontal
  bracket_top v _ w hw := lie_eq_zero_of_mem_vertical v w hw
  top_ne_bot := vertical_ne_bot
  inner := horizontalInner
  inner_isSymm := ⟨horizontalInner_comm⟩
  inner_pos := horizontalInner_pos

end HeisenbergAlgebra

end B0206.Base
