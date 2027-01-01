module

public import B0206.Base.Lie.BakerCampbellHausdorff
public import B0197.Heis.Metric
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace B0206.Optimal

open B0206.Base B0197 B0197.Statements

@[ext]
structure HeisenbergLieAlgebra (k : ℕ) where
  x : Fin k → ℝ
  y : Fin k → ℝ
  t : ℝ

namespace HeisenbergLieAlgebra

variable {k : ℕ}

instance : Zero (HeisenbergLieAlgebra k) :=
  ⟨⟨0, 0, 0⟩⟩

instance : Add (HeisenbergLieAlgebra k) :=
  ⟨fun v w => ⟨v.x + w.x, v.y + w.y, v.t + w.t⟩⟩

instance : Neg (HeisenbergLieAlgebra k) :=
  ⟨fun v => ⟨-v.x, -v.y, -v.t⟩⟩

instance : SMul ℝ (HeisenbergLieAlgebra k) :=
  ⟨fun c v => ⟨c • v.x, c • v.y, c * v.t⟩⟩

instance : Bracket (HeisenbergLieAlgebra k) (HeisenbergLieAlgebra k) :=
  ⟨fun v w => ⟨0, 0, symp v.x v.y w.x w.y⟩⟩

variable (v w : HeisenbergLieAlgebra k) (c : ℝ)

@[simp] theorem zero_x : (0 : HeisenbergLieAlgebra k).x = 0 := rfl
@[simp] theorem zero_y : (0 : HeisenbergLieAlgebra k).y = 0 := rfl
@[simp] theorem zero_t : (0 : HeisenbergLieAlgebra k).t = 0 := rfl
@[simp] theorem add_x : (v + w).x = v.x + w.x := rfl
@[simp] theorem add_y : (v + w).y = v.y + w.y := rfl
@[simp] theorem add_t : (v + w).t = v.t + w.t := rfl
@[simp] theorem neg_x : (-v).x = -v.x := rfl
@[simp] theorem neg_y : (-v).y = -v.y := rfl
@[simp] theorem neg_t : (-v).t = -v.t := rfl
@[simp] theorem smul_x : (c • v).x = c • v.x := rfl
@[simp] theorem smul_y : (c • v).y = c • v.y := rfl
@[simp] theorem smul_t : (c • v).t = c * v.t := rfl
@[simp] theorem lie_x : ⁅v, w⁆.x = 0 := rfl
@[simp] theorem lie_y : ⁅v, w⁆.y = 0 := rfl
@[simp] theorem lie_t : ⁅v, w⁆.t = symp v.x v.y w.x w.y := rfl

instance : AddCommGroup (HeisenbergLieAlgebra k) where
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

instance : Module ℝ (HeisenbergLieAlgebra k) where
  one_smul v := by ext <;> simp
  mul_smul c d v := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c v w := by ext <;> simp [mul_add]
  add_smul c d v := by ext <;> simp [add_mul]
  zero_smul v := by ext <;> simp

theorem symp_zero_zero_left (x' y' : Fin k → ℝ) : symp (0 : Fin k → ℝ) 0 x' y' = 0 := by
  simp [symp]

theorem symp_zero_zero_right (x y : Fin k → ℝ) : symp x y (0 : Fin k → ℝ) 0 = 0 := by
  simp [symp]

instance : LieRing (HeisenbergLieAlgebra k) where
  add_lie u v w := by
    ext <;> simp [symp_add_left]
  lie_add u v w := by
    ext <;> simp [symp_add_right]
  lie_self v := by
    ext <;> simp [symp_self]
  leibniz_lie u v w := by
    ext <;> simp [symp_zero_zero_left, symp_zero_zero_right]

instance : LieAlgebra ℝ (HeisenbergLieAlgebra k) where
  lie_smul c v w := by
    ext
    · simp
    · simp
    · simp only [lie_t, smul_x, smul_y, smul_t, symp, Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

def equivProd : HeisenbergLieAlgebra k ≃ₗ[ℝ] (Fin k → ℝ) × (Fin k → ℝ) × ℝ where
  toFun v := (v.x, v.y, v.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (HeisenbergLieAlgebra k) :=
  equivProd.symm.finiteDimensional

def horizontal : Submodule ℝ (HeisenbergLieAlgebra k) where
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

def vertical : Submodule ℝ (HeisenbergLieAlgebra k) where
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
    change c • v.x = 0 ∧ c • v.y = 0
    rw [hv.1, hv.2, smul_zero]
    exact ⟨rfl, rfl⟩

theorem mem_horizontal : v ∈ (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)) ↔ v.t = 0 :=
  Iff.rfl

theorem mem_vertical :
    v ∈ (vertical : Submodule ℝ (HeisenbergLieAlgebra k)) ↔ v.x = 0 ∧ v.y = 0 :=
  Iff.rfl

theorem isCompl_horizontal_vertical :
    IsCompl (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)) vertical := by
  refine ⟨Submodule.disjoint_def.2 fun v hv hv' => ?_, codisjoint_iff.2 ?_⟩
  · rw [mem_horizontal] at hv
    rw [mem_vertical] at hv'
    exact HeisenbergLieAlgebra.ext hv'.1 hv'.2 hv
  · refine Submodule.eq_top_iff'.2 fun v => Submodule.mem_sup.2
      ⟨⟨v.x, v.y, 0⟩, rfl, ⟨0, 0, v.t⟩, ⟨rfl, rfl⟩, ?_⟩
    ext <;> simp

noncomputable def layer : ℕ → Submodule ℝ (HeisenbergLieAlgebra k)
  | 1 => horizontal
  | 2 => vertical
  | _ => ⊥

theorem isInternal_layer :
    DirectSum.IsInternal fun j : Fin 2 => (layer ((j : ℕ) + 1) :
      Submodule ℝ (HeisenbergLieAlgebra k)) :=
  (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : Fin 2) ≠ 1)
    (Set.ext fun j => by fin_cases j <;> simp)).2 isCompl_horizontal_vertical

def horizontalInner : LinearMap.BilinForm ℝ (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)) :=
  LinearMap.mk₂ ℝ (fun v w => ∑ i, ((v : HeisenbergLieAlgebra k).x i *
      (w : HeisenbergLieAlgebra k).x i + (v : HeisenbergLieAlgebra k).y i *
      (w : HeisenbergLieAlgebra k).y i))
    (fun _ _ _ => by
      simp only [Submodule.coe_add, add_x, add_y, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun _ _ _ => by
      simp only [Submodule.coe_smul, smul_x, smul_y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun _ _ _ => by
      simp only [Submodule.coe_add, add_x, add_y, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun _ _ _ => by
      simp only [Submodule.coe_smul, smul_x, smul_y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem horizontalInner_apply (v w : (horizontal : Submodule ℝ (HeisenbergLieAlgebra k))) :
    horizontalInner v w = ∑ i, ((v : HeisenbergLieAlgebra k).x i *
      (w : HeisenbergLieAlgebra k).x i +
      (v : HeisenbergLieAlgebra k).y i * (w : HeisenbergLieAlgebra k).y i) :=
  rfl

theorem horizontalInner_comm (v w : (horizontal : Submodule ℝ (HeisenbergLieAlgebra k))) :
    horizontalInner v w = horizontalInner w v := by
  rw [horizontalInner_apply, horizontalInner_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem horizontalInner_pos (v : (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)))
    (hv : v ≠ 0) : 0 < horizontalInner v v := by
  rw [horizontalInner_apply]
  have hvt : (v : HeisenbergLieAlgebra k).t = 0 := v.2
  by_contra hle
  push Not at hle
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ (v : HeisenbergLieAlgebra k).x i *
      (v : HeisenbergLieAlgebra k).x i + (v : HeisenbergLieAlgebra k).y i *
      (v : HeisenbergLieAlgebra k).y i := fun i _ =>
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm hle (Finset.sum_nonneg hnn))
  apply hv
  apply Subtype.ext
  ext i
  · have := h0 i (Finset.mem_univ i)
    simp only [ZeroMemClass.coe_zero, zero_x, Pi.zero_apply]
    nlinarith [mul_self_nonneg ((v : HeisenbergLieAlgebra k).x i),
      mul_self_nonneg ((v : HeisenbergLieAlgebra k).y i)]
  · have := h0 i (Finset.mem_univ i)
    simp only [ZeroMemClass.coe_zero, zero_y, Pi.zero_apply]
    nlinarith [mul_self_nonneg ((v : HeisenbergLieAlgebra k).x i),
      mul_self_nonneg ((v : HeisenbergLieAlgebra k).y i)]
  · simpa using hvt

theorem lie_mem_vertical (v w : HeisenbergLieAlgebra k) :
    ⁅v, w⁆ ∈ (vertical : Submodule ℝ (HeisenbergLieAlgebra k)) :=
  ⟨rfl, rfl⟩

theorem span_lie_horizontal (hk : 0 < k) :
    Submodule.span ℝ {z : HeisenbergLieAlgebra k |
      ∃ x ∈ (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)),
      ∃ y ∈ (horizontal : Submodule ℝ (HeisenbergLieAlgebra k)), ⁅x, y⁆ = z} =
      vertical := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun u hu => Submodule.subset_span ?_
  · rintro u ⟨v, -, w, -, rfl⟩
    exact lie_mem_vertical v w
  · rw [mem_vertical] at hu
    refine ⟨⟨Pi.single ⟨0, hk⟩ 1, 0, 0⟩, rfl, ⟨0, Pi.single ⟨0, hk⟩ u.t, 0⟩, rfl, ?_⟩
    ext i
    · simp [hu.1]
    · simp [hu.2]
    · simp [symp, Pi.single_apply]

theorem lie_eq_zero_of_mem_vertical (v w : HeisenbergLieAlgebra k)
    (hw : w ∈ (vertical : Submodule ℝ (HeisenbergLieAlgebra k))) : ⁅v, w⁆ = 0 := by
  rw [mem_vertical] at hw
  ext <;> simp [hw.1, hw.2, symp_zero_zero_right]

theorem vertical_ne_bot : (vertical : Submodule ℝ (HeisenbergLieAlgebra k)) ≠ ⊥ := by
  intro h
  have hmem : (⟨0, 0, 1⟩ : HeisenbergLieAlgebra k) ∈
      (⊥ : Submodule ℝ (HeisenbergLieAlgebra k)) := by
    rw [← h]
    exact ⟨rfl, rfl⟩
  rw [Submodule.mem_bot] at hmem
  have h1 := congrArg HeisenbergLieAlgebra.t hmem
  simp at h1

noncomputable def stratification (k : ℕ) (hk : 0 < k) :
    Stratification (HeisenbergLieAlgebra k) where
  step := 2
  layer := layer
  isInternal := isInternal_layer
  span_bracket j hj hj2 := by
    obtain rfl : j = 1 := by omega
    exact span_lie_horizontal hk
  bracket_top v _ w hw := lie_eq_zero_of_mem_vertical v w hw
  top_ne_bot := vertical_ne_bot
  inner := horizontalInner
  inner_isSymm := ⟨horizontalInner_comm⟩
  inner_pos := horizontalInner_pos

theorem stratification_step (hk : 0 < k) : (stratification k hk).step = 2 :=
  rfl

def ofHeis (g : Heis k) : HeisenbergLieAlgebra k :=
  ⟨g.x, g.y, g.t⟩

theorem ofHeis_injective : Function.Injective (ofHeis : Heis k → HeisenbergLieAlgebra k) := by
  intro g h hgh
  have h1 := congrArg HeisenbergLieAlgebra.x hgh
  have h2 := congrArg HeisenbergLieAlgebra.y hgh
  have h3 := congrArg HeisenbergLieAlgebra.t hgh
  exact Heis.ext h1 h2 h3

theorem bchProduct_two_ofHeis (g h : Heis k) :
    bchProduct 2 (ofHeis g) (ofHeis h) = ofHeis (g * h) := by
  rw [bchProduct_two]
  ext i
  · simp [ofHeis, Heis.mul_x]
  · simp [ofHeis, Heis.mul_y]
  · simp only [add_t, smul_t, lie_t, ofHeis, Heis.mul_t]
    ring

def horizontalOf (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) : (stratification k hk).layer 1 :=
  ⟨⟨p.1, p.2, 0⟩, rfl⟩

def horizontalProj (hk : 0 < k) (w : (stratification k hk).layer 1) :
    (Fin k → ℝ) × (Fin k → ℝ) :=
  ((w : HeisenbergLieAlgebra k).x, (w : HeisenbergLieAlgebra k).y)

theorem coe_horizontalOf (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ((horizontalOf hk p : (stratification k hk).layer 1) : HeisenbergLieAlgebra k) =
      ofHeis (horiz p) :=
  rfl

theorem foldl_horizontalOf (hk : 0 < k) (l : List ((Fin k → ℝ) × (Fin k → ℝ))) (g : Heis k) :
    ((l.map (horizontalOf hk)).map Subtype.val).foldl (bchProduct (stratification k hk).step)
      (ofHeis g) = ofHeis (g * pathProd l) := by
  rw [stratification_step]
  induction l generalizing g with
  | nil => simp [pathProd]
  | cons p l ih =>
    simp only [List.map_cons, List.foldl_cons, pathProd_cons]
    rw [coe_horizontalOf, bchProduct_two_ofHeis, ih, mul_assoc]

theorem sqrt_inner_horizontalOf (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Real.sqrt ((stratification k hk).inner (horizontalOf hk p) (horizontalOf hk p)) =
      horizNorm p := by
  rw [horizNorm]
  congr 1
  show ∑ i, (p.1 i * p.1 i + p.2 i * p.2 i) = _
  exact Finset.sum_congr rfl fun i _ => by ring

theorem horizontalOf_horizontalProj (hk : 0 < k) (w : (stratification k hk).layer 1) :
    horizontalOf hk (horizontalProj hk w) = w := by
  apply Subtype.ext
  exact HeisenbergLieAlgebra.ext rfl rfl (w.2 : (w : HeisenbergLieAlgebra k).t = 0).symm

theorem map_horizontalOf_horizontalProj (hk : 0 < k) (v : List ((stratification k hk).layer 1)) :
    (v.map (horizontalProj hk)).map (horizontalOf hk) = v := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun w _ => horizontalOf_horizontalProj hk w

theorem carnotCaratheodoryDist_ofHeis (hk : 0 < k) (g h : Heis k) :
    carnotCaratheodoryDist (stratification k hk) (ofHeis g) (ofHeis h) = heisDist g h := by
  unfold carnotCaratheodoryDist heisDist
  congr 1
  ext s
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvl := map_horizontalOf_horizontalProj hk v
    refine ⟨v.map (horizontalProj hk), ?_, ?_⟩
    · apply ofHeis_injective
      rw [← hvl, foldl_horizontalOf] at hv
      exact hv
    · have e : (v.map fun w => Real.sqrt ((stratification k hk).inner w w)) =
          (v.map (horizontalProj hk)).map horizNorm := by
        conv_lhs => rw [← hvl]
        rw [List.map_map]
        exact List.map_congr_left fun p _ => sqrt_inner_horizontalOf hk p
      rw [e]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨l.map (horizontalOf hk), ?_, ?_⟩
    · have h1 := foldl_horizontalOf hk l g
      rw [show pathProd l = (l.map horiz).prod from rfl, hl] at h1
      exact h1
    · rw [List.map_map]
      congr 1
      exact (List.map_congr_left fun p _ => sqrt_inner_horizontalOf hk p).symm

end HeisenbergLieAlgebra

end B0206.Optimal
