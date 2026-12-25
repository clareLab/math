module

public import B0127.Groups.MachineFiltration
public import B0127.Groups.Folner
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace B0127.Groups

open Machines Function

variable {K : ℕ} {P : Program}

local notation "End" => Module.End (ZMod 2) (ModelSpace K P)

def ShiftInvariant (p : ConfigPoint K P → Prop) : Prop := ∀ c ω, p (shift c ω) ↔ p ω

theorem shiftInvariant_unfixed (d : Fin K) : ShiftInvariant (P := P) (Unfixed d) :=
  fun _ _ => by simp only [Unfixed, fixedSet_shift]

theorem shiftInvariant_isWord : ShiftInvariant (K := K) (P := P) IsWord :=
  fun _ _ => by simp only [IsWord, isLeft_shift]

theorem blockOp_commute_of_shiftInvariant {p : ConfigPoint K P → Prop} (hp : ShiftInvariant p)
    (c : Fin K) (A B : Matrix (Fin 3) (Fin 3) (ZMod 2)) :
    Commute (blockOp (P := P) c A B) (supportProj p) :=
  blockOp_commute_supportProj c A B (supportProj_commute_pointAction fun ω => hp c ω)

theorem genBlock_commute_of_shiftInvariant {p : ConfigPoint K P → Prop} (hp : ShiftInvariant p)
    (c : Fin K) : Commute (genBlock (P := P) c) (supportProj p) :=
  blockOp_commute_of_shiftInvariant hp c _ _

theorem genBlock_add_one_commute {p : ConfigPoint K P → Prop} (hp : ShiftInvariant p)
    (c : Fin K) : Commute (genBlock (P := P) c + 1) (supportProj p) :=
  (genBlock_commute_of_shiftInvariant hp c).add_left (Commute.one_left _)

theorem genBlock_commute (c d : Fin K) : Commute (genBlock (P := P) c) (genBlock d) := by
  by_cases h : c = d
  · subst h
    exact Commute.refl _
  · exact blockOp_comm_of_ne h _ _ _ _

noncomputable def unitOfPiece (p : ConfigPoint K P → Prop) {X Y : End}
    (hX : Commute X (supportProj p)) (hY : Commute Y (supportProj p))
    (hXY : X * Y = 1) (hYX : Y * X = 1) : Endˣ where
  val := piecewiseOp p X
  inv := piecewiseOp p Y
  val_inv := by rw [piecewiseOp_mul hX, hXY, piecewiseOp_one]
  inv_val := by rw [piecewiseOp_mul hY, hYX, piecewiseOp_one]

noncomputable def genUnit (p : ConfigPoint K P → Prop) (hp : ShiftInvariant p) (c : Fin K)
    (primed : Bool) : Endˣ :=
  if primed then
    unitOfPiece p (genBlock_add_one_commute hp c)
      (blockOp_commute_of_shiftInvariant hp c _ _) (genBlock'_mul_inv c) (genBlockInv'_mul c)
  else
    unitOfPiece p (genBlock_commute_of_shiftInvariant hp c)
      (blockOp_commute_of_shiftInvariant hp c _ _) (genBlock_mul_inv c) (genBlockInv_mul c)

noncomputable def genVal (c : Fin K) (primed : Bool) : End :=
  if primed then genBlock (P := P) c + 1 else genBlock c

theorem genUnit_val (p : ConfigPoint K P → Prop) (hp : ShiftInvariant p) (c : Fin K)
    (primed : Bool) : (genUnit p hp c primed : End) = piecewiseOp p (genVal c primed) := by
  cases primed <;> rfl

theorem genUnit_inv_val (p : ConfigPoint K P → Prop) (hp : ShiftInvariant p) (c : Fin K)
    (primed : Bool) : ((genUnit p hp c primed)⁻¹ : Endˣ).val =
      piecewiseOp p (if primed then genBlockInv' c else genBlockInv c) := by
  cases primed <;> rfl

theorem genVal_commute_supportProj {p : ConfigPoint K P → Prop} (hp : ShiftInvariant p)
    (c : Fin K) (primed : Bool) : Commute (genVal (P := P) c primed) (supportProj p) := by
  cases primed
  · exact genBlock_commute_of_shiftInvariant hp c
  · exact genBlock_add_one_commute hp c

theorem genVal_commute (c d : Fin K) (s t : Bool) :
    Commute (genVal (P := P) c s) (genVal d t) := by
  have h := genBlock_commute (P := P) c d
  cases s <;> cases t
  · exact h
  · exact h.add_right (Commute.one_right _)
  · exact h.add_left (Commute.one_left _)
  · exact (h.add_right (Commute.one_right _)).add_left (Commute.one_left _)

theorem genUnit_commute {p q : ConfigPoint K P → Prop} (hp : ShiftInvariant p)
    (hq : ShiftInvariant q) (c d : Fin K) (s t : Bool) :
    genUnit p hp c s * genUnit q hq d t = genUnit q hq d t * genUnit p hp c s := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, genUnit_val, genUnit_val]
  exact (piecewiseOp_commute (genVal_commute c d s t) (genVal_commute_supportProj hq c s)
    (genVal_commute_supportProj hp d t)).eq

noncomputable def h2Unit : (Fin K ⊕ Fin K) × Bool → Endˣ
  | (.inl c, s) => genUnit (P := P) (Unfixed c) (shiftInvariant_unfixed c) c s
  | (.inr c, s) => genUnit (P := P) IsWord shiftInvariant_isWord c s

theorem h2Unit_commute (x y : (Fin K ⊕ Fin K) × Bool) :
    h2Unit (P := P) x * h2Unit y = h2Unit y * h2Unit x := by
  obtain ⟨c | c, s⟩ := x <;> obtain ⟨d | d, t⟩ := y
  · exact genUnit_commute (shiftInvariant_unfixed c) (shiftInvariant_unfixed d) c d s t
  · exact genUnit_commute (shiftInvariant_unfixed c) shiftInvariant_isWord c d s t
  · exact genUnit_commute shiftInvariant_isWord (shiftInvariant_unfixed d) c d s t
  · exact genUnit_commute shiftInvariant_isWord shiftInvariant_isWord c d s t

theorem exists_genUnit (x : (Fin K ⊕ Fin K) × Bool) :
    ∃ (p : ConfigPoint K P → Prop) (hp : ShiftInvariant p) (c : Fin K) (s : Bool),
      h2Unit (P := P) x = genUnit p hp c s := by
  obtain ⟨c | c, s⟩ := x
  · exact ⟨_, shiftInvariant_unfixed c, c, s, rfl⟩
  · exact ⟨_, shiftInvariant_isWord, c, s, rfl⟩

theorem fixOp_mul_self (c : Fin K) : fixOp (P := P) c * fixOp c = 0 := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases h : c ∉ fixedSet i.2
  · rw [fixOp_basisVec, ite_eq_left h, fixOp_basisVec, ite_eq_right]
    simp [fixedSet_fix]
  · rw [fixOp_basisVec, ite_eq_right h, map_zero]

theorem classOp_mul_self : classOp (K := K) (P := P) * classOp = 0 := by
  refine endo_ext fun i => ?_
  rw [mul_apply_eq_comp, LinearMap.zero_apply]
  by_cases h : i.2.isLeft = true
  · rw [classOp_basisVec, ite_eq_left h, classOp_basisVec, ite_eq_right]
    simp [isLeft_toClass]
  · rw [classOp_basisVec, ite_eq_right h, map_zero]

theorem one_add_mul_self {E : End} (h : E * E = 0) : (1 + E) * (1 + E) = 1 := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, h, add_zero, add_assoc,
    endo_add_self, add_zero]

noncomputable def involutionUnit (E : End) (h : E * E = 0) : Endˣ :=
  ⟨1 + E, 1 + E, one_add_mul_self h, one_add_mul_self h⟩

noncomputable def fixOpFor : Option (Fin K) → End
  | none => classOp (K := K) (P := P)
  | some c => fixOp c

theorem fixOpFor_mul_self (μ : Option (Fin K)) : fixOpFor (P := P) μ * fixOpFor μ = 0 := by
  cases μ with
  | none => exact classOp_mul_self
  | some c => exact fixOp_mul_self c

noncomputable def fixUnit (μ : Option (Fin K)) : Endˣ :=
  involutionUnit (fixOpFor (P := P) μ) (fixOpFor_mul_self μ)

theorem fixOpFor_mem_part (μ : Option (Fin K)) :
    fixOpFor (P := P) μ ∈ (modelFiltration (K := K) (P := P)).part 1 := by
  cases μ with
  | none => exact classOp_mem_part
  | some c => exact fixOp_mem_part c

theorem preservesHalted_fixOpFor (μ : Option (Fin K)) :
    PreservesHalted (fixOpFor (P := P) μ) := by
  cases μ with
  | none => exact preservesHalted_classOp
  | some c => exact preservesHalted_fixOp c

noncomputable def generatorSet : Set (Module.End (ZMod 2) (ModelSpace K P))ˣ :=
  Set.range (h2Unit (P := P))

noncomputable def diagonalGroup : Subgroup (Module.End (ZMod 2) (ModelSpace K P))ˣ :=
  Subgroup.closure (generatorSet (K := K) (P := P))

theorem generatorSet_mem_part {u : Endˣ} (hu : u ∈ generatorSet (K := K) (P := P)) :
    (u : End) ∈ (modelFiltration (K := K) (P := P)).part 0 ∧
      ((u⁻¹ : Endˣ) : End) ∈ (modelFiltration (K := K) (P := P)).part 0 := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨p, hp, c, s, e⟩ := exists_genUnit (P := P) x
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [genUnit_val]
    refine piecewiseOp_mem_part _ ?_
    cases s
    · exact blockOp_mem_part c _ _
    · exact add_mem (blockOp_mem_part c _ _) (modelFiltration (K := K) (P := P)).one_mem
  · rw [genUnit_inv_val]
    refine piecewiseOp_mem_part _ ?_
    cases s
    · exact blockOp_mem_part c _ _
    · exact blockOp_mem_part c _ _

def levelPreserving : Subgroup (Module.End (ZMod 2) (ModelSpace K P))ˣ where
  carrier := {u | (u : End) ∈ (modelFiltration (K := K) (P := P)).part 0 ∧
    ((u⁻¹ : Endˣ) : End) ∈ (modelFiltration (K := K) (P := P)).part 0}
  one_mem' := ⟨(modelFiltration (K := K) (P := P)).one_mem,
    (modelFiltration (K := K) (P := P)).one_mem⟩
  mul_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      simpa using (modelFiltration (K := K) (P := P)).mul_mem hu.1 hv.1
    · rw [mul_inv_rev, Units.val_mul]
      simpa using (modelFiltration (K := K) (P := P)).mul_mem hv.2 hu.2
  inv_mem' {u} hu := ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

theorem diagonalGroup_le : diagonalGroup (K := K) (P := P) ≤ levelPreserving :=
  (Subgroup.closure_le _).mpr fun _ hu => generatorSet_mem_part hu

theorem diagonalGroup_mem_part (d : Endˣ) (hd : d ∈ diagonalGroup (K := K) (P := P)) :
    (d : End) ∈ (modelFiltration (K := K) (P := P)).part 0 ∧
      ((d⁻¹ : Endˣ) : End) ∈ (modelFiltration (K := K) (P := P)).part 0 :=
  diagonalGroup_le hd

theorem diagonalGroup_comm (d : Endˣ) (hd : d ∈ diagonalGroup (K := K) (P := P)) (e : Endˣ)
    (he : e ∈ diagonalGroup (K := K) (P := P)) : d * e = e * d := by
  have h₁ : ∀ s ∈ generatorSet (K := K) (P := P),
      diagonalGroup (K := K) (P := P) ≤ Subgroup.centralizer {s} := by
    intro s hs
    refine (Subgroup.closure_le _).mpr fun t ht => ?_
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact h2Unit_commute x y
  have h₂ : diagonalGroup (K := K) (P := P) ≤ Subgroup.centralizer {d} := by
    refine (Subgroup.closure_le _).mpr fun s hs => ?_
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    have k := Subgroup.mem_centralizer_iff.mp (h₁ s hs hd) s (Set.mem_singleton s)
    exact k.symm
  exact Subgroup.mem_centralizer_iff.mp (h₂ he) d (Set.mem_singleton d)

noncomputable def diagonalPartGroup : Subgroup (Module.End (ZMod 2) (ModelSpace K P))ˣ :=
  (modelFiltration (K := K) (P := P)).diagonalPart diagonalGroup diagonalGroup_mem_part

def haltedStabilizer : Subgroup (Module.End (ZMod 2) (ModelSpace K P))ˣ where
  carrier := {u | PreservesHalted (u : End) ∧ PreservesHalted ((u⁻¹ : Endˣ) : End)}
  one_mem' := ⟨preservesHalted_one, preservesHalted_one⟩
  mul_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]
      exact hu.1.mul hv.1
    · rw [mul_inv_rev, Units.val_mul]
      exact hv.2.mul hu.2
  inv_mem' {u} hu := ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

noncomputable def operatorGroup : Subgroup (Module.End (ZMod 2) (ModelSpace K P))ˣ :=
  haltedStabilizer (K := K) (P := P) ⊓ diagonalPartGroup

instance isSolvable_operatorGroup : Group.IsSolvable (operatorGroup (K := K) (P := P)) := by
  have : Group.IsSolvable (diagonalPartGroup (K := K) (P := P)) :=
    (modelFiltration (K := K) (P := P)).isSolvable_diagonalPart _ _ diagonalGroup_comm
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective inf_le_right)

theorem h2Unit_mem (x : (Fin K ⊕ Fin K) × Bool) : h2Unit (P := P) x ∈ operatorGroup := by
  refine ⟨⟨?_, ?_⟩, ⟨h2Unit x, Subgroup.subset_closure ⟨x, rfl⟩, by simp, by simp⟩⟩
  · obtain ⟨p, hp, c, s, e⟩ := exists_genUnit (P := P) x
    rw [e, genUnit_val]
    refine preservesHalted_piecewiseOp _ ?_
    cases s
    · exact preservesHalted_blockOp c _ _
    · exact (preservesHalted_blockOp c _ _).add preservesHalted_one
  · obtain ⟨p, hp, c, s, e⟩ := exists_genUnit (P := P) x
    rw [e, genUnit_inv_val]
    refine preservesHalted_piecewiseOp _ ?_
    cases s
    · exact preservesHalted_blockOp c _ _
    · exact preservesHalted_blockOp c _ _

theorem fixUnit_mem (μ : Option (Fin K)) : fixUnit (P := P) μ ∈ operatorGroup := by
  have hp := preservesHalted_one.add (preservesHalted_fixOpFor (P := P) μ)
  have hE : (1 + fixOpFor (P := P) μ) - 1 ∈ (modelFiltration (K := K) (P := P)).part 1 := by
    have k : (1 + fixOpFor (P := P) μ) - 1 = fixOpFor μ := add_sub_cancel_left (1 : End) _
    rw [k]
    exact fixOpFor_mem_part μ
  refine ⟨⟨hp, hp⟩, ⟨1, Subgroup.one_mem _, ?_, ?_⟩⟩
  · show (1 + fixOpFor μ) - 1 ∈ _
    exact hE
  · show (1 + fixOpFor μ) - 1 ∈ _
    exact hE

abbrev ModelQuotient (K : ℕ) (P : Program) : Type :=
  ModelSpace K P ⧸ haltedSpace (K := K) (P := P)

theorem preservesHalted_of_mem {u : Endˣ} (hu : u ∈ operatorGroup (K := K) (P := P)) :
    PreservesHalted (u : End) :=
  (Subgroup.mem_inf.mp hu).1.1

theorem preservesHalted_inv_of_mem {u : Endˣ} (hu : u ∈ operatorGroup (K := K) (P := P)) :
    PreservesHalted ((u⁻¹ : Endˣ) : End) :=
  (Subgroup.mem_inf.mp hu).1.2

noncomputable def quotientMap (f : End) (hf : PreservesHalted f) :
    ModelQuotient K P →ₗ[ZMod 2] ModelQuotient K P :=
  (haltedSpace (K := K) (P := P)).mapQ haltedSpace f fun v hv => hf v hv

theorem quotientMap_mk (f : End) (hf : PreservesHalted f) (v : ModelSpace K P) :
    quotientMap f hf (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v) := rfl

noncomputable def quotientMulEquiv (u : operatorGroup (K := K) (P := P)) :
    MulAut (Multiplicative (ModelQuotient K P)) where
  toFun x := Multiplicative.ofAdd
    (quotientMap ((u : Endˣ) : End) (preservesHalted_of_mem u.2) (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd
    (quotientMap ((u⁻¹ : Endˣ) : End) (preservesHalted_inv_of_mem u.2) (Multiplicative.toAdd x))
  left_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Multiplicative.ofAdd (Submodule.Quotient.mk
          (((u⁻¹ : Endˣ) : End) (((u : Endˣ) : End) v))) =
        Multiplicative.ofAdd (Submodule.Quotient.mk v)
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      show Multiplicative.ofAdd (Submodule.Quotient.mk
          (((u : Endˣ) : End) (((u⁻¹ : Endˣ) : End) v))) =
        Multiplicative.ofAdd (Submodule.Quotient.mk v)
      rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  map_mul' x y := by
    show Multiplicative.ofAdd (quotientMap _ _ (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      _
    rw [map_add]
    rfl

theorem quotientMulEquiv_ofAdd_mk (u : operatorGroup (K := K) (P := P)) (v : ModelSpace K P) :
    quotientMulEquiv u (Multiplicative.ofAdd (Submodule.Quotient.mk v)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk (((u : Endˣ) : End) v)) := by
  show Multiplicative.ofAdd (quotientMap ((u : Endˣ) : End) (preservesHalted_of_mem u.2)
    (Multiplicative.toAdd
    (Multiplicative.ofAdd (Submodule.Quotient.mk v)))) = _
  rw [toAdd_ofAdd, quotientMap_mk]

noncomputable def modelAction :
    operatorGroup (K := K) (P := P) →* MulAut (Multiplicative (ModelQuotient K P)) where
  toFun := quotientMulEquiv
  map_one' := by
    refine MulEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, Multiplicative.ofAdd y = x := ⟨_, ofAdd_toAdd x⟩
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      rw [quotientMulEquiv_ofAdd_mk, MulAut.one_apply, OneMemClass.coe_one, Units.val_one,
        one_apply_eq_self]
  map_mul' u w := by
    refine MulEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, Multiplicative.ofAdd y = x := ⟨_, ofAdd_toAdd x⟩
    induction y using Submodule.Quotient.induction_on with
    | H v =>
      rw [MulAut.mul_apply, quotientMulEquiv_ofAdd_mk, quotientMulEquiv_ofAdd_mk,
        quotientMulEquiv_ofAdd_mk, Subgroup.coe_mul, Units.val_mul, mul_apply_eq_comp]

abbrev ModelGroup (K : ℕ) (P : Program) : Type :=
  Multiplicative (ModelQuotient K P) ⋊[modelAction (K := K) (P := P)]
    operatorGroup (K := K) (P := P)

noncomputable def vecElt (v : ModelSpace K P) : ModelGroup K P :=
  SemidirectProduct.inl (Multiplicative.ofAdd (Submodule.Quotient.mk v))

theorem vecElt_add (v w : ModelSpace K P) : vecElt (v + w) = vecElt v * vecElt w := by
  rw [vecElt, vecElt, vecElt, ← map_mul, ← ofAdd_add, Submodule.Quotient.mk_add]

theorem vecElt_zero : vecElt (0 : ModelSpace K P) = 1 := by
  rw [vecElt, Submodule.Quotient.mk_zero, ofAdd_zero, map_one]

theorem vecElt_eq_one_iff (v : ModelSpace K P) : vecElt v = 1 ↔ v ∈ haltedSpace := by
  rw [vecElt, ← map_one SemidirectProduct.inl, SemidirectProduct.inl_inj, ← ofAdd_zero,
    EmbeddingLike.apply_eq_iff_eq, Submodule.Quotient.mk_eq_zero]

theorem vecElt_mul_self (v : ModelSpace K P) : vecElt v * vecElt v = 1 := by
  rw [← vecElt_add, vec_add_self, vecElt_zero]

theorem vecElt_commute (v w : ModelSpace K P) : Commute (vecElt v) (vecElt w) := by
  show _ * _ = _ * _
  rw [← vecElt_add, ← vecElt_add, add_comm]

theorem conj_inr_vecElt (u : operatorGroup (K := K) (P := P)) (v : ModelSpace K P) :
    MulAut.conj (SemidirectProduct.inr u : ModelGroup K P) (vecElt v) =
      vecElt (((u : Endˣ) : End) v) := by
  rw [MulAut.conj_apply, vecElt, ← map_inv, ← SemidirectProduct.inl_aut]
  rfl

theorem conj_inv_inr_vecElt (u : operatorGroup (K := K) (P := P)) (v : ModelSpace K P) :
    (MulAut.conj (SemidirectProduct.inr u : ModelGroup K P))⁻¹ (vecElt v) =
      vecElt ((((u⁻¹ : operatorGroup (K := K) (P := P)) : Endˣ) : End) v) := by
  rw [← map_inv, ← map_inv, conj_inr_vecElt]

instance isSolvable_modelGroup : Group.IsSolvable (ModelGroup K P) := by
  have : Group.IsSolvable (Multiplicative (ModelQuotient K P)) := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    (SemidirectProduct.range_inl_eq_ker_rightHom).ge

theorem folnerCondition_modelGroup : FolnerCondition (ModelGroup K P) :=
  FolnerCondition.of_isSolvable

end B0127.Groups
