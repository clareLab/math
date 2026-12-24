module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Order.Preorder.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

@[expose] public noncomputable section

namespace B0081

open MulAction

universe u

variable (Γ : Type u) [Group Γ]

section Marks

variable (X Y : Type*) [MulAction Γ X] [MulAction Γ Y]

def marks (K : Subgroup Γ) : ℤ := Nat.card (fixedPoints K X)

variable {Γ X} in
theorem mem_fixedPoints_subgroup {K : Subgroup Γ} {x : X} :
    x ∈ fixedPoints K X ↔ ∀ g ∈ K, g • x = x := by
  rw [mem_fixedPoints]
  exact ⟨fun h g hg ↦ h ⟨g, hg⟩, fun h g ↦ h g g.2⟩

variable {X Y} in
theorem marks_congr (e : X ≃ Y) (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) :
    marks Γ X = marks Γ Y := by
  funext K
  simp only [marks]
  congr 1
  refine Nat.card_congr (e.subtypeEquiv fun x ↦ ?_)
  simp only [mem_fixedPoints_subgroup, ← he]
  exact ⟨fun h g hg ↦ by rw [h g hg], fun h g hg ↦ e.injective (h g hg)⟩

theorem marks_sum [Finite X] [Finite Y] : marks Γ (X ⊕ Y) = marks Γ X + marks Γ Y := by
  funext K
  simp only [marks, Pi.add_apply]
  have e : fixedPoints K (X ⊕ Y) ≃ fixedPoints K X ⊕ fixedPoints K Y :=
    (Equiv.subtypeSum (p := (· ∈ fixedPoints K (X ⊕ Y)))).trans (Equiv.sumCongr
      (Equiv.subtypeEquivRight fun x ↦ by
        simp only [mem_fixedPoints_subgroup, Sum.smul_inl, Sum.inl.injEq])
      (Equiv.subtypeEquivRight fun y ↦ by
        simp only [mem_fixedPoints_subgroup, Sum.smul_inr, Sum.inr.injEq]))
  rw [Nat.card_congr e, Nat.card_sum]
  push_cast
  rfl

theorem marks_prod [Finite X] [Finite Y] : marks Γ (X × Y) = marks Γ X * marks Γ Y := by
  funext K
  simp only [marks, Pi.mul_apply]
  rw [Nat.card_congr ((Equiv.subtypeEquivRight fun p ↦ ?_).trans Equiv.subtypeProdEquivProd),
    Nat.card_prod]
  · push_cast; rfl
  · show p ∈ fixedPoints K (X × Y) ↔ p.1 ∈ fixedPoints K X ∧ p.2 ∈ fixedPoints K Y
    simp only [mem_fixedPoints_subgroup, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
    exact ⟨fun h ↦ ⟨fun g hg ↦ (h g hg).1, fun g hg ↦ (h g hg).2⟩,
      fun h g hg ↦ ⟨h.1 g hg, h.2 g hg⟩⟩

theorem marks_unique [Unique X] : marks Γ X = 1 := by
  funext K
  simp only [marks, Pi.one_apply]
  rw [Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩,
    ⟨⟨default, mem_fixedPoints_subgroup.mpr fun _ _ ↦ Subsingleton.elim _ _⟩⟩⟩

theorem marks_empty [IsEmpty X] : marks Γ X = 0 := by
  funext K
  simp only [marks, Pi.zero_apply]
  have : IsEmpty (fixedPoints K X) := ⟨fun x ↦ isEmptyElim x.1⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]

theorem marks_bot : marks Γ X ⊥ = Nat.card X := by
  simp only [marks]
  congr 1
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x ↦ ?_)
  rw [mem_fixedPoints_subgroup]
  intro g hg
  rw [Subgroup.mem_bot.mp hg, one_smul]

end Marks

abbrev trivialMulAction (X : Type*) : MulAction Γ X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def burnsideRing : Subring (Subgroup Γ → ℤ) where
  carrier := {f | ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y) (_ : MulAction Γ X)
    (_ : MulAction Γ Y), f = marks Γ X - marks Γ Y}
  zero_mem' := ⟨PEmpty, PEmpty, inferInstance, inferInstance, trivialMulAction Γ PEmpty,
    trivialMulAction Γ PEmpty, (sub_self _).symm⟩
  one_mem' := ⟨PUnit, PEmpty, inferInstance, inferInstance, trivialMulAction Γ PUnit,
    trivialMulAction Γ PEmpty, by
      rw [marks_unique, marks_empty, sub_zero]⟩
  add_mem' := by
    rintro _ _ ⟨X, Y, _, _, _, _, rfl⟩ ⟨X', Y', _, _, _, _, rfl⟩
    refine ⟨X ⊕ X', Y ⊕ Y', inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [marks_sum, marks_sum]
    ring
  neg_mem' := by
    rintro _ ⟨X, Y, _, _, _, _, rfl⟩
    exact ⟨Y, X, inferInstance, inferInstance, inferInstance, inferInstance, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨X, Y, _, _, _, _, rfl⟩ ⟨X', Y', _, _, _, _, rfl⟩
    refine ⟨X × X' ⊕ Y × Y', X × Y' ⊕ Y × X', inferInstance, inferInstance, inferInstance,
      inferInstance, ?_⟩
    rw [marks_sum, marks_sum, marks_prod, marks_prod, marks_prod, marks_prod]
    ring

theorem marks_mem_burnsideRing (X : Type u) [Finite X] [MulAction Γ X] :
    marks Γ X ∈ burnsideRing Γ := by
  let : MulAction Γ PEmpty.{u + 1} := trivialMulAction Γ PEmpty
  exact ⟨X, PEmpty, Fintype.ofFinite X, inferInstance, inferInstance, inferInstance,
    by rw [marks_empty Γ PEmpty, sub_zero]⟩

section Orbits

variable {Γ}

theorem smul_eq_smul_of_stabilizer_eq {X Y : Type*} [MulAction Γ X] [MulAction Γ Y] {x : X}
    {y : Y} (h : stabilizer Γ x = stabilizer Γ y) {g g' : Γ} (hg : g • x = g' • x) :
    g • y = g' • y := by
  have : g⁻¹ * g' ∈ stabilizer Γ x := by
    rw [mem_stabilizer_iff, mul_smul, ← hg, inv_smul_smul]
  rw [h, mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at this
  exact this.symm

def orbitEquivOfStabilizerEq {X Y : Type*} [MulAction Γ X] [MulAction Γ Y] {x : X} {y : Y}
    (h : stabilizer Γ x = stabilizer Γ y) : orbit Γ x ≃ orbit Γ y where
  toFun z := ⟨(mem_orbit_iff.mp z.2).choose • y, mem_orbit _ _⟩
  invFun z := ⟨(mem_orbit_iff.mp z.2).choose • x, mem_orbit _ _⟩
  left_inv z := by
    apply Subtype.ext
    have h1 := (mem_orbit_iff.mp z.2).choose_spec
    have h2 := (mem_orbit_iff.mp (⟨(mem_orbit_iff.mp z.2).choose • y, mem_orbit _ _⟩ :
      orbit Γ y).2).choose_spec
    rw [← h1]
    exact smul_eq_smul_of_stabilizer_eq h.symm h2
  right_inv z := by
    apply Subtype.ext
    have h1 := (mem_orbit_iff.mp z.2).choose_spec
    have h2 := (mem_orbit_iff.mp (⟨(mem_orbit_iff.mp z.2).choose • x, mem_orbit _ _⟩ :
      orbit Γ x).2).choose_spec
    rw [← h1]
    exact smul_eq_smul_of_stabilizer_eq h h2

theorem orbitEquivOfStabilizerEq_smul {X Y : Type*} [MulAction Γ X] [MulAction Γ Y] {x : X}
    {y : Y} (h : stabilizer Γ x = stabilizer Γ y) (g : Γ) (z : orbit Γ x) :
    orbitEquivOfStabilizerEq h (g • z) = g • orbitEquivOfStabilizerEq h z := by
  apply Subtype.ext
  change (mem_orbit_iff.mp (g • z).2).choose • y = g • (mem_orbit_iff.mp z.2).choose • y
  rw [← mul_smul]
  apply smul_eq_smul_of_stabilizer_eq h
  rw [(mem_orbit_iff.mp (g • z).2).choose_spec, mul_smul, (mem_orbit_iff.mp z.2).choose_spec]
  rfl

instance orbitComplMulAction {X : Type*} [MulAction Γ X] (x : X) :
    MulAction Γ {z : X // z ∉ orbit Γ x} where
  smul g z := ⟨g • z.1, fun h ↦ z.2 (by
    obtain ⟨a, ha⟩ := mem_orbit_iff.mp h
    exact mem_orbit_iff.mpr ⟨g⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul]⟩)⟩
  one_smul z := Subtype.ext (one_smul Γ z.1)
  mul_smul g h z := Subtype.ext (mul_smul g h z.1)

def orbitSumComplEquiv (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γ X] (x : X) :
    orbit Γ x ⊕ {z : X // z ∉ orbit Γ x} ≃ X := by
  classical
  exact Equiv.sumCompl (· ∈ orbit Γ x)

theorem orbitSumComplEquiv_smul (Γ : Type*) [Group Γ] {X : Type*} [MulAction Γ X] (x : X)
    (g : Γ) (z : orbit Γ x ⊕ {z : X // z ∉ orbit Γ x}) :
    orbitSumComplEquiv Γ x (g • z) = g • orbitSumComplEquiv Γ x z := by
  rcases z with z | z <;> rfl

theorem exists_le_stabilizer_of_marks_pos {Z : Type*} [Finite Z] [MulAction Γ Z]
    {K : Subgroup Γ} (hK : 0 < marks Γ Z K) : ∃ z : Z, K ≤ stabilizer Γ z := by
  simp only [marks, Int.natCast_pos] at hK
  obtain ⟨⟨z, hz⟩⟩ := (Nat.card_pos_iff.mp hK).1
  exact ⟨z, fun g hg ↦ mem_fixedPoints_subgroup.mp hz g hg⟩

theorem marks_stabilizer_pos {Z : Type*} [Finite Z] [MulAction Γ Z] (z : Z) :
    0 < marks Γ Z (stabilizer Γ z) := by
  simp only [marks, Int.natCast_pos]
  exact Nat.card_pos_iff.mpr
    ⟨⟨⟨z, mem_fixedPoints_subgroup.mpr fun g hg ↦ mem_stabilizer_iff.mp hg⟩⟩, inferInstance⟩

theorem exists_equiv_of_marks_eq [Finite Γ] {X Y : Type*} [Finite X] [Finite Y]
    [MulAction Γ X] [MulAction Γ Y] (hm : marks Γ X = marks Γ Y) :
    ∃ e : X ≃ Y, ∀ (g : Γ) (x : X), e (g • x) = g • e x := by
  generalize hn : Nat.card X = n
  induction n using Nat.strong_induction_on generalizing X Y with
  | _ n ih =>
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have hY : IsEmpty Y := by
      have := congrFun hm ⊥
      rw [marks_bot, marks_bot, Nat.card_of_isEmpty] at this
      exact Finite.card_eq_zero_iff.mp (by exact_mod_cast this.symm)
    exact ⟨Equiv.equivOfIsEmpty X Y, fun _ x ↦ isEmptyElim x⟩
  have hfin : (Set.range fun z : X ↦ stabilizer Γ z).Finite := Set.finite_range _
  obtain ⟨_, ⟨x, rfl⟩, hmax⟩ := hfin.exists_maximal ⟨_, x₀, rfl⟩
  obtain ⟨y, hy⟩ := exists_le_stabilizer_of_marks_pos (Z := Y)
    (show 0 < marks Γ Y (stabilizer Γ x) by rw [← hm]; exact marks_stabilizer_pos x)
  have hxy : stabilizer Γ x = stabilizer Γ y := by
    refine le_antisymm hy ?_
    obtain ⟨x', hx'⟩ := exists_le_stabilizer_of_marks_pos (Z := X)
      (show 0 < marks Γ X (stabilizer Γ y) by rw [hm]; exact marks_stabilizer_pos y)
    exact hx'.trans (hmax ⟨x', rfl⟩ (hy.trans hx'))
  let eo := orbitEquivOfStabilizerEq hxy
  have hmo : marks Γ (orbit Γ x) = marks Γ (orbit Γ y) :=
    marks_congr Γ eo (orbitEquivOfStabilizerEq_smul hxy)
  have hmc : marks Γ {z : X // z ∉ orbit Γ x} = marks Γ {z : Y // z ∉ orbit Γ y} := by
    have h1 := marks_congr Γ (orbitSumComplEquiv Γ x) (orbitSumComplEquiv_smul Γ x)
    have h2 := marks_congr Γ (orbitSumComplEquiv Γ y) (orbitSumComplEquiv_smul Γ y)
    rw [marks_sum] at h1 h2
    rw [← hm, ← h1, hmo] at h2
    exact (add_left_cancel h2).symm
  have hcard : Nat.card {z : X // z ∉ orbit Γ x} < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (p := (· ∉ orbit Γ x)) (fun h ↦ h (mem_orbit_self x))
  obtain ⟨ec, hec⟩ := ih _ hcard hmc rfl
  refine ⟨(orbitSumComplEquiv Γ x).symm.trans ((Equiv.sumCongr eo ec).trans
    (orbitSumComplEquiv Γ y)), fun g z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (orbitSumComplEquiv Γ x).surjective z
  simp only [Equiv.trans_apply]
  rw [← orbitSumComplEquiv_smul Γ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← orbitSumComplEquiv_smul Γ]
  congr 1
  rcases w with w | w
  · exact congrArg Sum.inl (orbitEquivOfStabilizerEq_smul hxy g w)
  · exact congrArg Sum.inr (hec g w)

end Orbits

section BurnsideClass

def burnsideClass (X : Type u) [Finite X] [MulAction Γ X] : burnsideRing Γ :=
  ⟨marks Γ X, marks_mem_burnsideRing Γ X⟩

theorem coe_burnsideClass (X : Type u) [Finite X] [MulAction Γ X] :
    (burnsideClass Γ X : Subgroup Γ → ℤ) = marks Γ X := rfl

theorem burnsideClass_sum (X Y : Type u) [Finite X] [Finite Y] [MulAction Γ X] [MulAction Γ Y] :
    burnsideClass Γ (X ⊕ Y) = burnsideClass Γ X + burnsideClass Γ Y :=
  Subtype.ext (marks_sum Γ X Y)

theorem burnsideClass_prod (X Y : Type u) [Finite X] [Finite Y] [MulAction Γ X] [MulAction Γ Y] :
    burnsideClass Γ (X × Y) = burnsideClass Γ X * burnsideClass Γ Y :=
  Subtype.ext (marks_prod Γ X Y)

theorem burnsideClass_congr {X Y : Type u} [Finite X] [Finite Y] [MulAction Γ X] [MulAction Γ Y]
    (e : X ≃ Y) (he : ∀ (g : Γ) (x : X), e (g • x) = g • e x) :
    burnsideClass Γ X = burnsideClass Γ Y :=
  Subtype.ext (marks_congr Γ e he)

theorem burnsideClass_unique (X : Type u) [Unique X] [MulAction Γ X] :
    burnsideClass Γ X = 1 :=
  Subtype.ext (marks_unique Γ X)

theorem burnsideClass_empty (X : Type u) [IsEmpty X] [MulAction Γ X] :
    burnsideClass Γ X = 0 :=
  Subtype.ext (marks_empty Γ X)

theorem exists_eq_burnsideClass_sub (f : burnsideRing Γ) :
    ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y) (_ : MulAction Γ X) (_ : MulAction Γ Y),
      f = burnsideClass Γ X - burnsideClass Γ Y := by
  obtain ⟨X, Y, _, _, _, _, h⟩ := f.2
  refine ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, Subtype.ext ?_⟩
  rw [AddSubgroupClass.coe_sub, coe_burnsideClass, coe_burnsideClass]
  exact h

end BurnsideClass

end B0081
