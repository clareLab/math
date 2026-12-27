module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Opposite

@[expose] public section

namespace B0096

open CategoryTheory

noncomputable section

section Inverse

variable {C : Type*} [Groupoid C] {X Y Z : C}

@[simp]
theorem groupoid_inv_comp_assoc (f : X ⟶ Y) (g : Y ⟶ Z) : Groupoid.inv f ≫ f ≫ g = g := by
  rw [← Category.assoc, Groupoid.inv_comp, Category.id_comp]

@[simp]
theorem groupoid_comp_inv_assoc (f : X ⟶ Y) (g : X ⟶ Z) : f ≫ Groupoid.inv f ≫ g = g := by
  rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem groupoid_inv_eq_of_comp_eq_id {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    Groupoid.inv f = g := by
  rw [← Category.comp_id (Groupoid.inv f), ← h, groupoid_inv_comp_assoc]

@[simp]
theorem groupoid_inv_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f :=
  groupoid_inv_eq_of_comp_eq_id (by
    simp only [Category.assoc, groupoid_comp_inv_assoc, Groupoid.comp_inv])

@[simp]
theorem groupoid_inv_eqToHom (h : X = Y) : Groupoid.inv (eqToHom h) = eqToHom h.symm :=
  groupoid_inv_eq_of_comp_eq_id (by simp)

end Inverse

variable {C : Type*} [Groupoid C] {P : Type*} [Group P] {D : Type*} (gen : D → P)
  (obj : P → C) (step : ∀ (p : P) (d : D), obj p ⟶ obj (p * gen d))

include step in
theorem nonempty_hom_of_surjective (hsurj : Function.Surjective (FreeGroup.lift gen)) (p : P) :
    Nonempty (obj 1 ⟶ obj p) := by
  obtain ⟨w, rfl⟩ := hsurj p
  have key : ∀ q, Nonempty (obj 1 ⟶ obj q) →
      Nonempty (obj 1 ⟶ obj (q * FreeGroup.lift gen w)) := by
    induction w using FreeGroup.induction_on with
    | one =>
      intro q hq
      rwa [map_one, mul_one]
    | of d =>
      rintro q ⟨m⟩
      rw [FreeGroup.lift_apply_of]
      exact ⟨m ≫ step q d⟩
    | inv_of d _ =>
      rintro q ⟨m⟩
      rw [map_inv, FreeGroup.lift_apply_of]
      exact ⟨m ≫ eqToHom (congrArg obj (inv_mul_cancel_right q (gen d)).symm) ≫
        Groupoid.inv (step (q * (gen d)⁻¹) d)⟩
    | mul x y hx hy =>
      intro q hq
      rw [map_mul, ← mul_assoc]
      exact hy _ (hx q hq)
  simpa using key 1 ⟨𝟙 _⟩

variable {gen obj}

theorem eqToHom_comp_groupoid_inv (r : ∀ p, obj 1 ⟶ obj p) {q q' : P} (h : q = q')
    (e : obj q = obj q') : eqToHom e ≫ Groupoid.inv (r q') = Groupoid.inv (r q) := by
  subst h
  simp

theorem exists_canonical_path (E : D → D → Prop) (hsurj : Function.Surjective (FreeGroup.lift gen))
    (hcomm : ∀ u v, E u v → gen u * gen v = gen v * gen u)
    (hker : ∀ w, FreeGroup.lift gen w = 1 → w ∈ Subgroup.normalClosure
      {ρ | ∃ u v, E u v ∧
        ρ = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹})
    (hsq : ∀ p u v, E u v → ∃ e,
      step p u ≫ step (p * gen u) v = step p v ≫ step (p * gen v) u ≫ eqToHom e) :
    ∃ c : ∀ p, obj 1 ⟶ obj p, ∀ p d, c (p * gen d) = c p ≫ step p d := by
  classical
  let r : ∀ p, obj 1 ⟶ obj p := fun p => (nonempty_hom_of_surjective gen obj step hsurj p).some
  let h : P → D → (obj 1 ⟶ obj 1) := fun p d => r p ≫ step p d ≫ Groupoid.inv (r (p * gen d))
  let σ : D → Equiv.Perm (P × (obj 1 ⟶ obj 1)) := fun d =>
    { toFun := fun x => (x.1 * gen d, x.2 ≫ h x.1 d)
      invFun := fun x => (x.1 * (gen d)⁻¹, x.2 ≫ Groupoid.inv (h (x.1 * (gen d)⁻¹) d))
      left_inv := fun x => Prod.ext (mul_inv_cancel_right _ _) (by
        simp only [mul_inv_cancel_right, Category.assoc, Groupoid.comp_inv, Category.comp_id])
      right_inv := fun x => Prod.ext (inv_mul_cancel_right _ _) (by
        simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]) }
  let ρ : FreeGroup D →* (Equiv.Perm (P × (obj 1 ⟶ obj 1)))ᵐᵒᵖ :=
    FreeGroup.lift fun d => MulOpposite.op (σ d)
  have hmul : ∀ w w' x, (ρ (w * w')).unop x = (ρ w').unop ((ρ w).unop x) := by
    intro w w' x
    rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
  have hone : ∀ x, (ρ 1).unop x = x := by
    intro x
    rw [map_one, MulOpposite.unop_one, Equiv.Perm.one_apply]
  have hof : ∀ d x, (ρ (FreeGroup.of d)).unop x = σ d x := by
    intro d x
    show (FreeGroup.lift (fun d => MulOpposite.op (σ d)) (FreeGroup.of d)).unop x = σ d x
    rw [FreeGroup.lift_apply_of]
    rfl
  have hfst : ∀ w x, ((ρ w).unop x).1 = x.1 * FreeGroup.lift gen w := by
    intro w
    induction w using FreeGroup.induction_on with
    | one => intro x; rw [hone, map_one, mul_one]
    | of d => intro x; rw [hof, FreeGroup.lift_apply_of]; rfl
    | inv_of d _ =>
      intro x
      have hx := hmul (FreeGroup.of d)⁻¹ (FreeGroup.of d) x
      rw [inv_mul_cancel, hone, hof] at hx
      have h1 := congrArg Prod.fst hx
      change x.1 = ((ρ (FreeGroup.of d)⁻¹).unop x).1 * gen d at h1
      rw [map_inv (FreeGroup.lift gen) (FreeGroup.of d), FreeGroup.lift_apply_of (f := gen), h1,
        mul_inv_cancel_right]
    | mul w w' hw hw' => intro x; rw [hmul, hw', hw, map_mul, mul_assoc]
  have hsquare : ∀ p u v, E u v → h p u ≫ h (p * gen u) v = h p v ≫ h (p * gen v) u := by
    intro p u v huv
    obtain ⟨e, he⟩ := hsq p u v huv
    simp only [h, Category.assoc, groupoid_inv_comp_assoc]
    rw [reassoc_of% he, eqToHom_comp_groupoid_inv r
      (by rw [mul_assoc, mul_assoc, hcomm u v huv]) e]
  have hrel : {ρ' | ∃ u v, E u v ∧
      ρ' = FreeGroup.of u * FreeGroup.of v * (FreeGroup.of u)⁻¹ * (FreeGroup.of v)⁻¹} ⊆
      (ρ.ker : Set (FreeGroup D)) := by
    rintro _ ⟨u, v, huv, rfl⟩
    have hc : ρ (FreeGroup.of u) * ρ (FreeGroup.of v) =
        ρ (FreeGroup.of v) * ρ (FreeGroup.of u) := by
      apply MulOpposite.unop_injective
      ext x : 1
      rw [← map_mul, ← map_mul, hmul, hmul, hof, hof, hof, hof]
      refine Prod.ext ?_ ?_
      · change x.1 * gen u * gen v = x.1 * gen v * gen u
        rw [mul_assoc, mul_assoc, hcomm u v huv]
      · change (x.2 ≫ h x.1 u) ≫ h (x.1 * gen u) v = (x.2 ≫ h x.1 v) ≫ h (x.1 * gen v) u
        exact (Category.assoc _ _ _).trans ((congrArg (fun m => x.2 ≫ m)
          (hsquare x.1 u v huv)).trans (Category.assoc _ _ _).symm)
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    rw [map_mul, map_mul, map_mul, hc, map_inv, map_inv, mul_inv_cancel_right, mul_inv_cancel]
  have htriv : ∀ w, FreeGroup.lift gen w = 1 → ∀ x, (ρ w).unop x = x := by
    intro w hw x
    have hk : ρ w = 1 :=
      MonoidHom.mem_ker.1 (Subgroup.normalClosure_le_normal hrel (hker w hw))
    rw [hk, MulOpposite.unop_one, Equiv.Perm.one_apply]
  choose w₀ hw₀ using (show ∀ p, ∃ w, FreeGroup.lift gen w = p from hsurj)
  let f : P → P × (obj 1 ⟶ obj 1) := fun p => (ρ (w₀ p)).unop (1, 𝟙 _)
  have hf1 : ∀ p, (f p).1 = p := fun p => by
    simp only [f, hfst, hw₀, one_mul]
  have hf : ∀ p d, f (p * gen d) = σ d (f p) := by
    intro p d
    have hn : FreeGroup.lift gen ((w₀ p * FreeGroup.of d)⁻¹ * w₀ (p * gen d)) = 1 := by
      rw [map_mul, map_inv, map_mul, hw₀, hw₀, FreeGroup.lift_apply_of, inv_mul_cancel]
    have hw : w₀ (p * gen d) =
        w₀ p * FreeGroup.of d * ((w₀ p * FreeGroup.of d)⁻¹ * w₀ (p * gen d)) := by
      rw [mul_inv_cancel_left]
    simp only [f]
    rw [hw, hmul, htriv _ hn, hmul, hof]
  refine ⟨fun p => (f p).2 ≫ r p, fun p d => ?_⟩
  show (f (p * gen d)).2 ≫ r (p * gen d) = ((f p).2 ≫ r p) ≫ step p d
  rw [hf]
  change ((f p).2 ≫ h (f p).1 d) ≫ r (p * gen d) = _
  rw [hf1]
  simp only [h, Category.assoc, Groupoid.inv_comp, Category.comp_id]

end

end B0096
