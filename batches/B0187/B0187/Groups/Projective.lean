module

public import B0062.Elementary.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

namespace B0187

noncomputable section

open GroupApproximation
open scoped commutatorElement

variable {R : Type*} [Ring R]

abbrev ElementaryGroup (n : ℕ) (R : Type*) [Ring R] := elementaryGroup (Fin n) R

abbrev ProjectiveElementaryGroup (R : Type*) [Ring R] :=
  ElementaryGroup 5 R ⧸ Subgroup.center (ElementaryGroup 5 R)

def projectiveMap (R : Type*) [Ring R] : ElementaryGroup 5 R →* ProjectiveElementaryGroup R :=
  QuotientGroup.mk' _

theorem commute_single_of_mem_center (x : ElementaryGroup 5 R)
    (hx : x ∈ Subgroup.center (ElementaryGroup 5 R)) (i j : Fin 5) (h : i ≠ j) (r : R) :
    Matrix.single i j r * x.val.val = x.val.val * Matrix.single i j r := by
  let y : ElementaryGroup 5 R := ⟨elementaryUnit i j h r, elementaryUnit_mem _ _ _ _⟩
  have he := congrArg (fun z : ElementaryGroup 5 R => z.val.val) (Subgroup.mem_center_iff.mp hx y)
  change (1 + Matrix.single i j r) * x.val.val = x.val.val * (1 + Matrix.single i j r) at he
  rwa [add_mul, mul_add, one_mul, mul_one, add_right_inj] at he

theorem mem_center_elementaryGroup_iff (x : ElementaryGroup 5 R) :
    x ∈ Subgroup.center (ElementaryGroup 5 R) ↔
      ∃ r ∈ Set.center R, Matrix.scalar (Fin 5) r = x.val.val := by
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single.mpr
      fun i j h => commute_single_of_mem_center x hx i j h 1
    refine ⟨r, Semigroup.mem_center_iff.mpr fun a => ?_, hr⟩
    have hh := commute_single_of_mem_center x hx 0 1 (by decide) a
    rw [← hr] at hh
    simpa using Matrix.ext_iff.mpr hh 0 1
  · rintro ⟨r, hr, he⟩
    have hc : x.val.val ∈ Set.center (Matrix (Fin 5) (Fin 5) R) := by
      rw [Matrix.center_eq_scalar_image]
      exact ⟨r, hr, he⟩
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Units.ext (Semigroup.mem_center_iff.mp hc y.val.val))

theorem projectiveMap_eq_one_iff (x : ElementaryGroup 5 R) :
    projectiveMap R x = 1 ↔ ∃ r ∈ Set.center R, Matrix.scalar (Fin 5) r = x.val.val :=
  (QuotientGroup.eq_one_iff x).trans (mem_center_elementaryGroup_iff x)

def elementaryDiagonal {G : Type*} [Group G] (f : G →* Rˣ)
    (h : ∀ g, ∃ a b : Rˣ, ⁅a, b⁆ = f g) : G →* ElementaryGroup 5 R where
  toFun g := ⟨B0062.diagUnit (Function.update 1 0 (f g)), by
    obtain ⟨a, b, he⟩ := h g
    rw [← he]
    exact B0062.diagUnit_commutator_mem 0 1 2 (by decide) (by decide) (by decide) a b⟩
  map_one' := by
    apply Subtype.ext
    change B0062.diagUnit (Function.update (1 : Fin 5 → Rˣ) 0 (f 1)) = 1
    rw [map_one, ← B0062.diagUnit_one]
    congr 1
    funext j
    simp [Function.update_apply]
  map_mul' x y := by
    apply Subtype.ext
    change B0062.diagUnit (Function.update (1 : Fin 5 → Rˣ) 0 (f (x * y))) =
      B0062.diagUnit _ * B0062.diagUnit _
    rw [map_mul, B0062.diagUnit_mul]
    congr 1
    funext j
    by_cases hj : j = 0 <;> simp [hj]

theorem projective_diagonal_injective {G : Type*} [Group G] (f : G →* Rˣ)
    (hf : Function.Injective f) (h : ∀ g, ∃ a b : Rˣ, ⁅a, b⁆ = f g) :
    Function.Injective ((projectiveMap R).comp (elementaryDiagonal f h)) := by
  refine (MonoidHom.ker_eq_bot_iff _).mp (eq_bot_iff.mpr fun g hg => ?_)
  obtain ⟨r, _, he⟩ := (projectiveMap_eq_one_iff (elementaryDiagonal f h g)).mp hg
  change Matrix.scalar (Fin 5) r = (B0062.diagUnit (Function.update 1 0 (f g))).val at he
  have hr : r = 1 := by simpa [B0062.diagUnit_val] using Matrix.ext_iff.mpr he 1 1
  have hg1 : (f g).val = 1 := by
    simpa [hr, B0062.diagUnit_val] using (Matrix.ext_iff.mpr he 0 0).symm
  exact Subgroup.mem_bot.mpr (hf (Units.ext (hg1.trans (congrArg Units.val (map_one f)).symm)))

def rootElement (r : R) : ElementaryGroup 5 R :=
  ⟨elementaryUnit 0 1 (by decide) r, elementaryUnit_mem _ _ _ _⟩

theorem projective_root_injective :
    Function.Injective (fun r : R => projectiveMap R (rootElement r)) := by
  intro a b hab
  have he : rootElement (a - b) * rootElement b = rootElement a := by
    apply Subtype.ext
    exact (elementaryUnit_mul (0 : Fin 5) 1 (by decide) (a - b) b).trans
      (by rw [sub_add_cancel]; rfl)
  have hz : projectiveMap R (rootElement (a - b)) = 1 := by
    have h := congrArg (projectiveMap R) he
    rw [map_mul, show projectiveMap R (rootElement a) = _ from hab] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  obtain ⟨c, _, hc⟩ := (projectiveMap_eq_one_iff _).mp hz
  have h := Matrix.ext_iff.mpr hc 0 1
  apply sub_eq_zero.mp
  simpa [rootElement, elementaryUnit, Matrix.one_apply] using h.symm

theorem infinite_projectiveElementaryGroup [Infinite R] : Infinite (ProjectiveElementaryGroup R) :=
  Infinite.of_injective _ projective_root_injective

end

end B0187
