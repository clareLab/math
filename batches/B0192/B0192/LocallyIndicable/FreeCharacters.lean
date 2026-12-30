module

public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0192

universe u

def IsResiduallyFree (G : Type u) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (ι : Type u) (f : G →* FreeGroup ι), f g ≠ 1

variable {G H : Type u} [Group G] [Group H]

theorem IsResiduallyFree.of_injective (hg : IsResiduallyFree G) (f : H →* G)
    (hi : Function.Injective f) : IsResiduallyFree H := by
  intro x hx
  obtain ⟨ι, p, hp⟩ := hg (f x) ((map_ne_one_iff f hi).mpr hx)
  exact ⟨ι, p.comp f, hp⟩

theorem IsResiduallyFree.exists_character (hg : IsResiduallyFree G) [Nontrivial G] :
    ∃ χ : G →* Multiplicative ℚ, ∃ x, χ x ≠ 1 := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨ι, f, hf⟩ := hg x hx
  have hn : Nonempty (IsFreeGroup.Generators f.range) := by
    by_contra! h
    have hh : MonoidHom.id f.range = 1 :=
      IsFreeGroup.ext_hom fun i => isEmptyElim i
    exact hf (congrArg Subtype.val (DFunLike.congr_fun hh (f.rangeRestrict x)))
  obtain ⟨i⟩ := hn
  let p := IsFreeGroup.lift fun _ : IsFreeGroup.Generators f.range => Multiplicative.ofAdd (1 : ℚ)
  obtain ⟨a, ha⟩ := f.rangeRestrict_surjective (IsFreeGroup.of i)
  exact ⟨p.comp f.rangeRestrict, a, by simp [p, ha]⟩

theorem exists_character_vanishing_on_cyclic [IsFreeGroup G]
    (x y : G) (h : x * y ≠ y * x) (g : G) :
    ∃ χ : G →* Multiplicative ℚ, χ g = 1 ∧ ∃ a, χ a ≠ 1 := by
  classical
  let J := IsFreeGroup.Generators G
  have hn : Nontrivial J := by
    by_contra! hs
    let _ := (IsFreeGroup.mulEquiv G).isCyclic.mp inferInstance
    let _ := IsCyclic.commGroup (α := G)
    exact h (mul_comm x y)
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  let p (k : J) := IsFreeGroup.lift fun l : J =>
    Multiplicative.ofAdd (if l = k then (1 : ℚ) else 0)
  by_cases hg : p i g = 1
  · exact ⟨p i, hg, IsFreeGroup.of i, by simp [p]⟩
  let r (a : G) := (p i g).toAdd * (p j a).toAdd - (p j g).toAdd * (p i a).toAdd
  have hr (a b : G) : r (a * b) = r a + r b := by
    simp only [r, map_mul, toAdd_mul]
    ring
  let χ : G →* Multiplicative ℚ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (r a))
    (fun a b => by rw [hr, ofAdd_add])
  refine ⟨χ, ofAdd_eq_one.mpr (sub_eq_zero.mpr (mul_comm _ _)), IsFreeGroup.of j, ?_⟩
  change Multiplicative.ofAdd (r (IsFreeGroup.of j)) ≠ 1
  have hi : (p i g).toAdd ≠ 0 := fun h' => hg (Multiplicative.toAdd.injective h')
  simpa [r, p, hij.symm] using hi

theorem exists_character_vanishing_on_abelian [IsFreeGroup G]
    (x y : G) (h : x * y ≠ y * x) (A : Subgroup G) (ha : ∀ a b : A, a * b = b * a) :
    ∃ χ : G →* Multiplicative ℚ, (∀ a : A, χ a = 1) ∧ ∃ a, χ a ≠ 1 := by
  classical
  have hs : Subsingleton (IsFreeGroup.Generators A) := by
    constructor
    intro i j
    by_contra hij
    let f := IsFreeGroup.lift fun k : IsFreeGroup.Generators A => if k = i then x else y
    have he := congrArg f (ha (IsFreeGroup.of i) (IsFreeGroup.of j))
    exact h (by simpa [f, Ne.symm hij] using he)
  let _ := (IsFreeGroup.mulEquiv A).isCyclic.mp inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := A)
  obtain ⟨χ, hχ, hn⟩ := exists_character_vanishing_on_cyclic x y h g.val
  refine ⟨χ, fun a => ?_, hn⟩
  obtain ⟨n, rfl⟩ := hg a
  rw [Subgroup.coe_zpow, map_zpow, hχ, one_zpow]

theorem IsResiduallyFree.vanishing_character (hg : IsResiduallyFree G)
    (hn : ¬ ∀ x y : G, x * y = y * x) (A : Subgroup G) (ha : ∀ a b : A, a * b = b * a) :
    ∃ χ : G →* Multiplicative ℚ, (∀ a : A, χ a = 1) ∧ ∃ a, χ a ≠ 1 := by
  push Not at hn
  obtain ⟨x, y, h⟩ := hn
  obtain ⟨ι, f, hf⟩ := hg _ (div_ne_one.mpr h)
  let p := f.rangeRestrict
  have hp : p x * p y ≠ p y * p x := by
    intro he
    apply hf
    rw [map_div, map_mul, map_mul, div_eq_one]
    exact congrArg Subtype.val he
  have hc : ∀ a b : A.map p, a * b = b * a := by
    rintro ⟨_, a, ha', rfl⟩ ⟨_, b, hb', rfl⟩
    exact Subtype.ext (by
      change p a * p b = p b * p a
      rw [← map_mul, ← map_mul]
      exact congrArg p (congrArg Subtype.val (ha ⟨a, ha'⟩ ⟨b, hb'⟩)))
  obtain ⟨χ, hχ, a, ha'⟩ := exists_character_vanishing_on_abelian _ _ hp _ hc
  obtain ⟨z, rfl⟩ := f.rangeRestrict_surjective a
  exact ⟨χ.comp p, fun g => hχ ⟨_, g.val, g.2, rfl⟩, z, ha'⟩

end B0192
