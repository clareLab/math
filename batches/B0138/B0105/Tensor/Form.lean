module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0105

open Finset

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {α : Type*} [DecidableEq α]

def forms (S : Finset α) : Submodule F ((α → V) → F) where
  carrier := {f | (∀ u u' : α → V, (∀ i ∈ S, u i = u' i) → f u = f u') ∧
    ∀ i ∈ S, ∀ (u : α → V) (c : F) (x y : V), f (Function.update u i (c • x + y)) =
      c * f (Function.update u i x) + f (Function.update u i y)}
  add_mem' := fun {f g} hf hg => by
    refine ⟨fun u u' h => ?_, fun i hi u c x y => ?_⟩
    · simp only [Pi.add_apply, hf.1 u u' h, hg.1 u u' h]
    · simp only [Pi.add_apply, hf.2 i hi u c x y, hg.2 i hi u c x y]
      ring
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ c _ _ => by simp⟩
  smul_mem' := fun a f hf => by
    refine ⟨fun u u' h => ?_, fun i hi u c x y => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hf.1 u u' h]
    · simp only [Pi.smul_apply, smul_eq_mul, hf.2 i hi u c x y]
      ring

variable {S J J' I : Finset α} {f x y : (α → V) → F}

theorem mem_forms : f ∈ forms S ↔ (∀ u u' : α → V, (∀ i ∈ S, u i = u' i) → f u = f u') ∧
    ∀ i ∈ S, ∀ (u : α → V) (c : F) (x y : V), f (Function.update u i (c • x + y)) =
      c * f (Function.update u i x) + f (Function.update u i y) := Iff.rfl

theorem forms_apply_eq (hf : f ∈ forms S) {u u' : α → V} (h : ∀ i ∈ S, u i = u' i) :
    f u = f u' :=
  hf.1 u u' h

theorem forms_update_add (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) (a b : V) :
    f (Function.update u i (a + b)) = f (Function.update u i a) + f (Function.update u i b) := by
  have h := hf.2 i hi u 1 a b
  rwa [one_smul, one_mul] at h

theorem forms_update_zero (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) :
    f (Function.update u i 0) = 0 := by
  have h := forms_update_add hf hi u 0 0
  rw [add_zero] at h
  simpa using h

theorem forms_update_smul (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) (c : F)
    (a : V) : f (Function.update u i (c • a)) = c * f (Function.update u i a) := by
  have h := hf.2 i hi u c a 0
  rwa [add_zero, forms_update_zero hf hi, add_zero] at h

def coordinateSlice (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) : V →ₗ[F] F where
  toFun a := f (Function.update u i a)
  map_add' a b := forms_update_add hf hi u a b
  map_smul' c a := forms_update_smul hf hi u c a

theorem coordinateSlice_apply (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) (a : V) :
    coordinateSlice hf hi u a = f (Function.update u i a) := rfl

theorem forms_apply_update_self (hf : f ∈ forms S) {i : α} (hi : i ∈ S) (u : α → V) :
    coordinateSlice hf hi u (u i) = f u := by
  rw [coordinateSlice_apply, Function.update_eq_self]

theorem forms_update_of_notMem (hf : f ∈ forms S) {i : α} (hi : i ∉ S) (u : α → V) (a : V) :
    f (Function.update u i a) = f u :=
  forms_apply_eq hf fun j hj => Function.update_of_ne (fun h : j = i => hi (h ▸ hj)) _ _

theorem mem_forms_empty : f ∈ forms (∅ : Finset α) ↔ ∃ c : F, f = fun _ => c := by
  constructor
  · intro hf
    obtain ⟨u⟩ : Nonempty (α → V) := ⟨0⟩
    exact ⟨f u, funext fun u' => forms_apply_eq hf (by simp)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun _ _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem forms_empty : forms (∅ : Finset α) = (1 : Submodule F ((α → V) → F)) := by
  ext f
  rw [mem_forms_empty, Submodule.mem_one]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

theorem mul_mem_forms (hx : x ∈ forms J) (hy : y ∈ forms J') (hJ : Disjoint J J') :
    x * y ∈ forms (J ∪ J') := by
  refine ⟨fun u u' h => ?_, fun i hi u c a b => ?_⟩
  · simp only [Pi.mul_apply]
    rw [forms_apply_eq hx fun i hi' => h i (mem_union_left _ hi'),
      forms_apply_eq hy fun i hi' => h i (mem_union_right _ hi')]
  · simp only [Pi.mul_apply]
    rcases mem_union.1 hi with hiJ | hiJ'
    · have hiJ' : i ∉ J' := disjoint_left.1 hJ hiJ
      rw [hx.2 i hiJ u c a b, forms_update_of_notMem hy hiJ', forms_update_of_notMem hy hiJ',
        forms_update_of_notMem hy hiJ']
      ring
    · have hiJ : i ∉ J := disjoint_right.1 hJ hiJ'
      rw [hy.2 i hiJ' u c a b, forms_update_of_notMem hx hiJ, forms_update_of_notMem hx hiJ,
        forms_update_of_notMem hx hiJ]
      ring

theorem forms_mul_le (hJ : Disjoint J J') :
    forms (V := V) (F := F) J * forms J' ≤ forms (J ∪ J') :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_forms hx hy hJ

theorem mul_le_forms {P Q : Submodule F ((α → V) → F)} (hP : P ≤ forms J) (hQ : Q ≤ forms J')
    (hJ : Disjoint J J') : P * Q ≤ forms (J ∪ J') :=
  Submodule.mul_le.2 fun _ hp _ hq => mul_mem_forms (hP hp) (hQ hq) hJ

omit [AddCommGroup V] in
theorem piecewise_update_of_notMem {i : α} (hi : i ∉ J) (s u : α → V) (a : V) :
    J.piecewise s (Function.update u i a) = Function.update (J.piecewise s u) i a := by
  funext j
  by_cases hj : j ∈ J
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Function.update_of_ne hji,
      Finset.piecewise_eq_of_mem _ _ _ hj]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
    by_cases hji : j = i
    · subst hji
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji,
        Finset.piecewise_eq_of_notMem _ _ _ hj]

def contract (J : Finset α) (s : α → V) : ((α → V) → F) →ₐ[F] ((α → V) → F) where
  toFun f u := f (J.piecewise s u)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [AddCommGroup V] [Module F V] in
theorem contract_apply (s u : α → V) (f : (α → V) → F) :
    contract J s f u = f (J.piecewise s u) := rfl

theorem contract_mem_forms (s : α → V) (hf : f ∈ forms S) : contract J s f ∈ forms (S \ J) := by
  refine ⟨fun u u' h => ?_, fun i hi u c a b => ?_⟩
  · refine forms_apply_eq hf fun i hi => ?_
    by_cases hiJ : i ∈ J
    · rw [Finset.piecewise_eq_of_mem _ _ _ hiJ, Finset.piecewise_eq_of_mem _ _ _ hiJ]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hiJ, Finset.piecewise_eq_of_notMem _ _ _ hiJ]
      exact h i (mem_sdiff.2 ⟨hi, hiJ⟩)
  · have hiJ := (mem_sdiff.1 hi).2
    simp only [contract_apply, piecewise_update_of_notMem hiJ]
    exact hf.2 i (mem_sdiff.1 hi).1 _ c a b

theorem map_contract_le (s : α → V) {P : Submodule F ((α → V) → F)} (hP : P ≤ forms S) :
    P.map (contract J s).toLinearMap ≤ forms (S \ J) := by
  rintro _ ⟨f, hf, rfl⟩
  exact contract_mem_forms s (hP hf)

theorem contract_eq_of_subset (s : α → V) (hf : f ∈ forms S) (hS : S ⊆ J) :
    contract J s f = fun _ => f s :=
  funext fun _ => forms_apply_eq hf fun _ hi => Finset.piecewise_eq_of_mem _ _ _ (hS hi)

theorem contract_eq_self (s : α → V) (hf : f ∈ forms S) (hS : Disjoint J S) :
    contract J s f = f :=
  funext fun _ => forms_apply_eq hf fun _ hi =>
    Finset.piecewise_eq_of_notMem _ _ _ (disjoint_right.1 hS hi)

theorem map_contract_le_one (s : α → V) {P : Submodule F ((α → V) → F)} (hP : P ≤ forms S)
    (hS : S ⊆ J) : P.map (contract J s).toLinearMap ≤ 1 := by
  rintro _ ⟨f, hf, rfl⟩
  rw [Submodule.mem_one]
  exact ⟨f s, (contract_eq_of_subset s (hP hf) hS).symm⟩

theorem map_contract_eq_self (s : α → V) {P : Submodule F ((α → V) → F)} (hP : P ≤ forms S)
    (hS : Disjoint J S) : P.map (contract J s).toLinearMap = P := by
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    rwa [AlgHom.toLinearMap_apply, contract_eq_self s (hP hg) hS]
  · intro hf
    exact ⟨f, hf, contract_eq_self s (hP hf) hS⟩

theorem contract_compl_mem_forms [Fintype α] (t : α → V) (hf : f ∈ forms S) (hI : I ⊆ S) :
    (fun v => f (I.piecewise v t)) ∈ forms I := by
  have h : (fun v => f (I.piecewise v t)) = contract (univ \ I) t f := by
    funext v
    rw [contract_apply]
    congr 1
    funext i
    by_cases hi : i ∈ I
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi,
        Finset.piecewise_eq_of_notMem _ _ _ (fun h => (mem_sdiff.1 h).2 hi)]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi,
        Finset.piecewise_eq_of_mem _ _ _ (mem_sdiff.2 ⟨mem_univ _, hi⟩)]
  rw [h]
  have := contract_mem_forms (J := univ \ I) t hf
  have hset : S \ (univ \ I) = I := by
    ext i
    simp only [mem_sdiff, mem_univ, true_and, not_not]
    exact ⟨fun h => h.2, fun h => ⟨hI h, h⟩⟩
  rwa [hset] at this

def extendByZero (J : Finset α) (h : J → V) : α → V :=
  fun i => if hi : i ∈ J then h ⟨i, hi⟩ else 0

theorem extendByZero_update [DecidableEq J] (h : J → V) (i : J) (a : V) :
    extendByZero J (Function.update h i a) = Function.update (extendByZero J h) i a := by
  funext j
  by_cases hj : j ∈ J
  · by_cases hji : j = i
    · subst hji
      simp [extendByZero, hj]
    · have hne : (⟨j, hj⟩ : J) ≠ i := fun h => hji (congrArg Subtype.val h)
      rw [Function.update_of_ne hji]
      simp only [extendByZero, hj, ↓reduceDIte]
      rw [Function.update_of_ne hne]
  · have hji : j ≠ i := fun h => hj (h ▸ i.2)
    rw [Function.update_of_ne hji]
    simp only [extendByZero, hj, ↓reduceDIte]

def multilinearMapOfMemForms (hf : f ∈ forms J) : (J → V) →ₘₗ[F] F where
  toFun h := f (extendByZero J h)
  map_update_add' h i a b := by
    rw [extendByZero_update, extendByZero_update, extendByZero_update]
    exact forms_update_add hf i.2 _ a b
  map_update_smul' h i c a := by
    rw [extendByZero_update, extendByZero_update, smul_eq_mul]
    exact forms_update_smul hf i.2 _ c a

theorem multilinearMapOfMemForms_apply (hf : f ∈ forms J) (u : α → V) :
    multilinearMapOfMemForms hf (fun i => u i) = f u :=
  forms_apply_eq hf fun i hi => by simp [extendByZero, hi]

end B0105
