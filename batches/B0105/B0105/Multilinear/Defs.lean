module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0105

open Finset Function

variable {ι V H H' : Type*}

def DependsOn (I : Finset ι) (f : (ι → V) → H) : Prop :=
  ∀ x y : ι → V, (∀ i ∈ I, x i = y i) → f x = f y

theorem DependsOn.mono {I J : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f) (hIJ : I ⊆ J) :
    DependsOn J f := fun x y h => hf x y fun i hi => h i (hIJ hi)

theorem DependsOn.const_of_empty {f : (ι → V) → H} (hf : DependsOn ∅ f) (x y : ι → V) :
    f x = f y :=
  hf x y fun i hi => absurd hi (notMem_empty i)

theorem dependsOn_const (I : Finset ι) (a : H) : DependsOn I (fun _ : ι → V => a) :=
  fun _ _ _ => rfl

theorem DependsOn.comp {I : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f) (g : H → H') :
    DependsOn I (fun x => g (f x)) := fun x y h => congrArg g (hf x y h)

theorem DependsOn.fun₂ {I : Finset ι} {f : (ι → V) → H} {g : (ι → V) → H'} {W : Type*}
    (hf : DependsOn I f) (hg : DependsOn I g) (k : H → H' → W) :
    DependsOn I (fun x => k (f x) (g x)) := fun x y h => by
  dsimp only
  rw [hf x y h, hg x y h]

theorem DependsOn.sum {α : Type*} [AddCommMonoid H] (s : Finset α) {I : Finset ι}
    {f : α → (ι → V) → H} (hf : ∀ a ∈ s, DependsOn I (f a)) :
    DependsOn I (fun x => ∑ a ∈ s, f a x) := fun x y h =>
  sum_congr rfl fun a ha => hf a ha x y h

variable [DecidableEq ι]

def IsMultiaffine (K : Type*) [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid H]
    [Module K H] (I : Finset ι) (f : (ι → V) → H) : Prop :=
  DependsOn I f ∧ ∀ c ∈ I, ∀ x, ∃ φ : V →ₗ[K] H, ∀ t, f (update x c t) = f (update x c 0) + φ t

def IsMultilinear (K : Type*) [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid H]
    [Module K H] (I : Finset ι) (f : (ι → V) → H) : Prop :=
  DependsOn I f ∧ ∀ c ∈ I, ∀ x, ∃ φ : V →ₗ[K] H, ∀ t, f (update x c t) = φ t

theorem DependsOn.update_of_notMem {I : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f)
    {c : ι} (hc : c ∉ I) (x : ι → V) (t : V) : f (update x c t) = f x :=
  hf _ _ fun i hi => update_of_ne (fun h : i = c => hc (h ▸ hi)) _ _

theorem DependsOn.piecewise {I J : Finset ι} {f : (ι → V) → H} (hf : DependsOn I f)
    (y : ι → V) : DependsOn (I \ J) (fun x => f (J.piecewise y x)) := fun x x' h =>
  hf _ _ fun i hi => by
    by_cases hj : i ∈ J
    · simp [piecewise_eq_of_mem _ _ _ hj]
    · rw [piecewise_eq_of_notMem _ _ _ hj, piecewise_eq_of_notMem _ _ _ hj]
      exact h i (mem_sdiff.2 ⟨hi, hj⟩)

theorem piecewise_update_right_of_mem {J : Finset ι} {c : ι} (hc : c ∈ J) (y x : ι → V) (t : V) :
    J.piecewise y (update x c t) = J.piecewise y x := by
  ext i
  by_cases hi : i ∈ J
  · simp [piecewise_eq_of_mem _ _ _ hi]
  · rw [piecewise_eq_of_notMem _ _ _ hi, piecewise_eq_of_notMem _ _ _ hi,
      update_of_ne (fun h : i = c => hi (h ▸ hc))]

theorem piecewise_update_right_of_notMem {J : Finset ι} {c : ι} (hc : c ∉ J) (y x : ι → V) (t : V) :
    J.piecewise y (update x c t) = update (J.piecewise y x) c t := by
  ext i
  by_cases hi : i = c
  · subst hi
    rw [piecewise_eq_of_notMem _ _ _ hc, update_self, update_self]
  · rw [update_of_ne hi]
    by_cases hj : i ∈ J
    · simp [piecewise_eq_of_mem _ _ _ hj]
    · rw [piecewise_eq_of_notMem _ _ _ hj, piecewise_eq_of_notMem _ _ _ hj, update_of_ne hi]

section Module

variable {K : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H']

theorem IsMultilinear.isMultiaffine {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) : IsMultiaffine K I f := by
  refine ⟨hf.1, fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  exact ⟨φ, fun t => by rw [hφ t, hφ 0, map_zero, zero_add]⟩

theorem IsMultilinear.update_zero {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) {c : ι} (hc : c ∈ I) (x : ι → V) : f (update x c 0) = 0 := by
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  rw [hφ, map_zero]

theorem IsMultilinear.eq_zero_of_eq_zero {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) {c : ι} (hc : c ∈ I) {x : ι → V} (hx : x c = 0) : f x = 0 := by
  have h := hf.update_zero hc x
  rwa [← hx, update_eq_self] at h

theorem IsMultilinear.update_add {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) {c : ι} (hc : c ∈ I) (x : ι → V) (a b : V) :
    f (update x c (a + b)) = f (update x c a) + f (update x c b) := by
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  rw [hφ, hφ, hφ, map_add]

theorem IsMultilinear.update_smul {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) {c : ι} (hc : c ∈ I) (x : ι → V) (a : K) (b : V) :
    f (update x c (a • b)) = a • f (update x c b) := by
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  rw [hφ, hφ, map_smul]

theorem IsMultiaffine.update_add {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultiaffine K I f) {c : ι} (hc : c ∈ I) (x : ι → V) (a b : V) :
    f (update x c (a + b)) + f (update x c 0) = f (update x c a) + f (update x c b) := by
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  rw [hφ (a + b), hφ a, hφ b, map_add]
  abel

theorem isMultilinear_zero (I : Finset ι) : IsMultilinear K I (fun _ : ι → V => (0 : H)) :=
  ⟨dependsOn_const I 0, fun _ _ _ => ⟨0, fun _ => rfl⟩⟩

theorem isMultiaffine_const (I : Finset ι) (a : H) :
    IsMultiaffine K I (fun _ : ι → V => a) :=
  ⟨dependsOn_const I a, fun _ _ _ => ⟨0, fun _ => by simp⟩⟩

theorem IsMultiaffine.add {I : Finset ι} {f g : (ι → V) → H} (hf : IsMultiaffine K I f)
    (hg : IsMultiaffine K I g) : IsMultiaffine K I (fun x => f x + g x) := by
  refine ⟨hf.1.fun₂ hg.1 (· + ·), fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  obtain ⟨ψ, hψ⟩ := hg.2 c hc x
  exact ⟨φ + ψ, fun t => by dsimp only; rw [hφ, hψ, LinearMap.add_apply]; abel⟩

theorem IsMultilinear.add {I : Finset ι} {f g : (ι → V) → H} (hf : IsMultilinear K I f)
    (hg : IsMultilinear K I g) : IsMultilinear K I (fun x => f x + g x) := by
  refine ⟨hf.1.fun₂ hg.1 (· + ·), fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  obtain ⟨ψ, hψ⟩ := hg.2 c hc x
  exact ⟨φ + ψ, fun t => by dsimp only; rw [hφ, hψ, LinearMap.add_apply]⟩

theorem IsMultiaffine.neg {I : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K I f) :
    IsMultiaffine K I (fun x => -f x) := by
  refine ⟨hf.1.comp _, fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  exact ⟨-φ, fun t => by dsimp only; rw [hφ, LinearMap.neg_apply, neg_add]⟩

theorem IsMultilinear.neg {I : Finset ι} {f : (ι → V) → H} (hf : IsMultilinear K I f) :
    IsMultilinear K I (fun x => -f x) := by
  refine ⟨hf.1.comp _, fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  exact ⟨-φ, fun t => by dsimp only; rw [hφ, LinearMap.neg_apply]⟩

theorem IsMultiaffine.sub {I : Finset ι} {f g : (ι → V) → H} (hf : IsMultiaffine K I f)
    (hg : IsMultiaffine K I g) : IsMultiaffine K I (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsMultilinear.sub {I : Finset ι} {f g : (ι → V) → H} (hf : IsMultilinear K I f)
    (hg : IsMultilinear K I g) : IsMultilinear K I (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsMultiaffine.linearMap_comp {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultiaffine K I f) (g : H →ₗ[K] H') : IsMultiaffine K I (fun x => g (f x)) := by
  refine ⟨hf.1.comp _, fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  exact ⟨g ∘ₗ φ, fun t => by dsimp only; rw [hφ, map_add, LinearMap.comp_apply]⟩

theorem IsMultilinear.linearMap_comp {I : Finset ι} {f : (ι → V) → H}
    (hf : IsMultilinear K I f) (g : H →ₗ[K] H') : IsMultilinear K I (fun x => g (f x)) := by
  refine ⟨hf.1.comp _, fun c hc x => ?_⟩
  obtain ⟨φ, hφ⟩ := hf.2 c hc x
  exact ⟨g ∘ₗ φ, fun t => by dsimp only; rw [hφ, LinearMap.comp_apply]⟩

theorem IsMultiaffine.mono {I J : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K I f)
    (hIJ : I ⊆ J) : IsMultiaffine K J f := by
  refine ⟨hf.1.mono hIJ, fun c hc x => ?_⟩
  by_cases hcI : c ∈ I
  · exact hf.2 c hcI x
  · exact ⟨0, fun t => by rw [hf.1.update_of_notMem hcI, hf.1.update_of_notMem hcI,
      LinearMap.zero_apply, add_zero]⟩


theorem IsMultiaffine.piecewise {I J : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K I f)
    (y : ι → V) : IsMultiaffine K (I \ J) (fun x => f (J.piecewise y x)) := by
  refine ⟨hf.1.piecewise y, fun c hc x => ?_⟩
  obtain ⟨hcI, hcJ⟩ := mem_sdiff.1 hc
  obtain ⟨φ, hφ⟩ := hf.2 c hcI (J.piecewise y x)
  exact ⟨φ, fun t => by
    simp only [piecewise_update_right_of_notMem hcJ]
    exact hφ t⟩

theorem IsMultilinear.piecewise {I J : Finset ι} {f : (ι → V) → H} (hf : IsMultilinear K I f)
    (y : ι → V) : IsMultilinear K (I \ J) (fun x => f (J.piecewise y x)) := by
  refine ⟨hf.1.piecewise y, fun c hc x => ?_⟩
  obtain ⟨hcI, hcJ⟩ := mem_sdiff.1 hc
  obtain ⟨φ, hφ⟩ := hf.2 c hcI (J.piecewise y x)
  exact ⟨φ, fun t => by
    simp only [piecewise_update_right_of_notMem hcJ]
    exact hφ t⟩

theorem IsMultiaffine.sum {α : Type*} (s : Finset α) {I : Finset ι} {f : α → (ι → V) → H}
    (hf : ∀ a ∈ s, IsMultiaffine K I (f a)) : IsMultiaffine K I (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiaffine_const (K := K) (V := V) I (0 : H)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

theorem IsMultilinear.sum {α : Type*} (s : Finset α) {I : Finset ι} {f : α → (ι → V) → H}
    (hf : ∀ a ∈ s, IsMultilinear K I (f a)) : IsMultilinear K I (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultilinear_zero (K := K) (V := V) (H := H) I
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun b hb => hf b (mem_insert_of_mem hb))

end Module

section CommRing

variable {K : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup H] [Module K H]

theorem IsMultiaffine.const_smul {I : Finset ι} {f : (ι → V) → H} (hf : IsMultiaffine K I f)
    (a : K) : IsMultiaffine K I (fun x => a • f x) :=
  hf.linearMap_comp (a • LinearMap.id)

theorem IsMultilinear.const_smul {I : Finset ι} {f : (ι → V) → H} (hf : IsMultilinear K I f)
    (a : K) : IsMultilinear K I (fun x => a • f x) :=
  hf.linearMap_comp (a • LinearMap.id)

theorem IsMultilinear.smul {J J' : Finset ι} {f : (ι → V) → K} {g : (ι → V) → H}
    (hf : IsMultilinear K J f) (hg : IsMultilinear K J' g) (hJ : Disjoint J J') :
    IsMultilinear K (J ∪ J') (fun x => f x • g x) := by
  refine ⟨(hf.1.mono subset_union_left).fun₂ (hg.1.mono subset_union_right) (· • ·),
    fun c hc x => ?_⟩
  rcases mem_union.1 hc with hcJ | hcJ'
  · have hcJ' : c ∉ J' := disjoint_left.1 hJ hcJ
    obtain ⟨φ, hφ⟩ := hf.2 c hcJ x
    exact ⟨φ.smulRight (g x), fun t => by
      dsimp only
      rw [hφ, hg.1.update_of_notMem hcJ', LinearMap.smulRight_apply]⟩
  · have hcJ : c ∉ J := disjoint_right.1 hJ hcJ'
    obtain ⟨ψ, hψ⟩ := hg.2 c hcJ' x
    exact ⟨f x • ψ, fun t => by
      dsimp only
      rw [hψ, hf.1.update_of_notMem hcJ, LinearMap.smul_apply]⟩

end CommRing

end B0105
