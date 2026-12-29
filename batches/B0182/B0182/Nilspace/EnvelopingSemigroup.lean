module

public import B0182.Nilspace.DynamicalCubes
public import Mathlib.Topology.Algebra.Semigroup

@[expose] public section

namespace B0182

open B0058

theorem exists_leftInverse_of_idempotent_eq_id {ι Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {S : Set (ι → Z → Z)} (hs : IsClosed S)
    (hm : ∀ f ∈ S, ∀ g ∈ S, (fun i => f i ∘ g i) ∈ S)
    (he : ∀ f ∈ S, (∀ i z, f i (f i z) = f i z) → ∀ i z, f i z = z)
    {f : ι → Z → Z} (hf : f ∈ S) : ∃ g ∈ S, ∀ i z, g i (f i z) = z := by
  let : Semigroup (ι → Z → Z) :=
    { mul := fun a b i => a i ∘ b i
      mul_assoc := fun _ _ _ => rfl }
  have hc : ∀ r : ι → Z → Z, Continuous (· * r) := fun r =>
    continuous_pi fun i => continuous_pi fun z =>
      (continuous_apply (r i z)).comp (continuous_apply i)
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := hm
  let T := (· * f) '' S
  have ht : T ⊆ S := by
    rintro _ ⟨a, ha, rfl⟩
    exact hmul a ha f hf
  have ht' : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T := by
    rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨a * b, hmul _ (ht ha) _ hb, mul_assoc _ _ _⟩
  obtain ⟨e, heT, hi⟩ := exists_idempotent_in_compact_subsemigroup hc T
    ⟨f * f, f, hf, rfl⟩ (hs.isCompact.image (hc f)) ht'
  have hid := he e (ht heT) fun i z => congrFun (congrFun hi i) z
  obtain ⟨g, hg, rfl⟩ := heT
  exact ⟨g, hg, hid⟩

variable (Γ : Type*) {Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]

def cubeEnvelopingSemigroup (n : ℕ) : Set ((Fin n → Fin 2) → Z → Z) :=
  closure {f | ∃ (a : Γ) (h : Fin n → Γ), f = fun v z => parallelepiped a h v +ᵥ z}

variable {Γ} {n m : ℕ}

theorem mem_cubeEnvelopingSemigroup (a : Γ) (h : Fin n → Γ) :
    (fun v z => parallelepiped a h v +ᵥ z) ∈ cubeEnvelopingSemigroup (Z := Z) Γ n :=
  subset_closure ⟨a, h, rfl⟩

theorem id_mem_cubeEnvelopingSemigroup :
    (fun _ z => z) ∈ cubeEnvelopingSemigroup (Z := Z) Γ n := by
  simpa [parallelepiped] using
    (mem_cubeEnvelopingSemigroup (Z := Z) (0 : Γ) (0 : Fin n → Γ))

theorem comp_mem_cubeEnvelopingSemigroup {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n)
    {φ : (Fin m → Fin 2) → Fin n → Fin 2} (hφ : IsDiscreteCubeMorphism φ) :
    f ∘ φ ∈ cubeEnvelopingSemigroup Γ m := by
  have hc : Continuous fun g : (Fin n → Fin 2) → Z → Z => g ∘ φ :=
    continuous_pi fun _ => continuous_apply _
  refine closure_minimal ?_ (isClosed_closure.preimage hc) hf
  rintro _ ⟨a, h, rfl⟩
  obtain ⟨b, u, e⟩ := mem_degree_one_iff.1 (mem_degree_iff.2
    ((isDegreeLT_two_parallelepiped a h).comp hφ))
  exact subset_closure ⟨b, u, funext fun v => funext fun z =>
    congrArg (· +ᵥ z) (congrFun e v)⟩

theorem exists_parallelepiped_add (a b : Γ) (h u : Fin n → Γ) :
    ∃ c d, (fun v => parallelepiped a h v + parallelepiped b u v) = parallelepiped c d :=
  mem_degree_one_iff.1 (mem_degree_iff.2
    ((isDegreeLT_two_parallelepiped a h).add (isDegreeLT_two_parallelepiped b u)))

variable (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)

include hc

theorem mul_mem_cubeEnvelopingSemigroup {f g : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) (hg : g ∈ cubeEnvelopingSemigroup Γ n) :
    (fun v => f v ∘ g v) ∈ cubeEnvelopingSemigroup Γ n := by
  have ht : Continuous fun r : (Fin n → Fin 2) → Z → Z => fun v => r v ∘ g v :=
    continuous_pi fun v => continuous_pi fun z =>
      (continuous_apply (g v z)).comp (continuous_apply v)
  refine closure_minimal ?_ (isClosed_closure.preimage ht) hf
  rintro _ ⟨a, h, rfl⟩
  have ht' : Continuous fun r : (Fin n → Fin 2) → Z → Z =>
      fun v z => parallelepiped a h v +ᵥ r v z :=
    continuous_pi fun v => continuous_pi fun z =>
      (hc _).comp ((continuous_apply z).comp (continuous_apply v))
  refine closure_minimal ?_ (isClosed_closure.preimage ht') hg
  rintro _ ⟨b, u, rfl⟩
  obtain ⟨c, d, e⟩ := exists_parallelepiped_add a b h u
  refine subset_closure ⟨c, d, funext fun v => funext fun z => ?_⟩
  exact (add_vadd _ _ _).symm.trans (congrArg (· +ᵥ z) (congrFun e v))

theorem apply_mem_dynamicalCubes {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) {c : (Fin n → Fin 2) → Z}
    (h : c ∈ dynamicalCubes Γ n) : (fun v => f v (c v)) ∈ dynamicalCubes Γ n := by
  have ht : Continuous fun r : (Fin n → Fin 2) → Z → Z => fun v => r v (c v) :=
    continuous_pi fun v => (continuous_apply (c v)).comp (continuous_apply v)
  refine closure_minimal ?_ (isClosed_closure.preimage ht) hf
  rintro _ ⟨a, u, rfl⟩
  have ht' : Continuous fun b : (Fin n → Fin 2) → Z =>
      fun v => parallelepiped a u v +ᵥ b v :=
    continuous_pi fun v => (hc _).comp (continuous_apply v)
  refine closure_minimal ?_ (isClosed_closure.preimage ht') h
  rintro _ ⟨z, b, w, rfl⟩
  obtain ⟨d, e, he⟩ := exists_parallelepiped_add a b u w
  refine subset_closure ⟨z, d, e, funext fun v => ?_⟩
  exact (add_vadd _ _ _).symm.trans (congrArg (· +ᵥ z) (congrFun he v))

end B0182
