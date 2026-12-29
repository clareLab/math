module

public import B0182.Nilspace.EnvelopingSemigroup

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z] {n k : ℕ}

theorem face_mem_cubeEnvelopingSemigroup {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) (w : Fin n → Fin 2) (i : Fin k) :
    (fun v z => if v i = 1 then z else f w z) ∈ cubeEnvelopingSemigroup Γ k := by
  let L := fun g : (Fin n → Fin 2) → Z → Z =>
    fun (v : Fin k → Fin 2) z => if v i = 1 then z else g w z
  have ht : Continuous L := by
    refine continuous_pi fun v => continuous_pi fun z => ?_
    by_cases h : v i = 1
    · simp only [L, h, ite_true]
      exact continuous_const
    · simp only [L, h, ite_false]
      exact (continuous_apply z).comp (continuous_apply w)
  refine closure_minimal ?_ (isClosed_closure.preimage ht) hf
  rintro _ ⟨a, h, rfl⟩
  let b := parallelepiped a h w
  refine subset_closure ⟨b, fun j => if i = j then -b else 0, funext fun v => funext fun z => ?_⟩
  change (if v i = 1 then z else b +ᵥ z) =
    (b + ∑ j, ((v j : ℕ) : ℤ) • (if i = j then -b else 0)) +ᵥ z
  rw [Finset.sum_eq_single i]
  · rcases fin_two_cases (v i) with e | e <;> simp [e]
  · intro j _ hj
    rw [ite_eq_right hj.symm, smul_zero]
  · simp

variable (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)

include hc

theorem mem_dynamicalCubes_of_idempotent {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) (hi : ∀ w z, f w (f w z) = f w z)
    (w : Fin n → Fin 2) (z : Z) (s : Finset (Fin k)) :
    (fun v => if ∀ i ∈ s, v i = 1 then z else f w z) ∈ dynamicalCubes Γ k := by
  induction s using Finset.induction_on with
  | empty =>
    refine subset_closure ⟨z, 0, 0, ?_⟩
    simp [parallelepiped]
  | @insert i s _ ih =>
    have h := apply_mem_dynamicalCubes hc (face_mem_cubeEnvelopingSemigroup hf w i) ih
    convert h using 1
    funext v
    by_cases e : v i = 1
    · simp [e]
    · simp only [Finset.forall_mem_insert, e, false_and, ite_false]
      split_ifs <;> simp [hi]

variable (hu : ∀ c ∈ dynamicalCubes (Z := Z) Γ (k + 1), ∀ d ∈ dynamicalCubes Γ (k + 1),
  (∀ v, v ≠ 1 → c v = d v) → c = d)

include hu

theorem idempotent_eq_id_of_unique_completion {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) (hi : ∀ w z, f w (f w z) = f w z)
    (w : Fin n → Fin 2) (z : Z) : f w z = z := by
  have h := mem_dynamicalCubes_of_idempotent hc hf hi w z (Finset.univ : Finset (Fin (k + 1)))
  have h' : (fun _ => f w z) ∈ dynamicalCubes Γ (k + 1) := by
    refine subset_closure ⟨f w z, 0, 0, ?_⟩
    simp [parallelepiped]
  have e := hu _ h' _ h fun v hv =>
    (ite_eq_right (fun h => hv (funext fun i => h i (Finset.mem_univ _)))).symm
  simpa using congrFun e 1

variable [CompactSpace Z] [T2Space Z]

theorem exists_leftInverse_cubeEnvelopingSemigroup {f : (Fin n → Fin 2) → Z → Z}
    (hf : f ∈ cubeEnvelopingSemigroup Γ n) :
    ∃ g ∈ cubeEnvelopingSemigroup Γ n, ∀ v z, g v (f v z) = z :=
  exists_leftInverse_of_idempotent_eq_id isClosed_closure
    (fun _ ha _ hb => mul_mem_cubeEnvelopingSemigroup hc ha hb)
    (fun _ ha => idempotent_eq_id_of_unique_completion hc hu ha) hf

end B0182
