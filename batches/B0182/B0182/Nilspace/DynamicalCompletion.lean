module

public import B0182.Nilspace.FaceStabilizer

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {n k : ℕ}
  (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)
  (hu : ∀ c ∈ dynamicalCubes (Z := Z) Γ (k + 1), ∀ d ∈ dynamicalCubes Γ (k + 1),
    (∀ v, v ≠ 1 → c v = d v) → c = d)
  {z : Z} (hd : DenseRange fun γ : Γ => γ +ᵥ z)

include hc hu hd

theorem exists_cubeEnvelopingSemigroup_const_on_faces
    (c : (Fin (n + 1) → Fin 2) → Z)
    (h : ∀ i : Fin (n + 1), (fun w => c (Fin.insertNth i 0 w)) ∈ dynamicalCubes Γ n)
    (s : Finset (Fin (n + 1))) :
    ∃ f ∈ cubeEnvelopingSemigroup Γ (n + 1), ∀ j ∈ s, ∀ v, v j = 0 → f v (c v) = z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, id_mem_cubeEnvelopingSemigroup, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, he⟩ := ih
    let d := fun v => f v (c v)
    have hdi : (fun w => d (Fin.insertNth i 0 w)) ∈ dynamicalCubes Γ n :=
      apply_mem_dynamicalCubes hc (comp_mem_cubeEnvelopingSemigroup hf
        (isDiscreteCubeMorphism_insertNth_zero i)) (h i)
    obtain ⟨g, hg, hg', hg''⟩ :=
      exists_cubeEnvelopingSemigroup_fixing_faces hc hu hd i d hdi s hi he
    refine ⟨_, mul_mem_cubeEnvelopingSemigroup hc hg hf, ?_⟩
    intro j hj v hv
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hg' v hv
    · exact (hg'' j hj v hv _).trans (he j hj v hv)

theorem dynamicalCornerCompletion_of_unique_completion
    (c : (Fin (n + 1) → Fin 2) → Z)
    (h : ∀ i : Fin (n + 1), (fun w => c (Fin.insertNth i 0 w)) ∈ dynamicalCubes Γ n) :
    ∃ d ∈ dynamicalCubes Γ (n + 1), ∀ v, v ≠ 1 → d v = c v := by
  obtain ⟨f, hf, he⟩ := exists_cubeEnvelopingSemigroup_const_on_faces hc hu hd c h Finset.univ
  obtain ⟨g, hg, hgf⟩ := exists_leftInverse_cubeEnvelopingSemigroup hc hu hf
  have hz : (fun _ => z) ∈ dynamicalCubes Γ (n + 1) := by
    refine subset_closure ⟨z, 0, 0, ?_⟩
    simp [parallelepiped]
  refine ⟨_, apply_mem_dynamicalCubes hc hg hz, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hv0 : v i = 0 := (fin_two_cases _).resolve_right hi
  exact (congrArg (g v) (he i (Finset.mem_univ _) v hv0).symm).trans (hgf v _)

end B0182
