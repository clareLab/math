module

public import B0182.Nilspace.UniqueCompletion
public import B0182.Nilspace.CubeOrbit

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {n k : ℕ}

theorem isDiscreteCubeMorphism_update_zero (i : Fin n) :
    IsDiscreteCubeMorphism (fun v : Fin n → Fin 2 => Function.update v i 0) := by
  refine IsDiscreteCubeMorphism.of_forall fun j => ?_
  by_cases h : j = i
  · exact Or.inl ⟨0, fun v => by simp [h]⟩
  · exact Or.inr ⟨j, id, fun v => by simp [h]⟩

theorem isDiscreteCubeMorphism_insertNth_zero (i : Fin (n + 1)) :
    IsDiscreteCubeMorphism (fun w : Fin n → Fin 2 => Fin.insertNth i 0 w) := by
  refine IsDiscreteCubeMorphism.of_forall fun j => ?_
  by_cases h : j = i
  · exact Or.inl ⟨0, fun v => by simp [h]⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq h
    exact Or.inr ⟨l, id, fun v => by simp⟩

variable (hc : ∀ γ : Γ, Continuous fun z : Z => γ +ᵥ z)
  (hu : ∀ c ∈ dynamicalCubes (Z := Z) Γ (k + 1), ∀ d ∈ dynamicalCubes Γ (k + 1),
    (∀ v, v ≠ 1 → c v = d v) → c = d)
  {z : Z} (hd : DenseRange fun γ : Γ => γ +ᵥ z)

include hc hu hd

theorem exists_cubeEnvelopingSemigroup_of_face (i : Fin (n + 1))
    (c : (Fin (n + 1) → Fin 2) → Z)
    (hi : (fun w => c (Fin.insertNth i 0 w)) ∈ dynamicalCubes Γ n) :
    ∃ g ∈ cubeEnvelopingSemigroup Γ (n + 1), ∀ v, v i = 0 → g v (c v) = z := by
  obtain ⟨f, hf, he⟩ := exists_cubeEnvelopingSemigroup_apply hc hd hi
  obtain ⟨g, hg, hgf⟩ := exists_leftInverse_cubeEnvelopingSemigroup hc hu hf
  have hm : IsDiscreteCubeMorphism (fun v : Fin (n + 1) → Fin 2 => Fin.removeNth i v) :=
    IsDiscreteCubeMorphism.of_forall fun j => Or.inr ⟨i.succAbove j, id, fun _ => rfl⟩
  refine ⟨_, comp_mem_cubeEnvelopingSemigroup hg hm, fun v hv => ?_⟩
  have e : f (Fin.removeNth i v) z = c v := by
    rw [he, ← hv, Fin.insertNth_self_removeNth]
  exact (congrArg (g (Fin.removeNth i v)) e.symm).trans (hgf _ z)

theorem exists_cubeEnvelopingSemigroup_fixing_faces (i : Fin (n + 1))
    (c : (Fin (n + 1) → Fin 2) → Z)
    (hi : (fun w => c (Fin.insertNth i 0 w)) ∈ dynamicalCubes Γ n)
    (s : Finset (Fin (n + 1))) (his : i ∉ s)
    (hs : ∀ j ∈ s, ∀ v, v j = 0 → c v = z) :
    ∃ g ∈ cubeEnvelopingSemigroup Γ (n + 1), (∀ v, v i = 0 → g v (c v) = z) ∧
      ∀ j ∈ s, ∀ v, v j = 0 → ∀ y, g v y = y := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨g, hg, he⟩ := exists_cubeEnvelopingSemigroup_of_face hc hu hd i c hi
    exact ⟨g, hg, he, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨hij, his'⟩ := not_or.mp (mt Finset.mem_insert.mpr his)
    obtain ⟨g, hg, he, hg'⟩ := ih his' (fun l hl => hs l (Finset.mem_insert_of_mem hl))
    let P := fun v : Fin (n + 1) → Fin 2 => Function.update v j 0
    have hm : g ∘ P ∈ cubeEnvelopingSemigroup Γ (n + 1) :=
      comp_mem_cubeEnvelopingSemigroup hg (isDiscreteCubeMorphism_update_zero j)
    obtain ⟨r, hr, hrg⟩ := exists_leftInverse_cubeEnvelopingSemigroup hc hu hm
    refine ⟨_, mul_mem_cubeEnvelopingSemigroup hc hr hg, ?_, ?_⟩
    · intro v hv
      have e := he (P v) (by simp [P, hij, hv])
      rw [hs j (Finset.mem_insert_self _ _) (P v) (by simp [P])] at e
      change r v (g v (c v)) = z
      rw [he v hv]
      exact (congrArg (r v) e.symm).trans (hrg v z)
    · intro l hl v hv y
      change r v (g v y) = y
      suffices g v y = g (P v) y from (congrArg (r v) this).trans (hrg v y)
      rcases Finset.mem_insert.mp hl with rfl | hl
      · have e : P v = v := by simp [P, ← hv]
        rw [e]
      · have hlj : l ≠ j := fun e => hj (e ▸ hl)
        rw [hg' l hl v hv, hg' l hl (P v) (by simp [P, hlj, hv])]

end B0182
