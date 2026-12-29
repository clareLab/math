module

public import B0058.Lattice.Morphism
public import B0063.Translation.Basic
public import B0182.Nilspace.Topology

@[expose] public section

namespace B0182

open B0058 B0058.Nilspace

variable (Γ : Type*) {Z : Type*} [AddCommGroup Γ] [AddAction Γ Z]

def orbitParallelepipeds (n : ℕ) : Set ((Fin n → Fin 2) → Z) :=
  {c | ∃ (z : Z) (a : Γ) (h : Fin n → Γ), c = fun v => parallelepiped a h v +ᵥ z}

variable [TopologicalSpace Z]

def dynamicalCubes (n : ℕ) : Set ((Fin n → Fin 2) → Z) :=
  closure (orbitParallelepipeds Γ n)

theorem comp_mem_dynamicalCubes {m n : ℕ} {φ : (Fin m → Fin 2) → Fin n → Fin 2}
    (hφ : IsDiscreteCubeMorphism φ) {c : (Fin n → Fin 2) → Z} (hc : c ∈ dynamicalCubes Γ n) :
    c ∘ φ ∈ dynamicalCubes Γ m := by
  have ht : Continuous fun d : (Fin n → Fin 2) → Z => d ∘ φ :=
    continuous_pi fun v => continuous_apply _
  refine closure_minimal (s := orbitParallelepipeds Γ n) ?_
    ((isClosed_closure (s := orbitParallelepipeds Γ m)).preimage ht) hc
  rintro _ ⟨z, a, h, rfl⟩
  have hd := (isDegreeLT_two_parallelepiped a h).comp hφ
  obtain ⟨b, g, e⟩ := mem_degree_one_iff.1 (mem_degree_iff.2 hd)
  exact subset_closure ⟨z, b, g, funext fun v => congrArg (· +ᵥ z) (congrFun e v)⟩

variable {Γ} {N : Nilspace Z}

theorem hasClosedCubes_of_dynamicalCubes (he : ∀ n, N.cube n = dynamicalCubes Γ n) :
    HasClosedCubes N := fun n => by rw [he]; exact isClosed_closure

theorem orbit_mem_cubeOn_of_dynamicalCubes (he : ∀ n, N.cube n = dynamicalCubes Γ n)
    {ι : Type*} [Fintype ι] (z : Z) (a : Γ) (h : ι → Γ) :
    (fun v => parallelepiped a h v +ᵥ z) ∈ N.cubeOn ι := by
  apply mem_cubeOn_parallelepiped (g := fun γ : Γ => γ +ᵥ z) _ a h
  intro b g
  rw [he]
  exact subset_closure ⟨z, b, g, rfl⟩

theorem isTranslationOfHeight_of_dynamicalCubes (he : ∀ n, N.cube n = dynamicalCubes Γ n)
    (γ : Γ) (ht : Continuous fun z : Z => γ +ᵥ z) :
    B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·) := by
  intro n c hc
  let A (d : (Fin n → Fin 2) → Z) := arrow (α := Fin 1) d (fun v => γ +ᵥ d v)
  have hA : Continuous A := by
    refine continuous_pi fun v => ?_
    by_cases h : ∀ a, v (Sum.inl a) = 1
    · simp only [A, arrow_of_forall h]
      exact ht.comp (continuous_apply _)
    · simp only [A, arrow_of_not h]
      exact continuous_apply _
  have hclosed := ((hasClosedCubes_of_dynamicalCubes he).isClosed_cubeOn
    (Fin 1 ⊕ Fin n)).preimage hA
  rw [he] at hc
  refine closure_minimal ?_ hclosed hc
  rintro _ ⟨z, a, h, rfl⟩
  have hmem := orbit_mem_cubeOn_of_dynamicalCubes he z a
    (Sum.elim (fun _ : Fin 1 => γ) h)
  change A _ ∈ N.cubeOn _
  convert hmem using 1
  funext v
  have hv : (∀ i, v (Sum.inl i) = 1) ↔ v (Sum.inl 0) = 1 :=
    ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩
  simp only [A, arrow, hv, parallelepiped, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fin.sum_univ_one]
  generalize v (Sum.inl 0) = b
  fin_cases b <;> simp [add_vadd, vadd_comm γ a]

end B0182
