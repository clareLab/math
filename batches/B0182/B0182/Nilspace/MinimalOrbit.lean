module

public import B0182.Nilspace.CoprimeOrbits

@[expose] public section

namespace B0182

open B0058

variable {Γ Z : Type} [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] {N : Nilspace Z} {k : ℕ}

theorem denseRange_of_dynamicalCubes (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
    (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
    {z : Z} (hd : DenseRange (fun γ : Γ => γ +ᵥ z)) (y : Z) :
    DenseRange fun γ : Γ => γ +ᵥ y := by
  let c := fun _ : Fin 0 → Fin 2 => y
  have hm : c ∈ dynamicalCubes Γ 0 := by rw [← he]; exact N.cube_zero c
  obtain ⟨f, hf, heq⟩ := exists_cubeEnvelopingSemigroup_apply hc hd hm
  have hu : ∀ a ∈ dynamicalCubes (Z := Z) Γ (k + 1), ∀ b ∈ dynamicalCubes Γ (k + 1),
      (∀ v, v ≠ 1 → a v = b v) → a = b := by
    rw [← he]
    exact hk
  obtain ⟨g, hg, hgf⟩ := exists_leftInverse_cubeEnvelopingSemigroup hc hu hf
  let v : Fin 0 → Fin 2 := 0
  have he' : g v y = z := by rw [← show f v z = y from heq v, hgf]
  have hclosed := isClosed_closure (s := Set.range fun γ : Γ => γ +ᵥ y)
  intro x
  refine closure_minimal ?_ hclosed (hd x)
  rintro _ ⟨γ, rfl⟩
  have ht : Continuous fun b : (Fin 0 → Fin 2) → Z → Z => γ +ᵥ b v y :=
    (hc γ).comp ((continuous_apply y).comp (continuous_apply v))
  rw [← he']
  refine closure_minimal ?_ (hclosed.preimage ht) hg
  rintro _ ⟨a, h, rfl⟩
  exact subset_closure ⟨γ + B0058.parallelepiped a h v, add_vadd _ _ _⟩

variable (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)
  (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H : AddSubgroup Γ) {z : Z}

include hc he hk in
theorem mem_orbitClosure_symm {y : Z} (hy : y ∈ orbitClosure H z) :
    z ∈ orbitClosure H y := by
  let : AddAction H (orbitClosure H z) := orbitClosureAction H z hc
  obtain ⟨M, hm, hM⟩ := exists_nilspace_orbitClosure hc he hk H z
  have h := denseRange_of_dynamicalCubes (continuous_vadd_orbitClosure H z hc) hM hm
    (denseRange_orbitClosure H z hc) ⟨y, hy⟩ ⟨z, mem_orbitClosure H z⟩
  rw [closure_subtype, ← Set.range_comp] at h
  exact h

include hc in
omit [CompactSpace Z] [T2Space Z] in
theorem mem_orbitClosure_trans {x y : Z} (hy : y ∈ orbitClosure H z)
    (hx : x ∈ orbitClosure H y) : x ∈ orbitClosure H z := by
  refine closure_minimal ?_ isClosed_closure hx
  rintro _ ⟨γ, rfl⟩
  exact mapsTo_orbitClosure H z hc γ hy

include hc in
omit [CompactSpace Z] [T2Space Z] in
theorem vadd_mem_orbitClosure {x : Z} (γ : Γ) (hx : x ∈ orbitClosure H z) :
    γ +ᵥ x ∈ orbitClosure H (γ +ᵥ z) := by
  refine closure_minimal ?_ (isClosed_closure.preimage (hc γ)) hx
  rintro _ ⟨δ, rfl⟩
  exact subset_closure ⟨δ, vadd_comm δ.val γ z⟩

include hc he hk in
theorem mapsTo_orbitClosure_of_mem {x : Z} (hx : x ∈ orbitClosure H z) {γ : Γ}
    (hγ : γ +ᵥ x ∈ orbitClosure H z) : Set.MapsTo (γ +ᵥ ·) (orbitClosure H z) (orbitClosure H z) :=
  fun _ hy => mem_orbitClosure_trans hc H hγ (vadd_mem_orbitClosure hc H γ
    (mem_orbitClosure_trans hc H (mem_orbitClosure_symm hc he hk H hx) hy))

end B0182
