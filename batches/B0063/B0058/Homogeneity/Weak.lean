module

public import B0058.Structure.Extension

@[expose] public section

namespace B0058

open Finset Function

namespace Nilspace

variable {X : Type*} {N : Nilspace X}

theorem IsPolynomialMap.comp_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {F : H → X} (hF : N.IsPolynomialMap F) (A : G →+ H) :
    N.IsPolynomialMap (fun y => F (A y)) := by
  intro m x h
  have := hF m (A x) (fun i => A (h i))
  convert this using 1
  funext v
  exact congrArg F (parallelepiped_map A x h v)

theorem IsPolynomialMap.comp_add {G : Type*} [AddCommGroup G] {F : G → X}
    (hF : N.IsPolynomialMap F) (c : G) : N.IsPolynomialMap (fun y => F (y + c)) := by
  intro m x h
  have := hF m (x + c) h
  convert this using 1
  funext v
  simp only [parallelepiped]
  congr 1
  abel

theorem IsWeaklyHomogeneousInDimension.factor {p n : ℕ}
    (h : N.IsWeaklyHomogeneousInDimension p n) (s : ℕ) :
    (N.factor s).IsWeaklyHomogeneousInDimension p n := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨f, hf, hfc⟩ := h c hc
  refine ⟨fun y => N.factorMap s (f y), fun m c' hc' => ⟨f ∘ c', hf m c' hc', rfl⟩, fun v => ?_⟩
  simp only [Function.comp_apply]
  rw [hfc]

def extendZero (p : ℕ) {m k : ℕ} : (Fin m → ZMod p) →+ (Fin k → ZMod p) where
  toFun y j := if h : j.val < m then y ⟨j.val, h⟩ else 0
  map_zero' := by
    funext j
    simp
  map_add' y y' := by
    funext j
    by_cases h : j.val < m <;> simp [h]

theorem IsWeaklyHomogeneousInDimension.mono {p k m : ℕ}
    (h : N.IsWeaklyHomogeneousInDimension p k) (hmk : m ≤ k) :
    N.IsWeaklyHomogeneousInDimension p m := by
  intro c hc
  have hφ : IsDiscreteCubeMorphism (fun (w : Fin k → Fin 2) (i : Fin m) => w (Fin.castLE hmk i)) :=
    IsDiscreteCubeMorphism.reindex _
  have hc' := mem_cubeOn_fin.1 (comp_mem_cubeOn (mem_cubeOn_fin.2 hc) hφ)
  obtain ⟨f, hf, hfc⟩ := h _ hc'
  refine ⟨fun y => f (extendZero p y), ?_, fun v => ?_⟩
  · rw [isMorphism_degree_one_iff] at hf ⊢
    exact hf.comp_addMonoidHom (extendZero p)
  · have hv : extendZero p (fun i => ((v i : ℕ) : ZMod p)) =
        fun j => (((fun j : Fin k => if h : j.val < m then v ⟨j.val, h⟩ else 0) j : ℕ) :
          ZMod p) := by
      funext j
      by_cases hj : j.val < m <;> simp [extendZero, hj]
    simp only
    rw [hv, hfc]
    simp only [Function.comp_apply]
    congr 1
    funext i
    simp [Fin.castLE]

theorem IsPolynomialMap.factorMap {G : Type*} [AddCommGroup G] {f : G → X}
    (hf : N.IsPolynomialMap f) (s : ℕ) :
    (N.factor s).IsPolynomialMap (fun y => N.factorMap s (f y)) :=
  fun m x h => ⟨_, hf m x h, rfl⟩

theorem isHomogeneous_of_isHomogeneous_factor {p : ℕ} [NeZero p]
    (h : ∀ s, (N.factor s).IsHomogeneous p) : N.IsHomogeneous p := by
  rw [isHomogeneous_iff]
  intro n f hf m x hx
  rcases m with _ | m
  · exact N.cube_zero _
  · rw [← mem_cubeOn_fin, mem_cubeOn_iff_factor]
    have h1 := isHomogeneous_iff.1 (h (Fintype.card (Fin (m + 1)) - 1)) n _
      (hf.factorMap (Fintype.card (Fin (m + 1)) - 1))
    exact mem_cubeOn_fin.2 (h1 (m + 1) x hx)

end Nilspace

end B0058
