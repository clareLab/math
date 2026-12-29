module

public import B0182.HostKra.CubeCornerTriple
public import B0182.HostKra.CubeMorphism

@[expose] public section

namespace B0182

open MeasureTheory

variable {n : ℕ}

def tricubeEmbedding (t : Fin n → Fin 3) : Fin (n + n) → Bool :=
  Fin.append (fun i => decide (t i = 1)) (fun i => decide (t i = 2))

theorem tricubeEmbedding_injective :
    Function.Injective (tricubeEmbedding (n := n)) := by
  intro t u h
  funext i
  have h₁ := congrFun h (Fin.castAdd n i)
  have h₂ := congrFun h (Fin.natAdd n i)
  simp only [tricubeEmbedding, Fin.append_left, Fin.append_right] at h₁ h₂
  generalize t i = a, u i = b at *
  fin_cases a <;> fin_cases b <;> simp_all

def tricubePermutation (σ : Fin n → Equiv.Perm (Fin 3)) (t : Fin n → Fin 3) :
    Fin n → Fin 3 := fun i => σ i (t i)

theorem tricubePermutation_injective (σ : Fin n → Equiv.Perm (Fin 3)) :
    Function.Injective (tricubePermutation σ) :=
  fun _ _ h => funext fun i => (σ i).injective (congrFun h i)

def cubeCoordinatePair (i j : Fin n) (v : Fin n → Bool) : Fin (n + 1 + 1) → Bool :=
  cubeVertex (fun k => if k = i ∨ k = j then false else v k) (v i) (v j)

theorem isCubeMorphism_cubeCoordinatePair (i j : Fin n) :
    IsCubeMorphism (cubeCoordinatePair i j) := by
  intro k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · exact Or.inr ⟨j, false, fun v => by
      simp [cubeCoordinatePair, cubeVertex, Fin.insertNth_last']⟩
  refine Fin.lastCases ?_ (fun r => ?_) l
  · exact Or.inr ⟨i, false, fun v => by
      simp [cubeCoordinatePair, cubeVertex, Fin.insertNth_last']⟩
  by_cases h : r = i ∨ r = j
  · exact Or.inl ⟨false, fun v => by
      simp only [cubeCoordinatePair, cubeVertex, Fin.insertNth_last', Fin.snoc_castSucc,
        ite_eq_left h]⟩
  · exact Or.inr ⟨r, false, fun v => by
      simp only [cubeCoordinatePair, cubeVertex, Fin.insertNth_last', Fin.snoc_castSucc,
        ite_eq_right h, Bool.xor_false]⟩

theorem cubeCoordinatePair_injective (i j : Fin n) :
    Function.Injective (cubeCoordinatePair i j) := by
  intro v w h
  funext k
  by_cases hk : k = i ∨ k = j
  · rcases hk with rfl | rfl
    · simpa [cubeCoordinatePair, cubeVertex, Fin.insertNth_last'] using
        congrFun h (Fin.last n).castSucc
    · simpa [cubeCoordinatePair, cubeVertex, Fin.insertNth_last'] using
        congrFun h (Fin.last (n + 1))
  · simpa only [cubeCoordinatePair, cubeVertex, Fin.insertNth_last', Fin.snoc_castSucc,
      ite_eq_right hk] using
      congrFun h k.castSucc.castSucc

def tricubeProjection (i : Fin n) (t : Fin n → Fin 3) (k : Fin (n + n)) : Bool :=
  if k = Fin.castAdd n i ∨ k = Fin.natAdd n i then false else tricubeEmbedding t k

theorem tricubeProjection_eq {i : Fin n} {t u : Fin n → Fin 3}
    (h : ∀ j, j ≠ i → t j = u j) : tricubeProjection i t = tricubeProjection i u := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases hj : j = i
    · simp [tricubeProjection, hj]
    · simp only [tricubeProjection, tricubeEmbedding, Fin.append_left, h j hj]
  · by_cases hj : j = i
    · simp [tricubeProjection, hj]
    · simp only [tricubeProjection, tricubeEmbedding, Fin.append_right, h j hj]

theorem comp_cubeCoordinatePair_tricubeEmbedding {X : Type*}
    (c : (Fin (n + n + 1 + 1) → Bool) → X) (i : Fin n) (t : Fin n → Fin 3) :
    c (cubeCoordinatePair (Fin.castAdd n i) (Fin.natAdd n i) (tricubeEmbedding t)) =
      cornerTriple c (t i) (tricubeProjection i t) := by
  change c (cubeVertex (tricubeProjection i t) (tricubeEmbedding t (Fin.castAdd n i))
    (tricubeEmbedding t (Fin.natAdd n i))) = _
  rw [show tricubeEmbedding t (Fin.castAdd n i) = decide (t i = 1) from
    Fin.append_left _ _ _, show tricubeEmbedding t (Fin.natAdd n i) = decide (t i = 2) from
    Fin.append_right _ _ _]
  generalize t i = a
  fin_cases a <;> rfl

def tricubeOuter (v : Fin n → Bool) : Fin n → Fin 3 := fun i => if v i then 1 else 2

theorem tricubeEmbedding_outer (v : Fin n → Bool) :
    tricubeEmbedding (tricubeOuter v) = Fin.append v (fun i => !(v i)) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
    cases h : v i <;> simp [tricubeEmbedding, tricubeOuter, h]

theorem isCubeMorphism_tricubeOuter :
    IsCubeMorphism (tricubeEmbedding ∘ tricubeOuter (n := n)) := by
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · exact Or.inr ⟨i, false, fun v => by simp [tricubeEmbedding_outer]⟩
  · exact Or.inr ⟨i, true, fun v => by
      simp only [Function.comp_apply, tricubeEmbedding_outer, Fin.append_right]
      cases v i <;> rfl⟩

theorem tricubeEmbedding_outer_injective :
    Function.Injective (tricubeEmbedding ∘ tricubeOuter (n := n)) := by
  intro v w h
  funext i
  simpa [tricubeEmbedding_outer] using congrFun h (Fin.castAdd n i)

end B0182
