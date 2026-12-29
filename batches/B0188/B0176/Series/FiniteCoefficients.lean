module

public import B0176.LinearAlgebra.LinearSystem
public import B0176.Series.Generation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace B0176

open Matrix

namespace Series

universe u w

variable {K : Type u} [Field K] {X : Type w}

def coeffForm {b r : ℕ} (U : Matrix (Fin b) (Fin r) (Series K X)) (w : List X) (i : Fin b) :
    Fin r × List X →₀ K :=
  ∑ k ∈ Finset.range (w.length + 1), ∑ j, Finsupp.single (j, w.drop k) ((U i j).coeff (w.take k))

def ofCoeffs {r : ℕ} (x : Fin r × List X → K) : Fin r → Series K X := fun j => ⟨fun w => x (j, w)⟩

def coeffs {r : ℕ} (u : Fin r → Series K X) : Fin r × List X → K := fun p => (u p.1).coeff p.2

theorem evalForm_coeffForm {b r : ℕ} (U : Matrix (Fin b) (Fin r) (Series K X)) (w : List X)
    (i : Fin b) (x : Fin r × List X → K) :
    evalForm (coeffForm U w i) x = coeffVec (U *ᵥ ofCoeffs x) w i := by
  rw [evalForm_apply, coeffForm, map_sum, coeffVec_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, smul_eq_mul, Matrix.mulVec, dotProduct,
    coeffMatrix, Matrix.of_apply, coeffVec, ofCoeffs]

theorem exists_constant_formula {b r : ℕ} (U : Matrix (Fin b) (Fin r) (Series K X))
    (hU : ∀ u, U *ᵥ u = 0 → u = 0) :
    ∃ (F : Finset (List X)) (g : (F × Fin b → K) →ₗ[K] (Fin r → K)),
      ∀ u : Fin r → Series K X, coeffVec u [] = g (fun p => coeffVec (U *ᵥ u) p.1.1 p.2) := by
  classical
  let π₀ : (Fin r × List X → K) →ₗ[K] (Fin r → K) := LinearMap.pi fun j => LinearMap.proj (j, [])
  let Ψ : ∀ F : Finset (List X), (Fin r × List X → K) →ₗ[K] (F × Fin b → K) :=
    fun F => LinearMap.pi fun p => evalForm (coeffForm U p.1.1 p.2)
  let E : Finset (List X) → Submodule K (Fin r → K) := fun F => (LinearMap.ker (Ψ F)).map π₀
  have hmono : ∀ F F', F ⊆ F' → E F' ≤ E F := by
    intro F F' h e he
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp he
    refine Submodule.mem_map.mpr ⟨x, ?_, rfl⟩
    rw [LinearMap.mem_ker] at hx ⊢
    funext p
    exact congrFun hx (⟨p.1.1, h p.1.2⟩, p.2)
  have hex : ∃ n, ∃ F, Module.finrank K (E F) = n := ⟨_, ∅, rfl⟩
  obtain ⟨F₀, hF₀⟩ := Nat.find_spec hex
  have hmin : ∀ F, Nat.find hex ≤ Module.finrank K (E F) := fun F => Nat.find_min' hex ⟨F, rfl⟩
  have hstab : ∀ F, F₀ ⊆ F → E F = E F₀ := fun F h =>
    Submodule.eq_of_le_of_finrank_le (hmono _ _ h) (by rw [hF₀]; exact hmin F)
  have hbot : E F₀ = ⊥ := by
    by_contra hne
    obtain ⟨e₀, he₀, hne₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let φ : (List X × Fin b) ⊕ Fin r → Fin r × List X →₀ K :=
      Sum.elim (fun p => coeffForm U p.1 p.2) fun j => Finsupp.single (j, []) 1
    let β : (List X × Fin b) ⊕ Fin r → K := Sum.elim (fun _ => 0) e₀
    obtain ⟨x, hx⟩ := exists_solution φ β (fun s => by
      let F := F₀ ∪ s.image (Sum.elim Prod.fst fun _ => [])
      have he : e₀ ∈ E F := by rw [hstab F Finset.subset_union_left]; exact he₀
      obtain ⟨x, hx, hπ⟩ := Submodule.mem_map.mp he
      rw [LinearMap.mem_ker] at hx
      refine ⟨x, fun e hes => ?_⟩
      rcases e with ⟨w, i⟩ | j
      · have hw : w ∈ F := Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨Sum.inl (w, i), hes, rfl⟩)
        exact congrFun hx (⟨w, hw⟩, i)
      · show evalForm (Finsupp.single (j, []) 1) x = e₀ j
        rw [evalForm_apply, Finsupp.linearCombination_single, one_smul, ← hπ]
        rfl)
    have hu : U *ᵥ ofCoeffs x = 0 := by
      funext i
      ext w
      have := hx (Sum.inl (w, i))
      rw [show φ (Sum.inl (w, i)) = coeffForm U w i from rfl, evalForm_coeffForm] at this
      exact this
    have h0 := hU _ hu
    apply hne₀
    funext j
    have h1 : x (j, []) = e₀ j := by
      have := hx (Sum.inr j)
      rw [show φ (Sum.inr j) = Finsupp.single (j, []) 1 from rfl, evalForm_apply,
        Finsupp.linearCombination_single, one_smul] at this
      exact this
    have h2 : x (j, []) = ((ofCoeffs x) j).coeff [] := rfl
    rw [← h1, h2, h0]
    rfl
  obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le (Ψ F₀) π₀ (by
    intro x hx
    have h1 : π₀ x ∈ E F₀ := Submodule.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hbot, Submodule.mem_bot] at h1
    exact h1)
  refine ⟨F₀, g, fun u => ?_⟩
  have h1 := LinearMap.congr_fun hg (coeffs u)
  rw [LinearMap.comp_apply] at h1
  have h2 : Ψ F₀ (coeffs u) = fun p => coeffVec (U *ᵥ u) p.1.1 p.2 := by
    funext p
    show evalForm (coeffForm U p.1.1 p.2) (coeffs u) = _
    rw [evalForm_coeffForm]
    rfl
  rw [h2] at h1
  rw [h1]
  rfl

end Series

end B0176
