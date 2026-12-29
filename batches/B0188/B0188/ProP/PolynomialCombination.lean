module

public import B0188.ProP.AugmentationSpan

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c)
  {ι : Type w}

local notation "A" => completedGroupAlgebra G k

variable {l : ℕ}

def lastCoordinates (k : Type u) [Field k] (c l : ℕ) :
    (Fin l → k) →ₗ[k] Fin (c + l) → k where
  toFun x := Fin.append 0 x
  map_add' x y := by
    funext j
    cases j using Fin.addCases <;> simp
  map_smul' a x := by
    funext j
    cases j using Fin.addCases <;> simp

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem sum_lastCoordinates (y : Fin l → Fin a → A) (d : Fin l → k) (i : Fin a) :
    (∑ j, adjoinColumns M y i j * (lastCoordinates k c l d j • (1 : A))) =
      (∑ j, d j • y j) i := by
  rw [Fin.sum_univ_add, Finset.sum_apply]
  simp [adjoinColumns, lastCoordinates]

theorem polynomialCombination_sub_mem {r : ℝ} (y : Fin l → Fin a → A)
    (hy : ∀ i, y i ∈ rankColumns M r)
    (g : G) {n : ℕ} (d : Fin (n + 1) → Fin l → k) :
    let z := groupElement k g - 1
    let B := adjoinColumns M y
    (fun i => ∑ j, B i j * sectionPolynomial (lastCoordinates k c l) z d j) -
      (∑ j, d 0 j • y j) ∈ augmentationSpan (rankColumns M r) := by
  intro z B
  let P := sectionPolynomial (lastCoordinates k c l) z (d ∘ Fin.succ)
  let v := fun j i => B i j * P j * z
  have he : (fun i => ∑ j, B i j * sectionPolynomial (lastCoordinates k c l) z d j) -
      (∑ j, d 0 j • y j) = ∑ j, v j := by
    funext i
    rw [Pi.sub_apply, ← sum_lastCoordinates M y, Finset.sum_apply]
    simp only [sectionPolynomial_succ, mul_add, Finset.sum_add_distrib, add_sub_cancel_left,
      v, B, P, mul_assoc]
  rw [he]
  refine Submodule.sum_mem _ fun j _ => ?_
  cases j using Fin.addCases with
  | left j =>
    have hz : P (Fin.castAdd l j) = 0 := by
      simp [P, sectionPolynomial, lastCoordinates]
    have hv : v (Fin.castAdd l j) = 0 := by funext i; simp [v, hz]
    rw [hv]
    exact zero_mem _
  | right j =>
    refine Submodule.subset_span ⟨_, mul_mem_rankColumns M (hy j) (P (Fin.natAdd c j)), g, ?_⟩
    funext i
    simp [v, B, adjoinColumns, z]

theorem completedLimit_smul (φ : Dual k (ι → k)) (x : A) (d : ι → k) :
    completedLimit φ (fun i => d i • x) = φ d • x := by
  refine Subtype.ext (funext fun U => ?_)
  change quotientEvaluation k U (completedLimit φ _) = quotientEvaluation k U (φ d • x)
  rw [quotientEvaluation_completedLimit, map_smul]
  simp only [map_smul]
  apply (Module.evalEquiv k _).injective
  apply LinearMap.ext
  intro f
  simp only [evalEquiv_apply, Dual.eval_apply, dual_linearLimit, map_smul, smul_eq_mul,
    LinearMap.smul_apply]
  have h := map_smul φ (f (quotientEvaluation k U x)) d
  simp only [smul_eq_mul] at h
  simp only [mul_comm _ (f (quotientEvaluation k U x))]
  exact h

theorem completedLimit_sub (φ : Dual k (ι → k)) (x y : ι → A) :
    completedLimit φ (fun i => x i - y i) = completedLimit φ x - completedLimit φ y := by
  apply eq_sub_iff_add_eq.mpr
  rw [← completedLimit_add]
  simp

end B0188
