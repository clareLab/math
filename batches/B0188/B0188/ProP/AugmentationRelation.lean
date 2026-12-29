module

public import B0188.ProP.PolynomialCombination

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

variable [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type*} {Q : Type*} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f} [CompactSpace f.ker]
  {hp : (p : k) ∈ (⊥ : Ideal k)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}
  (D : FoxDerivatives f t he hp hG b)

omit [T2Space G] in
theorem completedLimit_eq_zero {F : Filter ι} (φ : Dual k (ι → k))
    (hφ : ∀ y, (∀ᶠ i in F, y i = 0) → φ y = 0) (x : ι → A)
    (hx : ∀ U, ∀ᶠ i in F, quotientEvaluation k U (x i) = 0) :
    completedLimit φ x = 0 := by
  refine Subtype.ext (funext fun U => ?_)
  have h := linearLimit_mem φ hφ (fun i => quotientEvaluation k U (x i)) ⊥
    ((hx U).mono fun _ e => by rw [Submodule.mem_bot]; exact e)
  rw [Submodule.mem_bot] at h
  exact h

theorem exists_augmentation_relation [CharP k p] {l : ℕ} {F : Filter ι} [F.NeBot]
    {r : ℝ} (hu : ∀ U, integralRank M U ≤ r)
    (ha : ∀ η : ℝ, 0 < η → ∃ U, r - η ≤ integralRank M U)
    (y : Fin l → Fin a → A) (d : ι → Fin l → k) (v : ι → Fin a → A)
    (hd : ∀ i, d i ≠ 0)
    (hv : ∀ i, v i - ∑ j, d i j • y j ∈ augmentationSpan (rankColumns M r))
    (h₀ : ∀ U, ∀ j, ∀ᶠ i in F, quotientEvaluation k U (D.proj (v i j)) = 0)
    (h₁ : ∀ x : X, ∀ U, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in F, integralRank (adjoinColumn M (fun j => D.deriv x (v i j))) U ≤ r + ε) :
    ∃ c : Fin l → k, c ≠ 0 ∧ ∑ j, c j • y j ∈ closedAugmentationSpan (rankColumns M r) := by
  classical
  have hn : ∃ j, ¬ ∀ᶠ i in F, d i j = 0 := by
    by_contra! h
    obtain ⟨i, hi⟩ := (eventually_all.mpr h).exists
    exact hd i (funext hi)
  obtain ⟨j, hj⟩ := hn
  obtain ⟨φ, hφ, hφ'⟩ := exists_linearForm_of_not_eventually_zero (fun i => d i j) hj
  let c := fun j => φ (fun i => d i j)
  let w := fun j => completedLimit φ (fun i => v i j)
  have hw : w ∈ closedAugmentationSpan (rankColumns M r) := by
    apply mem_closedAugmentationSpan_of_deriv _ D
    · intro u
      unfold w
      rw [D.continuous_proj.completedLimit_map]
      exact completedLimit_eq_zero φ hφ' _ (fun U => h₀ U u)
    · intro x U
      have hh := integralRank_completedLimit M hG hu ha φ hφ'
        (fun i u => D.deriv x (v i u)) (h₁ x) U
      simp only [w, (D.continuous_deriv x).completedLimit_map]
      exact hh
  refine ⟨c, fun e => hφ (congrFun e j), ?_⟩
  have hv' := completedLimit_mem_closedAugmentationSpan _ φ _ hv
  have heq : (fun u => completedLimit φ (fun i => (v i - ∑ j, d i j • y j) u)) =
      w - ∑ j, c j • y j := by
    funext u
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, completedLimit_sub]
    rw [completedLimit_sum φ Finset.univ (fun j i => d i j • y j u)]
    simp only [completedLimit_smul, c, w]
  rw [heq] at hv'
  simpa using (closedAugmentationSpan (rankColumns M r)).sub_mem hw hv'

end B0188
