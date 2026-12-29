module

public import B0176.Series.PrincipalSeries
public import B0183.Series.ExtensionRank

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open LinearMap Module

universe u v w

variable {k : Type u} [Field k] {X : Type w} {a c l : ℕ}

def rightQuotientSpace (M : Set (Fin a → Series k X)) : Set (Fin a → Series k X) :=
  {y | coeffVec y [] = 0 ∧ ∀ x, (fun i => rightQuotient x (y i)) ∈ M}

theorem exists_independent_columns (F : Mat (Series k X) a c)
    (M : Set (Fin a → Series k X)) (hm : ∀ y ∈ M, ∀ b : k, (fun i => y i * C b) ∈ M)
    (hf : ∀ j, (fun i => F i j) ∈ M) (hp : 0 < innerRank F) :
    ∃ (l : ℕ) (u : Fin l → Fin a → Series k X), innerRank F ≤ l ∧
      (∀ j, u j ∈ M) ∧ IndependentModulo (rightQuotientSpace M) u := by
  classical
  by_contra hn
  have hmul : ∀ {y}, y ∈ rightQuotientSpace M → ∀ b : k,
      (fun i => y i * C b) ∈ rightQuotientSpace M := by
    intro y hy b
    refine ⟨funext fun i => ?_, fun x => ?_⟩
    · change (y i * C b).coeff [] = 0
      rw [coeff_mul_C, show (y i).coeff [] = 0 from congrFun hy.1 i, zero_mul]
    · have he : (fun i => rightQuotient x (y i * C b)) =
          fun i => rightQuotient x (y i) * C b := by
        funext i
        ext w
        rw [coeff_rightQuotient, coeff_mul_C, coeff_mul_C, coeff_rightQuotient]
      rw [he]
      exact hm _ (hy.2 x) b
  have hrel : ∀ {l : ℕ} (u : Fin l → Fin a → Series k X), (∀ j, u j ∈ M) →
      innerRank F - 1 < l → ∃ d ≠ (0 : Fin l → k),
        (fun i => ∑ j, u j i * C (d j)) ∈ rightQuotientSpace M := by
    intro l u hu hl
    by_contra! h
    exact hn ⟨l, u, by omega, hu, fun d hd => Classical.byContradiction fun hne => h d hne hd⟩
  obtain ⟨r, U, hr, hgen⟩ := exists_generators_of_relations hmul (fun h => h) hrel
  choose v hv using fun j => hgen _ (hf j)
  have he : innerRank F ≤ r := innerRank_le_of_eq_mul U (Matrix.of fun i j => v j i)
    (Matrix.ext fun i j => congrFun (hv j) i)
  omega

variable [Fintype X] {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ψ : Series k X →+* Module.End k V) (hψ : ∀ s z, ψ (C s) z = s • z)
  (A : Mat (Series k X) a c) (j : Fin l → Fin c)

def columnAction (y : Fin a → Series k X) : V →ₗ[k] (Fin a → V) :=
  LinearMap.pi fun i => ψ (y i)

def columnActionMod (y : Fin a → Series k X) :
    V →ₗ[k] ((Fin a → V) ⧸ range (operatorMatrixMap (A.map ψ))) :=
  (range (operatorMatrixMap (A.map ψ))).mkQ ∘ₗ columnAction ψ y

include hψ in
omit [FiniteDimensional k V] in
theorem range_columnActionMod_le (d : ker (constantMap A j)) (x : X) :
    range (columnActionMod ψ A
      (fun i => rightQuotient x (∑ r, A i (j r) * C (d.val r)))) ≤
        range ((quotientActionMod ψ A j).flip d) := by
  classical
  rintro _ ⟨z, rfl⟩
  refine ⟨Pi.single x z, ?_⟩
  apply congrArg (range (operatorMatrixMap (A.map ψ))).mkQ
  funext i
  change quotientAction ψ A j (Pi.single x z) d.val i =
    ψ (rightQuotient x (∑ r, A i (j r) * C (d.val r))) z
  have he : rightQuotient x (∑ r, A i (j r) * C (d.val r)) =
      ∑ r, rightQuotient x (A i (j r)) * C (d.val r) := by
    ext w
    simp [coeff_sum, coeff_rightQuotient, coeff_mul_C]
  rw [quotientAction_apply, he, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, map_mul, mul_apply_eq_comp, hψ, map_smul]
  · intro y _ hy
    rw [Pi.single_eq_of_ne hy, map_zero]

theorem exists_column_relation (t : ℕ)
    (h : ∀ z : Fin t → X → V, finrank k (range (operatorMatrixMap
        (A.map (triangularExtension ψ hψ (extensionColumns z))))) <
      finrank k (range (operatorMatrixMap (A.map ψ))) + t * l) :
    ∃ d ≠ (0 : Fin l → k), let y := fun i => ∑ r, A i (j r) * C (d r)
      coeffVec y [] = 0 ∧ ∀ x, finrank k (range (columnActionMod ψ A
        (fun i => rightQuotient x (y i)))) ≤ l * l + t * l := by
  have hn : ¬ ∀ d ≠ (0 : ker (constantMap A j)), l * l + t * l <
      finrank k (range ((quotientActionMod ψ A j).flip d)) := by
    intro he
    obtain ⟨z, hz⟩ := exists_triangularExtension ψ hψ A j t he
    exact (h z).not_ge hz
  push Not at hn
  obtain ⟨d, hd, he⟩ := hn
  refine ⟨d.val, fun hz => hd (Subtype.ext hz), funext fun i => ?_, fun x =>
    (Submodule.finrank_mono (range_columnActionMod_le ψ hψ A j d x)).trans he⟩
  have h0 := congrFun (mem_ker.mp d.property) i
  simpa [constantMap_apply, coeffVec, coeff_sum, coeff_mul_C] using h0

end B0183.Series
