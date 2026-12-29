module

public import B0058.Structure.Lifting

@[expose] public section

namespace B0058

open Finset Function

namespace Nilspace

universe u

theorem eq_of_isStep_zero {X : Type*} {N : Nilspace X} (h : N.IsStep 0) (x y : X) : x = y := by
  classical
  have h1 := h (fun v => if v = 1 then y else x) (N.ergodic _) (fun _ => x) (N.ergodic _)
    (fun v hv => by simp [hv])
  have := congrFun h1 1
  exact (by simpa using this : y = x).symm

theorem exists_isPolynomialMap_eq : ∀ (k : ℕ) {X : Type u} (N : Nilspace X), N.IsStep k →
    ∀ {n : ℕ} {c : (Fin n → Fin 2) → X}, c ∈ N.cube n →
      ∃ g : (Fin n → ℤ) → X, N.IsPolynomialMap g ∧ ∀ v, g (fun i => ((v i : ℕ) : ℤ)) = c v
  | 0, X, N, hk, n, c, _ => ⟨fun _ => c 0, fun _ _ _ => mem_cubeOn_fin.1 (const_mem_cubeOn _),
      fun _ => eq_of_isStep_zero hk _ _⟩
  | m + 1, X, N, hk, n, c, hc => by
    classical
    obtain ⟨b, hb, hbc⟩ := exists_isPolynomialMap_eq m (N.factor m) (factor_isStep m)
      (c := N.factorMap m ∘ c) ⟨c, hc, rfl⟩
    obtain ⟨g', hg', hg'b⟩ := exists_lift hk hb
    have hcube : (fun v => g' (fun i => ((v i : ℕ) : ℤ))) ∈ N.cubeOn (Fin n) := by
      convert hg'.mem_cubeOn 0 (fun j => unitVector j) using 1
      funext v
      rw [cast_vertex_eq_parallelepiped]
    have hrel : ∀ v, N.Rel m (g' (fun i => ((v i : ℕ) : ℤ))) (c v) := fun v =>
      rel_of_factorMap_eq ((hg'b _).trans (hbc v))
    obtain ⟨a, ha, hda⟩ := isDegreeLT_difference (hk := hk) hcube (mem_cubeOn_fin.2 hc) hrel
    refine ⟨fun x => (∑ S, (∏ i ∈ S, x i) • a S) +ᵥ g' x, fun m' x h => ?_, fun v => ?_⟩
    · rw [← mem_cubeOn_fin]
      refine vadd_mem_of_isDegreeLT (hg'.mem_cubeOn x h) ?_
      refine IsDegreeLT.sum _ fun S _ => ?_
      by_cases hS : m + 2 ≤ S.card
      · simpa [ha S hS] using IsDegreeLT.zero (ι := Fin m') (A := N.StructureGroup m hk) (m + 2)
      · have h1 := (IsDegreeLT.prod S fun i _ => isDegreeLT_two_parallelepiped_apply x h i).smul
          (IsDegreeLT.const (ι := Fin m') (a S))
        exact h1.mono (by omega)
    · simp only
      have hD : (∑ S, (∏ i ∈ S, ((v i : ℕ) : ℤ)) • a S) = monomialSum a v := by
        unfold monomialSum
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h : ∀ i ∈ S, v i = 1
        · rw [ite_eq_left h, Finset.prod_eq_one (fun i hi => by simp [h i hi]), one_smul]
        · rw [ite_eq_right h]
          obtain ⟨i, hi, hne⟩ : ∃ i ∈ S, v i ≠ 1 := by
            by_contra h'
            simp only [not_exists, not_and, not_not] at h'
            exact h h'
          rw [Finset.prod_eq_zero hi (by rw [(fin_two_cases _).resolve_right hne]; rfl),
            zero_smul]
      rw [hD, ← hda v, difference_vadd (hrel v)]

variable {X : Type*} {N : Nilspace X}

theorem isWeaklyHomogeneousInDimension_of_isHomogeneous {p : ℕ} (hp : 2 ≤ p) {k : ℕ}
    (hk : N.IsStep k) (h : N.IsHomogeneous p) (n : ℕ) : N.IsWeaklyHomogeneousInDimension p n := by
  have : NeZero p := ⟨by omega⟩
  intro c hc
  obtain ⟨g, hg, hgc⟩ := exists_isPolynomialMap_eq k N hk hc
  refine ⟨fun y => g (fun i => ((y i).val : ℤ)), ?_, fun v => ?_⟩
  · rw [isMorphism_degree_one_iff, isPolynomialMap_zmod_iff]
    exact isHomogeneous_iff.1 h n g hg
  · rw [← hgc v]
    show g (fun i => (((v i : ℕ) : ZMod p).val : ℤ)) = g (fun i => ((v i : ℕ) : ℤ))
    congr 1
    funext i
    have hlt : (v i : ℕ) < p := by have := (v i).isLt; omega
    simp [ZMod.val_natCast_of_lt hlt]

end Nilspace

end B0058
