module

public import B0075.Rank.Decomposition
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

namespace B0075

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem exists_projection (L : Finset (Module.Dual K V)) :
    ∃ (π : V →ₗ[K] V) (u : L → V), (∀ ℓ ∈ L, ∀ x, ℓ (π x) = 0) ∧
      (∀ x ∈ kernel L, π x = x) ∧ ∀ x, x = π x + ∑ ℓ : L, (ℓ : Module.Dual K V) x • u ℓ := by
  let Lm : V →ₗ[K] (L → K) := LinearMap.pi fun ℓ => (ℓ : Module.Dual K V)
  obtain ⟨g, hg⟩ := Lm.rangeRestrict.exists_rightInverse_of_surjective Lm.range_rangeRestrict
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have hLg : ∀ x, Lm (g' (Lm x)) = Lm x := by
    intro x
    have h1 : g' (Lm x) = g ⟨Lm x, LinearMap.mem_range_self Lm x⟩ :=
      congrArg (fun f => f ⟨Lm x, LinearMap.mem_range_self Lm x⟩) hg'
    have h2 := congrArg (fun f => (f ⟨Lm x, LinearMap.mem_range_self Lm x⟩ : L → K)) hg
    simp only [LinearMap.coe_comp, comp_apply, LinearMap.id_coe, id_eq] at h2
    rw [h1]
    exact h2
  refine ⟨LinearMap.id - g'.comp Lm, fun ℓ => g' (Pi.single ℓ (1 : K) : L → K), fun ℓ hℓ x => ?_,
    fun x hx => ?_, fun x => ?_⟩
  · have := congrFun (hLg x) ⟨ℓ, hℓ⟩
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, comp_apply,
      map_sub]
    exact sub_eq_zero.2 this.symm
  · have hL0 : Lm x = 0 := by
      funext ℓ
      exact hx ℓ.1 ℓ.2
    simp [hL0]
  · have hsum : Lm x = ∑ ℓ : L, (ℓ : Module.Dual K V) x • (Pi.single ℓ (1 : K) : L → K) := by
      funext ℓ'
      simp [Lm, Finset.sum_apply, Pi.single_apply]
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_comp, comp_apply]
    rw [hsum, map_sum]
    simp only [map_smul]
    abel

theorem IsMultilinearOn.comp_linear {d : ℕ} {B : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsMultilinearOn B f) (π : V →ₗ[K] V) :
    IsMultilinearOn B (fun h => f fun i => π (h i)) := by
  have e : ∀ (h : Fin d → V) (i : Fin d) (v : V),
      (fun j => π (update h i v j)) = update (fun j => π (h j)) i (π v) := by
    intro h i v
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  exact .mk (fun h h' hh => hf.eq_of_eqOn _ _ fun i hi => by rw [hh i hi])
    (fun h i hi a b => by rw [e h i, e h i, e h i, _root_.map_add, hf.map_add _ i hi])
    (fun h i hi c a => by rw [e h i, e h i, _root_.map_smul, hf.map_smul _ i hi])

theorem DecompOn.comp_linear {d : ℕ} {W W' : Set V} {T : (Fin d → V) → K} {N : ℕ}
    (hT : DecompOn W univ T N) (π : V →ₗ[K] V) (hπ : ∀ x ∈ W', π x ∈ W) :
    DecompOn W' univ (fun h => T fun i => π (h i)) N := by
  obtain ⟨ι, _, t, hc, ht, hT⟩ := hT
  refine ⟨ι, inferInstance, fun a => ⟨(t a).P, fun B h => (t a).f B fun i => π (h i), (t a).c⟩,
    hc, fun a => ⟨⟨(ht a).1.part, fun B hB => ((ht a).1.form B hB).comp_linear π⟩, (ht a).2⟩,
    fun h hh => ?_⟩
  show T (fun i => π (h i)) = _
  rw [hT _ fun i => hπ _ (hh i)]
  rfl

theorem IsSymmetricOn.comp_linear {d : ℕ} {B : Finset (Fin d)} {f : (Fin d → V) → K}
    (hf : IsSymmetricOn B f) (π : V →ₗ[K] V) :
    IsSymmetricOn B (fun h => f fun i => π (h i)) := fun σ hσ h => hf σ hσ (fun i => π (h i))

end B0075
