module

public import B0122.States.BasisState
public import B0122.States.BlockProduct
public import B0122.States.Relabel

@[expose] public section

namespace B0122

open B0077 hiding ampliation
open Matrix

variable {ι U : Type*} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U]

def blockFill (u : ι → U) (x : U) (d : {i // u i = x} → Fin 2) : ι → Fin 2 :=
  fun i => if h : u i = x then d ⟨i, h⟩ else 0

noncomputable def blockFactor (u : ι → U) (G : U → (ι → Fin 2) → ℂ) (x : U) :
    ({i // u i = x} → Fin 2) → ℂ :=
  fun d => G x (blockFill u x d)

def DependsOnBlocks (u : ι → U) (G : U → (ι → Fin 2) → ℂ) : Prop :=
  ∀ x c c', (∀ i, u i = x → c i = c' i) → G x c = G x c'

omit [Fintype ι] [DecidableEq ι] in
theorem blockProduct_blockFactor {u : ι → U} {G : U → (ι → Fin 2) → ℂ}
    (hG : DependsOnBlocks u G) :
    blockProduct u (blockFactor u G) = fun c => ∏ x, G x c := by
  funext c
  simp only [blockProduct, blockFactor]
  refine Finset.prod_congr rfl fun x _ => hG x _ _ fun i hi => ?_
  simp [blockFill, blockRestriction, hi]

theorem replicaOverlap_prod_of_dependsOnBlocks {u : ι → U} {G : U → (ι → Fin 2) → ℂ}
    (hG : DependsOnBlocks u G) (S T : Finset ι) (a b : ℝ) :
    replicaOverlap (fun c => ∏ x, G x c) S T a b =
      ∏ x, replicaOverlap (blockFactor u G x) (blockSet u S x) (blockSet u T x) a b := by
  rw [← blockProduct_blockFactor hG, replicaOverlap_blockProduct]

theorem star_dotProduct_prod_of_dependsOnBlocks {u : ι → U} {G : U → (ι → Fin 2) → ℂ}
    (hG : DependsOnBlocks u G) :
    star (fun c => ∏ x, G x c) ⬝ᵥ (fun c => ∏ x, G x c) =
      ∏ x, star (blockFactor u G x) ⬝ᵥ blockFactor u G x := by
  rw [← blockProduct_blockFactor hG, dotProduct_blockProduct]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype U] [Fintype κ] [DecidableEq κ] in
theorem blockFactor_eq_comp {u : ι → U} {G : U → (ι → Fin 2) → ℂ} {x : U}
    (e : κ ≃ {i // u i = x}) (F : (κ → Fin 2) → ℂ)
    (hF : ∀ c, G x c = F (fun m => c (e m).1)) :
    blockFactor u G x ∘ configurationEquiv e = F := by
  funext d
  simp only [Function.comp_apply, blockFactor, hF]
  congr 1
  funext m
  simp [blockFill, (e m).2, configurationEquiv_apply]

omit [Fintype U] in
theorem replicaOverlap_blockFactor_eq {u : ι → U} {G : U → (ι → Fin 2) → ℂ} {x : U}
    (e : κ ≃ {i // u i = x}) (F : (κ → Fin 2) → ℂ)
    (hF : ∀ c, G x c = F (fun m => c (e m).1)) (S T : Finset ι) (a b : ℝ) :
    replicaOverlap (blockFactor u G x) (blockSet u S x) (blockSet u T x) a b =
      replicaOverlap F (Finset.univ.filter fun m => (e m).1 ∈ S)
        (Finset.univ.filter fun m => (e m).1 ∈ T) a b := by
  rw [← replicaOverlap_comp e, blockFactor_eq_comp e F hF]
  congr 1
  · ext m
    simp [mem_regionPreimage]
  · ext m
    simp [mem_regionPreimage]

omit [Fintype U] in
theorem star_dotProduct_blockFactor_eq {u : ι → U} {G : U → (ι → Fin 2) → ℂ} {x : U}
    (e : κ ≃ {i // u i = x}) (F : (κ → Fin 2) → ℂ)
    (hF : ∀ c, G x c = F (fun m => c (e m).1)) :
    star (blockFactor u G x) ⬝ᵥ blockFactor u G x = star F ⬝ᵥ F := by
  rw [← blockFactor_eq_comp e F hF]
  simp only [dotProduct, Pi.star_apply, Function.comp_apply]
  exact ((configurationEquiv e).sum_comp fun c => star (blockFactor u G x c) *
    blockFactor u G x c).symm

end B0122
