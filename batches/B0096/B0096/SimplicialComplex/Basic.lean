module

public import B0096.ArtinGroup.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Defs

@[expose] public section

namespace B0096

open Pointwise

section Complexes

variable {V : Type} [DecidableEq V] {Γ : Type} [Group Γ] [MulAction Γ V]

def subdivisionGraph (L : AbstractSimplicialComplex V) : SimpleGraph L.faces where
  Adj s t := s.1 ⊂ t.1 ∨ t.1 ⊂ s.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun s h => by rcases h with h | h <;> exact lt_irrefl s.1 h⟩

def IsInvariant (Γ : Type) [Group Γ] [MulAction Γ V] (L : AbstractSimplicialComplex V) : Prop :=
  ∀ (g : Γ) (s : Finset V), s ∈ L.faces → g • s ∈ L.faces

def subdivisionAut (L : AbstractSimplicialComplex V) (hL : IsInvariant Γ L) :
    Γ →* (subdivisionGraph L ≃g subdivisionGraph L) where
  toFun g :=
    { toFun := fun s => ⟨g • s.1, hL g s.1 s.2⟩
      invFun := fun s => ⟨g⁻¹ • s.1, hL g⁻¹ s.1 s.2⟩
      left_inv := fun s => Subtype.ext (inv_smul_smul g s.1)
      right_inv := fun s => Subtype.ext (smul_inv_smul g s.1)
      map_rel_iff' := by
        intro s t
        have key : ∀ a b : Finset V, g • a ⊂ g • b ↔ a ⊂ b := fun a b => by
          simp only [ssubset_iff_subset_not_subset, Finset.smul_finset_subset_smul_finset_iff]
        exact or_congr (key _ _) (key _ _) }
  map_one' := RelIso.ext fun s => Subtype.ext (one_smul Γ s.1)
  map_mul' g h := RelIso.ext fun s => Subtype.ext (mul_smul g h s.1)

def artinAction (L : AbstractSimplicialComplex V) (hL : IsInvariant Γ L) :
    Γ →* MulAut (RightAngledArtinGroup (subdivisionGraph L)) :=
  RightAngledArtinGroup.autHom.comp (subdivisionAut L hL)

def OrderedSimplex (L : AbstractSimplicialComplex V) (n : ℕ) : Type :=
  {f : Fin (n + 1) → V // ∃ s ∈ L.faces, ∀ i, f i ∈ s}

def OrderedSimplex.face {L : AbstractSimplicialComplex V} {n : ℕ} (i : Fin (n + 2))
    (f : OrderedSimplex L (n + 1)) : OrderedSimplex L n :=
  ⟨f.1 ∘ i.succAbove, by
    obtain ⟨s, hs, h⟩ := f.2
    exact ⟨s, hs, fun j => h _⟩⟩

def orbitSetoid (L : AbstractSimplicialComplex V) (Λ : Subgroup Γ) (n : ℕ) :
    Setoid (OrderedSimplex L n) where
  r f f' := ∃ g ∈ Λ, ∀ i, g • f.1 i = f'.1 i
  iseqv :=
    { refl := fun f => ⟨1, Λ.one_mem, fun i => one_smul Γ _⟩
      symm := fun ⟨g, hg, h⟩ => ⟨g⁻¹, Λ.inv_mem hg, fun i => by rw [← h i, inv_smul_smul]⟩
      trans := fun ⟨g, hg, h⟩ ⟨g', hg', h'⟩ =>
        ⟨g' * g, Λ.mul_mem hg' hg, fun i => by rw [mul_smul, h i, h' i]⟩ }

abbrev QuotientSimplex (L : AbstractSimplicialComplex V) (Λ : Subgroup Γ) (n : ℕ) : Type :=
  Quotient (orbitSetoid L Λ n)

def QuotientSimplex.face {L : AbstractSimplicialComplex V} {Λ : Subgroup Γ} {n : ℕ}
    (i : Fin (n + 2)) : QuotientSimplex L Λ (n + 1) → QuotientSimplex L Λ n :=
  Quotient.map (OrderedSimplex.face i) fun _ _ ⟨g, hg, h⟩ => ⟨g, hg, fun _ => h _⟩

noncomputable def quotientBoundary (k : Type) [Field k] (L : AbstractSimplicialComplex V)
    (Λ : Subgroup Γ) (n : ℕ) :
    (QuotientSimplex L Λ (n + 1) →₀ k) →ₗ[k] (QuotientSimplex L Λ n →₀ k) :=
  Finsupp.linearCombination k fun σ =>
    ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • Finsupp.single (QuotientSimplex.face i σ) 1

noncomputable def quotientCycles (k : Type) [Field k] (L : AbstractSimplicialComplex V)
    (Λ : Subgroup Γ) : (n : ℕ) → Submodule k (QuotientSimplex L Λ n →₀ k)
  | 0 => ⊤
  | m + 1 => LinearMap.ker (quotientBoundary k L Λ m)

noncomputable def quotientBetti (k : Type) [Field k] (L : AbstractSimplicialComplex V)
    (Λ : Subgroup Γ) (n : ℕ) : ℕ :=
  Module.finrank k ((quotientCycles k L Λ n).map (LinearMap.range (quotientBoundary k L Λ n)).mkQ)

end Complexes

end B0096
