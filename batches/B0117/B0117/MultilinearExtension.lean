module

public import B0117.TwoBlockLabelling
public import B0117.PartitionRank
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.Multilinear.DFinsupp

@[expose] public section

namespace B0117

open B0055

open Finset Function

open scoped Classical

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d : ℕ} {I : Type}

noncomputable def multilinearExtension (bV : Module.Basis I K V) (B : Finset (Fin d))
    (c : (B → I) → K) : (B → V) →ₘₗ[K] K :=
  (MultilinearMap.fromDFinsuppEquiv (M := fun (_ : B) (_ : I) => K) (fun _ : B => I)
      (RingHom.id K) (fun p => c p • MultilinearMap.mkPiRing K B (1 : K))).compLinearMap
    fun _ => (finsuppLequivDFinsupp K).toLinearMap ∘ₗ bV.repr.toLinearMap

theorem multilinearExtension_basis (bV : Module.Basis I K V) (B : Finset (Fin d))
    (c : (B → I) → K) (v : B → I) :
    multilinearExtension bV B c (fun i => bV (v i)) = c v := by
  simp [multilinearExtension, MultilinearMap.compLinearMap_apply, Finsupp.toDFinsupp_single]

theorem multilinearExtension_isMultilinearOn (bV : Module.Basis I K V) (B : Finset (Fin d))
    (c : (B → I) → K) :
    IsMultilinearOn B (fun h : Fin d → V => multilinearExtension bV B c (fun i => h i)) :=
  IsMultilinearOn.of_multilinearMap B _

theorem multilinearExtension_apply_of_eq (bV : Module.Basis I K V) {B : Finset (Fin d)}
    (c : (B → I) → K) (v : B → I) {h : Fin d → V} (hh : ∀ i : B, h i = bV (v i)) :
    multilinearExtension bV B c (fun i => h i) = c v := by
  rw [show (fun i : B => h i) = fun i => bV (v i) from funext hh]
  exact multilinearExtension_basis bV B c v

theorem eq_of_basis (bV : Module.Basis I K V) {f g : (Fin d → V) → K}
    (hf : IsMultilinearOn univ f) (hg : IsMultilinearOn univ g)
    (hfg : ∀ u : Fin d → I, f (fun i => bV (u i)) = g (fun i => bV (u i))) (h : Fin d → V) :
    f h = g h := by
  have := Module.Basis.ext_multilinear (f := hf.toMultilinearMapUniv)
    (g := hg.toMultilinearMapUniv) (fun _ => bV) hfg
  exact DFunLike.congr_fun this h

theorem isMultilinearOn_mul_compl {S : Finset (Fin d)} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {f g : (Fin d → V) → K} (hf : IsMultilinearOn S f) (hg : IsMultilinearOn Sᶜ g) :
    IsMultilinearOn univ (fun h => f h * g h) := by
  have hne : S ≠ Sᶜ := ne_compl_of_nonempty hS
  refine (IsMultilinearOn.prod (isPartition_pair hS hSc)
    (F := fun B => if B = S then f else g) fun B hB => ?_).congr fun h => ?_
  · rcases mem_insert.1 hB with rfl | hB
    · simp only [↓reduceIte]; exact hf
    · rw [mem_singleton.1 hB]; simp only [hne.symm, ↓reduceIte]; exact hg
  · rw [prod_pair hne]
    simp [hne.symm]

end B0117
