module

public import B0189.ProjectiveRank.Laws
public import B0189.ProjectiveRank.Monotone

@[expose] public section

noncomputable section

namespace B0189

open Statements Module

theorem complementProjectiveRank_le_of_subspaceCohomomorphism {G H : Graph}
    (h : SubspaceCohomomorphism G H) :
    complementProjectiveRank G ≤ complementProjectiveRank H := by
  rw [complementProjectiveRank_eq, complementProjectiveRank_eq]
  exact csInf_le_csInf (projectiveValues_bddBelow _) (projectiveValues_nonempty H.refl)
    (projectiveValues_subset h)

theorem one_mem_projectiveValues_edgeless : (1 : ℝ) ∈ projectiveValues (edgeless 1).rel := by
  have h := div_mem_projectiveValues (R := (edgeless 1).rel) (E := EuclideanSpace ℂ (Fin 1))
    one_pos (fun _ => ⊤) (fun _ => by simp) (fun v w h => (h (Fin.ext (by
      have hv := v.isLt
      have hw := w.isLt
      change v.val < 1 at hv
      change w.val < 1 at hw
      omega))).elim)
  simpa using h

theorem complementProjectiveRank_edgeless_one : complementProjectiveRank (edgeless 1) = 1 := by
  rw [complementProjectiveRank_eq]
  have : Nonempty (Fin (edgeless 1).n) := ⟨⟨0, Nat.one_pos⟩⟩
  exact le_antisymm (csInf_le (projectiveValues_bddBelow _) one_mem_projectiveValues_edgeless)
    (le_csInf ⟨1, one_mem_projectiveValues_edgeless⟩ fun c hc => one_le_of_mem_projectiveValues hc)

theorem projectiveValues_disjointUnion (G H : Graph) :
    projectiveValues (disjointUnion G H).rel = projectiveValues (sumRel G H) :=
  projectiveValues_ofRelation _ _ _

theorem projectiveValues_strongProduct (G H : Graph) :
    projectiveValues (strongProduct G H).rel =
      projectiveValues (fun x y : Fin G.n × Fin H.n => G.rel x.1 y.1 ∧ H.rel x.2 y.2) :=
  projectiveValues_ofRelation _ _ _

theorem complementProjectiveRank_disjointUnion (G H : Graph) :
    complementProjectiveRank (disjointUnion G H) =
      complementProjectiveRank G + complementProjectiveRank H := by
  have hne := projectiveValues_nonempty (disjointUnion G H).refl
  rw [projectiveValues_disjointUnion] at hne
  rw [complementProjectiveRank_eq, complementProjectiveRank_eq, complementProjectiveRank_eq,
    projectiveValues_disjointUnion]
  exact le_antisymm
    (csInf_le_add (projectiveValues_nonempty G.refl) (projectiveValues_nonempty H.refl)
      (projectiveValues_bddBelow _) fun a ha b hb => add_mem_projectiveValues_sumRel G H ha hb)
    (le_csInf hne fun c hc => le_of_mem_projectiveValues_sumRel G H hc)

theorem complementProjectiveRank_strongProduct (G H : Graph) :
    complementProjectiveRank (strongProduct G H) =
      complementProjectiveRank G * complementProjectiveRank H := by
  have hne := projectiveValues_nonempty (strongProduct G H).refl
  rw [projectiveValues_strongProduct] at hne
  rw [complementProjectiveRank_eq, complementProjectiveRank_eq, complementProjectiveRank_eq,
    projectiveValues_strongProduct]
  exact le_antisymm
    (csInf_le_mul (projectiveValues_nonempty G.refl) (projectiveValues_nonempty H.refl)
      (projectiveValues_bddBelow _) (fun _ ha => projectiveValues_nonneg ha)
      (fun _ hb => projectiveValues_nonneg hb)
      fun a ha b hb => mul_mem_projectiveValues_prod G H ha hb)
    (le_csInf hne fun c hc => le_of_mem_projectiveValues_prod G H hc)

theorem complementProjectiveRank_mem_asymptoticSpectrum :
    complementProjectiveRank ∈ asymptoticSpectrum EntanglementAssisted := by
  rw [asymptoticSpectrum, Set.mem_ofPred_eq]
  exact ⟨complementProjectiveRank_edgeless_one, complementProjectiveRank_disjointUnion,
    complementProjectiveRank_strongProduct, fun G H h =>
      complementProjectiveRank_le_of_subspaceCohomomorphism
        (subspaceCohomomorphism_of_entanglementAssisted h)⟩

theorem complementProjectiveRankSpectrum : ComplementProjectiveRankSpectrum :=
  ⟨complementProjectiveRank_mem_asymptoticSpectrum,
    fun _ _ h => subspaceCohomomorphism_of_entanglementAssisted h,
    fun _ _ h => complementProjectiveRank_le_of_subspaceCohomomorphism h⟩

end B0189

end
