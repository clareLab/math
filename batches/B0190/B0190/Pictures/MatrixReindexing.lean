module

public import B0190.Pictures.UnlabelledReadings

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Matrix Statements.Diagram

variable {V I k : Type*} {J K : Type} [Field k] [Fintype V] [DecidableEq V]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] [Fintype I]
  {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}
  (a : Configurations d (J → V × Fin N) D ≃ Fin D)
  (b : Configurations d (K → V × Fin N) D ≃ Fin D) (e : J ≃ K)

def reindexEdges : Equiv.Perm (Fin D) :=
  (b.symm.trans (mapConfigurations d D (Equiv.arrowCongr e.symm (Equiv.refl _)))).trans a

omit [DecidableEq V] in
theorem reindexEdges_apply (x : Fin D) :
    a.symm (reindexEdges a b e x) =
      mapConfigurations d D (Equiv.arrowCongr e.symm (Equiv.refl _)) (b.symm x) :=
  a.symm_apply_apply _

omit [DecidableEq V] in
theorem reindexEdges_eq (x y : Fin D) :
    x = reindexEdges a b e y ↔
      (∀ j, (a.symm x).1.1 j = (b.symm y).1.1 (e j)) ∧
        (a.symm x).1.2 = (b.symm y).1.2 ∧ (a.symm x).2.val = (b.symm y).2.val := by
  rw [← a.symm.injective.eq_iff, reindexEdges_apply]
  constructor
  · intro h
    exact ⟨congrFun (congrArg (fun q => q.1.1) h), congrArg (fun q => q.1.2) h,
      congrArg (fun q => q.2.val) h⟩
  · rintro ⟨hx, hy, hz⟩
    exact copies_ext D _ _ (Prod.ext (funext hx) hy) hz

omit [DecidableEq V] in
theorem reindexEdges_symm : (reindexEdges a b e)⁻¹ = reindexEdges b a e.symm := by
  apply Equiv.ext
  intro x
  apply (reindexEdges_eq b a e.symm _ _).mpr
  obtain ⟨h, ht, hc⟩ := (reindexEdges_eq a b e x ((reindexEdges a b e)⁻¹ x)).mp
    (Equiv.apply_symm_apply _ _).symm
  exact ⟨fun j => by simpa using (h (e.symm j)).symm, ht.symm, hc.symm⟩

omit [DecidableEq V] in
theorem tensorCoordinates_reindex (x y : Fin D) :
    (tensorCoordinates a (reindexEdges a b e x)).2 =
        (tensorCoordinates a (reindexEdges a b e y)).2 ↔
    (tensorCoordinates b x).2 = (tensorCoordinates b y).2 := by
  let f := reindexEdges a b e
  have aux {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
      (u : Configurations d (J → V × Fin N) D ≃ Fin D)
      (v : Configurations d (K → V × Fin N) D ≃ Fin D) (g : J ≃ K) (z w : Fin D)
      (hh : (tensorCoordinates v z).2 = (tensorCoordinates v w).2) :
      (tensorCoordinates u (reindexEdges u v g z)).2 =
        (tensorCoordinates u (reindexEdges u v g w)).2 := by
    have hh₁ : (fun i => ((v.symm z).1.1 i).2) = (fun i => ((v.symm w).1.1 i).2) :=
      congrArg Prod.fst hh
    have hh₂ : (v.symm z).1.2 = (v.symm w).1.2 :=
      (levelCoordinates d).injective (congrArg (fun q => q.2.1) hh)
    have hh₃ : (v.symm z).2.val = (v.symm w).2.val := congrArg (fun q => q.2.2.val) hh
    refine Prod.ext ?_ (copies_ext D _ _ ?_ ?_)
    · funext i
      change ((u.symm (reindexEdges u v g z)).1.1 i).2 =
        ((u.symm (reindexEdges u v g w)).1.1 i).2
      rw [reindexEdges_apply, reindexEdges_apply]
      exact congrFun hh₁ (g i)
    · change levelCoordinates d (u.symm (reindexEdges u v g z)).1.2 =
        levelCoordinates d (u.symm (reindexEdges u v g w)).1.2
      rw [reindexEdges_apply, reindexEdges_apply]
      exact congrArg (levelCoordinates d) hh₂
    · change (u.symm (reindexEdges u v g z)).2.val = (u.symm (reindexEdges u v g w)).2.val
      rw [reindexEdges_apply, reindexEdges_apply]
      exact hh₃
  refine ⟨fun h => ?_, aux a b e x y⟩
  have ht := aux b a e.symm (f x) (f y) h
  rw [← reindexEdges_symm] at ht
  simpa [f] using ht

theorem edgeRepresentation_reindex (A : K → GL V k) :
    edgeRepresentation a (A ∘ e) * (pmatHom k).toHomUnits (reindexEdges a b e) =
      (pmatHom k).toHomUnits (reindexEdges a b e) * edgeRepresentation b A := by
  let σ := reindexEdges a b e
  have hh : edgeRepresentation b A =
      (pmatHom k).toHomUnits σ⁻¹ * edgeRepresentation a (A ∘ e) * (pmatHom k).toHomUnits σ := by
    apply Units.ext
    ext x y
    rw [permutation_conjugate_entry]
    change (amplification (tensorCoordinates b) (tensorRepresentation A)).val x y =
      (amplification (tensorCoordinates a) (tensorRepresentation (A ∘ e))).val (σ x) (σ y)
    rw [amplification_apply, amplification_apply]
    have he := tensorCoordinates_reindex a b e x y
    split_ifs with h h' <;> try tauto
    · rw [tensorRepresentation_apply, tensorRepresentation_apply, ← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hv (z) : (tensorCoordinates a (σ z)).1 j = (tensorCoordinates b z).1 (e j) :=
        congrArg Prod.fst (((reindexEdges_eq a b e (σ z) z).mp rfl).1 j)
      rw [hv, hv]
      rfl
  rw [hh, map_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

end

end B0190
