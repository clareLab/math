module

public import B0060.BI.Main
public import B0060.Separation.Conjugation
public import B0060.Separation.Cuntz
public import B0060.Separation.Direct
public import B0060.Separation.NoTrace
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0060

open Statements Matrix
open scoped ComplexOrder

universe u

theorem isSolution_map {I : ConstraintSystem} {S T : Type*} [Ring S] [StarRing S] [Ring T]
    [StarRing T] (φ : S →+* T) (hφ : ∀ x, φ (star x) = star (φ x))
    {p : (x : I.V) → I.D x → S} (hp : IsSolution I p) :
    IsSolution I (fun x a => φ (p x a)) := by
  refine ⟨fun x a => ⟨?_, ?_⟩, fun x => ?_, fun γ i j a b => (hp.2.2.1 γ i j a b).map φ,
    fun γ t ht => ?_⟩
  · show φ (p x a) * φ (p x a) = φ (p x a)
    rw [← map_mul, (hp.1 x a).isIdempotentElem.eq]
  · show star (φ (p x a)) = φ (p x a)
    rw [← hφ, (hp.1 x a).isSelfAdjoint.star_eq]
  · show ∑ a, φ (p x a) = 1
    rw [← map_sum, hp.2.1 x, map_one]
  · have h := congrArg φ (hp.2.2.2 γ t ht)
    rw [map_zero, map_list_prod, List.map_ofFn] at h
    exact h

section Blocks

variable {B : Type*} [Ring B] [StarRing B]

noncomputable def blockHom :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) B) →+* CStarMatrix (Fin 6) (Fin 6) B :=
  (CStarMatrix.ofMatrixRingEquiv (n := Fin 6) (A := B)).toRingHom.comp
    ((reindexRingEquiv B finProdFinEquiv).toRingHom.comp
      (compRingEquiv (Fin 2) (Fin 3) B).toRingHom)

theorem blockHom_star (x : Matrix (Fin 2) (Fin 2) (Matrix (Fin 3) (Fin 3) B)) :
    blockHom (star x) = star (blockHom x) := rfl

end Blocks

theorem I3_solution (J : Type*) (e : J ⊕ J ≃ J) :
    ∃ p : (x : I₃.V) → I₃.D x →
        CStarMatrix (Fin 6) (Fin 6) (lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2),
      IsSolution I₃ p :=
  ⟨_, isSolution_map blockHom blockHom_star (I3_solution_of_cuntz (cuntzT_mul_star e false)
    (cuntzT_mul_star e true) (cuntzT_mul_star_true e) (cuntzT_mul_star_false e) (cuntzT_sum e))⟩

theorem nontrivial_lp_ops (J : Type*) [Nonempty J] :
    Nontrivial (lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h1 := congrArg (fun T : lp (fun _ : J => ℂ) 2 →L[ℂ] lp (fun _ : J => ℂ) 2 =>
    (T (lp.single 2 j (1 : ℂ))) j) h
  simp [lp.single_apply] at h1

theorem I3_solvable_cstar : SolvableIn cstarModel.{u} I₃ := by
  let e : ULift.{u} ℕ ⊕ ULift.{u} ℕ ≃ ULift.{u} ℕ :=
    (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans
      (Equiv.natSumNatEquivNat.trans Equiv.ulift.symm)
  obtain ⟨p, hp⟩ := I3_solution (ULift.{u} ℕ) e
  let _ := CStarAlgebra.spectralOrder
    (lp (fun _ : ULift.{u} ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ULift.{u} ℕ => ℂ) 2)
  let _ := CStarAlgebra.spectralOrderedRing
    (lp (fun _ : ULift.{u} ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ULift.{u} ℕ => ℂ) 2)
  have := nontrivial_lp_ops (ULift.{u} ℕ)
  exact ⟨CStarMatrix (Fin 6) (Fin 6)
    (lp (fun _ : ULift.{u} ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ULift.{u} ℕ => ℂ) 2), inferInstance,
    by show Nontrivial _; infer_instance, p, hp⟩

theorem not_solvable_faithfulTrace : ¬ SolvableIn faithfulTraceModel.{u} I₃ := by
  rintro ⟨𝒜, _, h𝒜, p, hp⟩
  obtain ⟨τ, hτ, -⟩ := h𝒜.2
  exact I3_no_tracial_solution τ hτ.1 hτ.2.2 p hp

theorem tracialGadgetsStatement : TracialGadgetsStatement.{u} := by
  refine ⟨fun σ A orac => trace_gadget_iff, I3_solution ℕ Equiv.natSumNatEquivNat,
    fun 𝒜 _ h p => ?_, fun e orac => ?_⟩
  · obtain ⟨τ, hτ⟩ := h
    exact I3_no_tracial_solution τ hτ.1 hτ.2.2 p
  · have h1 := BI.hasGadget_of_not_solvable .faithfulTrace not_solvable_faithfulTrace e orac
    have h2 := BI.not_hasGadget_of_solvable .cstar I3_solvable_cstar e orac
    exact ⟨h1, h2, fun h => h2 (trace_gadget_iff.1.1 h)⟩

end B0060
