/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Normalization.SubalgebraPreimage
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicIntegralClosure
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Local normalization of the original valuation integer ring -/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open SchemeTheory
open scoped ValuativeRel

universe u v

/-- The normalization of the original integer ring in an algebraic extension
is local, by Henselianity of that same valuation ring. -/
theorem localNormalization_isLocalRing
    (K : Type u) (Ω : Type v) [Field K] [Field Ω]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] :
    IsLocalRing (normalizationCommAlgCat 𝒪[K] Ω).carrier := by
  let : HenselianRing 𝒪[K] 𝓂[K] := (LocalFieldTheory.localCompleteDVF K).henselianRing
  let W : ValuationSubring Ω :=
    { (integralClosure 𝒪[K] Ω).toSubring with
      mem_or_inv_mem' := by
        intro z
        exact ValuationTheory.Henselian.integralClosure_mem_or_inv_of_henselianRing
          (ValuativeRel.valuation K).valuationSubring z }
  exact inferInstanceAs (IsLocalRing W)

end JannsenWingberg
