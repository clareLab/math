module

public import B0194.Rank.LocalizationFractions

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w

namespace IsMatrixLocalization

variable {R : Type u} {D : Type v} {L : Type w} [Ring R] [Ring D] [Ring L]
  {i : R →+* L} {φ : R →+* D} (h : IsMatrixLocalization.{u,v,w,w} φ i)
  {f : L →+* D} (hf : f.comp i = φ)

include h hf

theorem reflects_range : ReflectsMatrixUnits f i.range := by
  intro n A ha hu
  choose B hb using fun a b => show ∃ z, i z = A a b from ha a b
  rw [show A = (Matrix.of B).map i from Matrix.ext fun a b => (hb a b).symm] at hu ⊢
  change IsUnit ((Matrix.of B).map (f.comp i)) at hu
  rw [hf] at hu
  exact h.1 _ _ hu

theorem isUnit_iff {α : Type} [Fintype α] [DecidableEq α] (M : Matrix α α L) :
    IsUnit (M.map f) ↔ IsUnit M := by
  constructor
  · intro hm
    obtain ⟨γ, _, _, B, U, C, V, hu, hv, he⟩ := h.fraction M
    have he' : M = 0 - (-(B.map i)) * V * C.map i := by
      rw [Matrix.neg_mul, Matrix.neg_mul, zero_sub, neg_neg, he]
    rw [he'] at hm ⊢
    refine (h.reflects_range hf).schur _ _ _ _ V hu hv ?_ hm
    rintro (a | a) (b | b)
    · exact i.range.zero_mem
    · exact i.range.neg_mem ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  intro hm
  obtain ⟨N, hl, hr⟩ := isUnit_iff_exists.mp hm
  refine isUnit_iff_exists.mpr ⟨N.map f, ?_, ?_⟩
  · rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, hr, Matrix.map_one _ (map_zero _) (map_one _)]

theorem idempotent_eq_zero {α : Type} [Fintype α] [DecidableEq α] (E : Matrix α α L)
    (he : E * E = E) (hz : E.map f = 0) : E = 0 := by
  have hu : IsUnit (1 - E) := by
    apply (h.isUnit_iff hf _).mp
    rw [show (1 - E).map f = (1 : Matrix α α L).map f - E.map f from
      Matrix.ext fun _ _ => map_sub f _ _, hz, sub_zero, Matrix.map_one _ (map_zero _) (map_one _)]
    exact isUnit_one
  obtain ⟨V, _, hv⟩ := isUnit_iff_exists.mp hu
  have ha : (1 - E) * E = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have hb := congrArg (V * ·) ha
  rwa [← Matrix.mul_assoc, hv, Matrix.one_mul, Matrix.mul_zero] at hb

end IsMatrixLocalization

theorem localizationMatrixFractions : Statements.LocalizationMatrixFractions.{u,v,w} := by
  intro R D L _ _ _ φ i h f hf
  exact ⟨fun _ _ => h.fraction, fun _ => h.isUnit_iff hf, fun _ => h.idempotent_eq_zero hf⟩

end B0194
