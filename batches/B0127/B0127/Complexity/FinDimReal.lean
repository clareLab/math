module

public import B0127.Complexity.Approximation
public import B0127.Complexity.FinDimTest
public import B0127.Complexity.Realification
public import B0127.Gadget.FiniteDimensional

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra
open scoped Matrix

universe u

theorem signedEval_commPoly {𝒜 : Type*} [Ring 𝒜] (x : Gen → 𝒜) (g g' : Gen) :
    signedEval x (commPoly g g') = x g * x g' - x g' * x g := by
  simp [signedEval, commPoly, sub_eq_add_neg]

namespace Statements.StructCode

variable (c : StructCode)

theorem exists_complex_of_not_hasGadget_finDim {orac : Bool}
    (hG : ¬ HasGadget finDimModel.{u} orac c.toStruct) :
    ∃ (n : ℕ) (Y : Gen → Matrix (Fin n) (Fin n) ℂ) (g₀ g₀' : Gen), (∀ g, (Y g)ᴴ = Y g) ∧
      (∀ g, ¬ c.IsGenCode g → Y g = 0) ∧
      (∀ d, c.ValidDesc orac d → polyEval Y (c.relPoly d) = 0) ∧ c.IsGenCode g₀ ∧
      c.IsGenCode g₀' ∧ Y g₀ * Y g₀' - Y g₀' * Y g₀ ≠ 0 := by
  classical
  have : DecidableEq c.toStruct.Dom := inferInstanceAs (DecidableEq (Fin c.size))
  obtain ⟨𝒜, _, h𝒜, p, hp, hnc⟩ : ∃ (𝒜 : Type u) (_ : CStarAlgebra 𝒜), finDimModel 𝒜 ∧
      ∃ p : c.power.Dom → Fin c.size → 𝒜, IsQHom orac c.power c.toStruct p ∧
        ¬ IsClassical p := by
    by_contra hne
    exact hG (hasGadget_of_classical finDimModel pointAlg_mem.1 fun 𝒜 _ h𝒜 p hp => by
      by_contra hcl
      exact hne ⟨𝒜, inferInstance, h𝒜, p, hp, hcl⟩)
  obtain ⟨x, a, y, b, hxy⟩ : ∃ x a y b, ¬ Commute (p x a) (p y b) := by
    by_contra hne
    exact hnc fun x a y b => by_contra fun h' => hne ⟨x, a, y, b, h'⟩
  obtain ⟨n, -, ρ, hρ⟩ := exists_injective_mat h𝒜
  let ψ := c.liftQHom hp
  let Y : Gen → Matrix (Fin n) (Fin n) ℂ := fun g => toM (ρ (ψ (gen g)))
  have hY : ∀ q : Poly Gen, polyEval Y q = toM (ρ (ψ q.val)) := fun q => by
    rw [map_val_eq_polyEval, map_polyEval ρ, map_polyEval toM]
  refine ⟨n, Y, (c.encodeElt x, a), (c.encodeElt y, b), fun g => ?_, fun g hg => ?_,
    fun d hd => ?_, ⟨c.isEltCode_encodeElt x, a.isLt⟩, ⟨c.isEltCode_encodeElt y, b.isLt⟩, ?_⟩
  · show (toM (ρ (ψ (gen g))))ᴴ = toM (ρ (ψ (gen g)))
    rw [← Matrix.star_eq_conjTranspose, ← map_star, ← map_star, ← map_star, star_gen]
  · show toM (ρ (ψ (gen g))) = 0
    rw [c.liftQHom_gen hp]
    simp [genValue, hg]
  · rw [hY, c.liftQHom_relations hp _ ⟨d, hd, rfl⟩, map_zero, map_zero]
  · intro h0
    apply hxy
    have h1 : toM (ρ (ψ (gen (c.encodeElt x, (a : ℕ)) * gen (c.encodeElt y, (b : ℕ)) -
        gen (c.encodeElt y, (b : ℕ)) * gen (c.encodeElt x, (a : ℕ))))) = 0 := by
      rw [map_sub, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      exact h0
    rw [EmbeddingLike.map_eq_zero_iff, (map_eq_zero_iff ρ hρ), map_sub, map_mul, map_mul,
      c.liftQHom_gen hp, c.liftQHom_gen hp, c.genValue_encodeElt, c.genValue_encodeElt,
      sub_eq_zero] at h1
    exact h1

theorem exists_real_of_not_hasGadget_finDim {orac : Bool}
    (hG : ¬ HasGadget finDimModel.{u} orac c.toStruct) :
    ∃ (N : ℕ) (Z : Gen → Matrix (Fin N) (Fin N) ℝ) (g₀ g₀' : Gen), (∀ g, (Z g)ᵀ = Z g) ∧
      (∀ g, ¬ c.IsGenCode g → Z g = 0) ∧
      (∀ d, c.ValidDesc orac d → signedEval Z (c.relPoly d) = 0) ∧ c.IsGenCode g₀ ∧
      c.IsGenCode g₀' ∧ signedEval Z (commPoly g₀ g₀') ≠ 0 := by
  obtain ⟨n, Y, g₀, g₀', hsa, h0, hrel, hg₀, hg₀', hc⟩ :=
    c.exists_complex_of_not_hasGadget_finDim.{u} hG
  refine ⟨n * 2, fun g => realify n (Y g), g₀, g₀', fun g => ?_, fun g hg => ?_, fun d hd => ?_,
    hg₀, hg₀', ?_⟩
  · rw [← realify_conjTranspose, hsa]
  · show realify n (Y g) = 0
    rw [h0 g hg, map_zero]
  · rw [← map_signedEval, ← polyEval_eq_signedEval _ _ (relPoly_coeff c d), hrel d hd, map_zero]
  · rw [← map_signedEval, signedEval_commPoly]
    exact fun h => hc (eq_zero_of_realify h)

end Statements.StructCode

end B0127
