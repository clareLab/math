module

public import B0198.RamifiedCharacters.Arithmetic.AbsoluteFrobenius
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Finite.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  {p : PrimeIdeal F} {P : Ideal (𝓞 L)} {φ g : Gal(L/F)}

attribute [local instance] Ideal.Quotient.field

theorem finite_residue_power {E : Type} [Field E] [NumberField E] [Algebra F E]
    [IsGalois F E] (w : PrimeIdeal E) (over : w.asIdeal.LiesOver p.asIdeal) (σ ψ : Gal(E/F))
    (hs : σ • w.asIdeal = w.asIdeal)
    (hp : ∀ x : 𝓞 E, ψ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ w.asIdeal) :
    ∃ k : ℕ, ∀ x : 𝓞 E, σ • x - ψ ^ k • x ∈ w.asIdeal := by
  let Q := w.asIdeal
  have : Finite (𝓞 F ⧸ p.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient p.ne_bot
  have : Finite (𝓞 E ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let _ := Fintype.ofFinite (𝓞 F ⧸ p.asIdeal)
  have f : IsArithFrobAt (𝓞 F) ψ Q := by
    intro x
    rw [← Ideal.over_def Q p.asIdeal]
    exact hp x
  let a : MulAction.stabilizer Gal(E/F) Q := ⟨σ, hs⟩
  let b : MulAction.stabilizer Gal(E/F) Q := ⟨ψ, IsArithFrobAt.mem_stabilizer f⟩
  let π := Ideal.Quotient.stabilizerHom Q p.asIdeal Gal(E/F)
  have e : π b = FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ p.asIdeal) (𝓞 E ⧸ Q) := by
    apply AlgEquiv.ext
    rintro ⟨x⟩
    change Ideal.Quotient.mk Q (ψ • x) =
      (Ideal.Quotient.mk Q x) ^ Fintype.card (𝓞 F ⧸ p.asIdeal)
    rw [← Nat.card_eq_fintype_card, ← map_pow, Ideal.Quotient.eq]
    exact hp x
  obtain ⟨k, hk⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (𝓞 F ⧸ p.asIdeal) (𝓞 E ⧸ Q)).2 (π a)
  dsimp only at hk
  rw [← e, ← map_pow] at hk
  have he := DFunLike.congr_fun hk.symm
  exact ⟨k.val, fun x => (Ideal.Quotient.eq).mp (he (Ideal.Quotient.mk Q x))⟩

theorem finite_frobenius_approximation (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (hg : g • P = P) (act : ∀ x : 𝓞 L, φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ P)
    (s : Finset (𝓞 L)) : ∃ k : ℕ, ∀ x ∈ s, g • x - φ ^ k • x ∈ P := by
  classical
  let G := Gal(L/F)
  let W := ⋂ x ∈ s, (MulAction.stabilizer Gal(L/F) x.val : Set G)
  have ow : IsOpen W := isOpen_biInter_finset fun x _ => stabilizer_isOpen_of_isIntegral x.val
  have hw : (1 : G) ∈ W := Set.mem_iInter₂.mpr fun _ _ => Subgroup.one_mem _
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L W).mp
    (ow.mem_nhds hw)
  have : IsGalois F E := ⟨⟩
  have : NumberField E := NumberField.of_module_finite F E
  let w : PrimeIdeal E := ⟨P.under (𝓞 E), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have over : w.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P w.asIdeal _
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E
  let i := algebraMap (𝓞 E) (𝓞 L)
  have eq (t : Gal(L/F)) (y : 𝓞 E) : i (π t • y) = t • i y :=
    RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E t y.val)
  have hs : π g • w.asIdeal = w.asIdeal := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
      Ideal.mem_of_liesOver P w.asIdeal, Ideal.mem_of_liesOver P w.asIdeal x, eq,
      ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hg]
  have hp (x : 𝓞 E) : π φ • x - x ^ Nat.card (𝓞 F ⧸ p.asIdeal) ∈ w.asIdeal := by
    rw [Ideal.mem_of_liesOver P w.asIdeal, map_sub, eq, map_pow]
    exact act _
  obtain ⟨k, hk⟩ := finite_residue_power w over _ _ hs hp
  refine ⟨k, fun x hx => ?_⟩
  have he : x.val ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact (mem_fixedField_iff _ _).mpr fun t ht =>
      MulAction.mem_stabilizer_iff.mp (Set.mem_iInter₂.mp (sub ht) x hx)
  let y : 𝓞 E := ⟨⟨x.val, he⟩, (isIntegral_algebraMap_iff (B := L)).mp x.property⟩
  have e := hk y
  rw [← map_pow, Ideal.mem_of_liesOver P w.asIdeal, map_sub, eq, eq] at e
  exact e

end B0198.RamifiedCharacters
