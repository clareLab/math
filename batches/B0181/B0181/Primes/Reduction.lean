module

public import B0181.Statements.Main
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.IsGaloisGroup.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

@[expose] public section

noncomputable section

open B0178

namespace B0181

open NumberField

variable {K : Type} [Field K] [NumberField K] {p : ℕ}

theorem finite_zero_characteristics {a : 𝓞 K} (ha : a ≠ 0) :
    {p : ℕ | ∃ (L : Type) (_ : Field L) (_ : CharP L p) (φ : 𝓞 K →+* L), φ a = 0}.Finite := by
  let I := Ideal.span {a}
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot _ (by
    simp [I, ha])
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let n := Fintype.card (𝓞 K ⧸ I)
  apply (Set.finite_Iic n).subset
  rintro p ⟨L, _, _, φ, he⟩
  have hi : I ≤ RingHom.ker φ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he)
  let f := Ideal.Quotient.lift I φ (fun _ hx => hi hx)
  have hn : (n : L) = 0 := by
    rw [← map_natCast f, show (n : 𝓞 K ⧸ I) = 0 from Nat.cast_card_eq_zero _, map_zero]
  exact Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff L p n).mp hn)

variable [IsGalois ℚ K]

theorem finite_equal_reductions (g h : K ≃ₐ[ℚ] K) :
    {p : ℕ | g ≠ h ∧ ∃ (L : Type) (_ : Field L) (_ : CharP L p)
      (φ : 𝓞 K →+* L), ∀ z, φ (g • z) = φ (h • z)}.Finite := by
  by_cases he : g = h
  · simp [he]
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := .of_isFractionRing _ _ _ ℚ K
  have : FaithfulSMul (K ≃ₐ[ℚ] K) (𝓞 K) := IsGaloisGroup.faithful ℤ
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 K, g • z ≠ h • z := by
    by_contra! H
    exact he (eq_of_smul_eq_smul H)
  apply (finite_zero_characteristics (sub_ne_zero.mpr hz)).subset
  rintro p ⟨-, L, _, _, φ, hφ⟩
  exact ⟨L, inferInstance, inferInstance, φ, by rw [map_sub, hφ, sub_self]⟩

theorem finite_nonfaithful_reductions (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    {p : ℕ | ∃ (L : Type) (_ : Field L) (_ : CharP L p) (φ : 𝓞 K →+* L)
      (g h : K ≃ₐ[ℚ] K), g ≠ h ∧ ∀ z, φ (g • z) = φ (h • z)}.Finite := by
  apply (Set.finite_iUnion fun g : K ≃ₐ[ℚ] K =>
    Set.finite_iUnion fun h : K ≃ₐ[ℚ] K => finite_equal_reductions g h).subset
  rintro p ⟨L, _, _, φ, g, h, hne, he⟩
  exact Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr
    ⟨h, hne, L, inferInstance, inferInstance, φ, he⟩⟩

theorem exists_frobenius_at_ker {L : Type} [Field L] [CharP L p] (hp : p.Prime)
    (φ : 𝓞 K →+* L) :
    ∃ g : K ≃ₐ[ℚ] K, IsFrobeniusAt K p g ∧ ∀ z : 𝓞 K, φ (g • z) = φ z ^ p := by
  let Q := RingHom.ker φ
  have hQ : Q.IsPrime := RingHom.ker_isPrime φ
  have hpQ : (p : 𝓞 K) ∈ Q := by
    change φ (p : 𝓞 K) = 0
    rw [map_natCast, CharP.cast_eq_zero L p]
  have hne : Q ≠ ⊥ := fun h =>
    (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0) (by rwa [h, Ideal.mem_bot] at hpQ)
  have : Finite (𝓞 K ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot _ hne
  have hm : Q.IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (𝓞 K ⧸ Q))
  have hu : Q.under ℤ = Ideal.span {(p : ℤ)} := by
    rw [← CharP.ker_intAlgebraMap_eq_span (R := L) p]
    ext x
    change φ (algebraMap ℤ (𝓞 K) x) = 0 ↔ algebraMap ℤ L x = 0
    simp
  have hn : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hu, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv]
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have : IsGaloisGroup (K ≃ₐ[ℚ] K) ℤ (𝓞 K) := .of_isFractionRing _ _ _ ℚ K
  obtain ⟨g, hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (K ≃ₐ[ℚ] K) Q
  have he (z : 𝓞 K) : g • z - z ^ p ∈ Q := hn ▸ hg z
  refine ⟨g, ⟨Q, hm, hpQ, he⟩, fun z => ?_⟩
  have H : φ (g • z - z ^ p) = 0 := he z
  rwa [map_sub, map_pow, sub_eq_zero] at H

end B0181
