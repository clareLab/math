module

public import B0193.Arithmetic.ContractionConjugacy
public import B0193.Arithmetic.DecompositionCosets
import Mathlib.RingTheory.Ideal.GoingUp

public section

open NumberField
open scoped Pointwise

namespace B0193

private theorem quotient_equiv {G X Y : Type} (f : G → X) (g : G → Y)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : X ≃ Y, ∀ a, e (f a) = g a := by
  choose t ht using hf
  have he (a) : g (t (f a)) = g a := (h _ _).mp (ht _)
  have hi : Function.Injective (g ∘ t) := by
    intro x y heq
    exact (ht x).symm.trans (((h _ _).mpr heq).trans (ht y))
  have hs : Function.Surjective (g ∘ t) := by
    intro y
    obtain ⟨a, rfl⟩ := hg y
    exact ⟨f a, he a⟩
  exact ⟨Equiv.ofBijective _ ⟨hi, hs⟩, he⟩

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [NumberField K] [IsAlgClosure K Ω]

omit [NumberField K] [IsAlgClosure K Ω] in
private theorem lift_prime (E : IntermediateField K Ω) (w : Ideal (𝓞 E)) [w.IsPrime] :
    ∃ Q : Ideal (integralClosure ℤ Ω), Q.IsPrime ∧ Q.comap (integerEmbedding E Ω) = w := by
  let A := integralClosure ℤ Ω
  let f := integerEmbedding E Ω
  let : Algebra (𝓞 E) A := f.toAlgebra
  have hi : Function.Injective f := by
    intro x y h
    have he : (f x).val = (f y).val := congrArg Subtype.val h
    exact RingOfIntegers.ext ((algebraMap E Ω).injective he)
  let : Algebra.IsIntegral (𝓞 E) A := ⟨fun x =>
    IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral x)⟩
  have hk : RingHom.ker f ≤ w := by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le
  exact Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := A) w hk

private theorem conjugate_over_fixed (H : Subgroup (Ω ≃ₐ[K] Ω))
    (hc : IsClosed (H : Set (Ω ≃ₐ[K] Ω))) (P Q : Ideal (integralClosure ℤ Ω))
    [P.IsPrime] [Q.IsPrime] :
    let E := IntermediateField.fixedField H
    P.comap (integerEmbedding E Ω) = Q.comap (integerEmbedding E Ω) ↔
      ∃ g : H, Q = g.val • P := by
  intro E
  constructor
  · intro h
    suffices he : ∀ x : integralClosure ℤ Ω, (∀ g : H, g.val • x = x) → (x ∈ P ↔ x ∈ Q) by
      obtain ⟨g, hg, _⟩ := (prime_conjugacy K Ω H hc P Q).mp he
      exact ⟨g, hg⟩
    intro x hx
    let y : E := ⟨x.val, (IntermediateField.mem_fixedField_iff _ _).mpr
      fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩)⟩
    have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := Ω)).mp x.property
    exact SetLike.ext_iff.mp h (⟨y, hy⟩ : 𝓞 E)
  · rintro ⟨g, rfl⟩
    apply SetLike.ext
    intro x
    have hf : g.val⁻¹ • integerEmbedding E Ω x = integerEmbedding E Ω x :=
      Subtype.ext ((IntermediateField.mem_fixedField_iff H _).mp x.val.property _
        (H.inv_mem g.property))
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hf]

theorem decomposition_primes : Statements.DecompositionPrimes := by
  intro K Ω _ _ _ _ _ D _ q sq H hc hk P _ J hj E v
  let G := Ω ≃ₐ[K] Ω
  let f := fun g : G => (QuotientGroup.mk (q g) : D ⧸ J)
  have sf : Function.Surjective f := QuotientGroup.mk_surjective.comp sq
  have ht (Q : Ideal (integralClosure ℤ Ω)) :
      (Q.comap (integerEmbedding E Ω)).under (𝓞 K) = Q.comap (integerEmbedding K Ω) :=
    SetLike.ext fun _ => Iff.rfl
  have hv (g : G) : (g • P).comap (integerEmbedding K Ω) = v := by
    apply SetLike.ext
    intro x
    change integerEmbedding K Ω x ∈ g • P ↔ integerEmbedding K Ω x ∈ P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      show g⁻¹ • integerEmbedding K Ω x = integerEmbedding K Ω x from
        Subtype.ext ((g⁻¹).commutes x.val)]
  let u := fun g : G => (⟨(g • P).comap (integerEmbedding E Ω),
    Ideal.comap_isPrime _ _, (Ideal.liesOver_iff _ _).mpr
      ((ht (g • P)).trans (hv g)).symm⟩ : v.primesOver (𝓞 E))
  have su : Function.Surjective u := by
    intro w
    obtain ⟨Q, hQ, hw⟩ := lift_prime E w.val
    have he : v = Q.comap (integerEmbedding K Ω) := by
      rw [← ht, hw]
      exact (Ideal.liesOver_iff _ _).mp w.property.2
    obtain ⟨g, rfl, _⟩ := (contraction_conjugacy K Ω P Q).mp he
    exact ⟨g, Subtype.ext hw⟩
  obtain ⟨e, he⟩ := quotient_equiv f u sf su fun g k =>
    (decomposition_cosets G D _ q sq P H hk hj g k).trans
      ((conjugate_over_fixed H hc (g • P) (k • P)).symm.trans
        (show (u g).val = (u k).val ↔ u g = u k from Subtype.ext_iff.symm))
  exact ⟨e, fun g => congrArg Subtype.val (he g)⟩

end B0193
