module

public import B0199.Statements.Main
public import B0199.Realizations.LieBetti

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable {p : ℕ} [Fact p.Prime] {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [IsAlgClosure F L] {A : CyclicRealization p F L}

set_option maxHeartbeats 4000000 in
open scoped Classical in
theorem lieBettiIdentity {𝒜 : CyclicRealizationClass} (hE : GeneralSelmerHypotheses 𝒜) (hA : A ∈ 𝒜 p
    F L) : LieBettiIdentityP A := by
  intro D i c hc χ
  have hEq := hE.equivariance p F L A hA
  have hF := hE.faltings p F L A hA
  have hK := hE.twistKummerEnd p F L A hA
  let ψ : ∀ q : PrimeIdeal F, decomposition L (.inl q) →* Multiplicative (ZMod p) :=
    fun q => χ.1.comp (decomposition L (.inl q)).subtype
  let Φ : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) → ℚ_[p] := fun f =>
    ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal, kummerTrace A (.inl q) (ψ q) f
  let Ψ : Module.End ℚ_[p] (SpaceP p (2 * A.dimension * (p - 1))) → ℚ_[p] := fun f =>
    ∑ v, LinearMap.trace ℚ_[p] _ (f * ((2 : ℚ_[p])⁻¹ • (1 + tensorD p A.rep (c v))))
  have key : ∀ f ∈ Submodule.span ℚ_[p] (Set.range (kummerGenerator A)),
      GoodMapP A f ∧ Φ f = Ψ f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, rfl⟩ := hx
      refine ⟨goodMapP_kummerGenerator hEq hK x, ?_⟩
      have h1 := hE.lieComparison p F L A hA ψ
        (fun q => χ.2.comp_continuous continuous_subtype_val) x.1 x.2
      have h2 := hE.lieComparisonInfinity p F L A hA c hc x.1
      change ∑ q ∈ A.badPrimes with (p : 𝓞 F) ∈ q.asIdeal, kummerTrace A (.inl q) (ψ q)
        (tensorMap p (A.endAction x.1) * zetaOp p (2 * A.dimension) ^ x.2) = _ at h1
      change _ = ∑ v, LinearMap.trace ℚ_[p] _ (kummerGenerator A x *
        ((2 : ℚ_[p])⁻¹ • (1 + tensorD p A.rep (c v))))
      simp only [trace_kummerGenerator_infinity]
      rw [← Finset.sum_mul, h2]
      exact h1
    | zero =>
      refine ⟨goodMapP_zero, ?_⟩
      simp only [Φ, Ψ, kummerTrace_zero, zero_mul, map_zero, Finset.sum_const_zero]
    | add x y _ _ hx hy =>
      refine ⟨hx.1.add hy.1, ?_⟩
      have ex : Φ (x + y) = Φ x + Φ y := by
        simp only [Φ, kummerTrace_add hx.1 hy.1, Finset.sum_add_distrib]
      have ey : Ψ (x + y) = Ψ x + Ψ y := by
        simp only [Ψ, add_mul, map_add, Finset.sum_add_distrib]
      rw [ex, ey, hx.2, hy.2]
    | smul a x _ hx =>
      refine ⟨hx.1.smul a, ?_⟩
      have ex : Φ (a • x) = a * Φ x := by
        simp only [Φ, kummerTrace_smul a hx.1, Finset.mul_sum]
      have ey : Ψ (a • x) = a * Ψ x := by
        simp only [Ψ, smul_mul_assoc, map_smul, smul_eq_mul, Finset.mul_sum]
      rw [ex, ey, hx.2]
  obtain ⟨-, he⟩ := key (D.proj i) (mem_span_kummerGenerator hF (isEquivariantP_proj D i))
  apply Nat.cast_injective (R := ℚ_[p])
  push_cast
  have hp : ∀ q ∈ A.badPrimes.filter fun q => (p : 𝓞 F) ∈ q.asIdeal,
      (Module.finrank ℚ_[p] (partConditions A D i (.inl q) (ψ q)) : ℚ_[p]) =
        kummerTrace A (.inl q) (ψ q) (D.proj i) := by
    intro q hq
    have := finiteDimensional_twistKummer hE hA D (Finset.mem_filter.mp hq).1 χ
    exact finrank_partConditions_eq_kummerTrace hEq hF hK D i (.inl q) (ψ q)
  have hinf : ∀ v, (Module.finrank ℚ_[p] (LinearMap.ker (partRep A D i (c v) - LinearMap.id)) :
      ℚ_[p]) = LinearMap.trace ℚ_[p] _ (D.proj i * ((2 : ℚ_[p])⁻¹ •
        (1 + tensorD p A.rep (c v)))) :=
    fun v => finrank_ker_partRep_eq_trace D i (hc v).2.1
  rw [Finset.sum_congr rfl hp, Finset.sum_congr rfl fun v _ => hinf v]
  exact he

end B0199.Cyclic
