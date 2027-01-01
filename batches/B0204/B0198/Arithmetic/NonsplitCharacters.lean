module

public import B0198.Arithmetic.NonsplitReciprocals
public import B0198.Arithmetic.NegativeReciprocals
public import B0198.Arithmetic.PrimeReciprocals

public section

namespace B0198.Arithmetic

open NumberField Finset Filter RayCharacter
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem nonsplit_threshold (a : Kˣ) (ha : ¬ IsSquare a.val)
    (χ : RayCharacter K) (hn : χ.Nonprincipal) (hq : χ.Quadratic) :
    ∀ᶠ Y : ℝ in atTop, 2 * reciprocalSum (fun p => nonsplit a (.inl p)) Y <
      3 * reciprocalSum (fun p : PrimeIdeal K => χ.value p.asIdeal = -1) Y := by
  obtain ⟨A, _, hA⟩ := nonsplitReciprocals a ha
  obtain ⟨B, _, hB⟩ := negativeReciprocals K
  let C := B * (1 + Real.log (1 + Real.log (2 * idealNorm χ.modulus))) +
    excludedReciprocals χ.modulus
  filter_upwards [eventually_ge_atTop (3 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_gt_atTop (4 * A + 3 * C))] with Y hy h
  change 4 * A + 3 * C < Real.log (Real.log Y) at h
  unfold C at h
  linarith only [h, (abs_le.mp (hA Y hy)).2, hB χ hn hq Y hy]

theorem unique_nonsplit_character (a : Kˣ) (ha : ¬ IsSquare a.val)
    (χ ψ : RayCharacter K) (hχ : χ.Nonprincipal) (hψ : ψ.Nonprincipal)
    (qχ : χ.Quadratic) (qψ : ψ.Quadratic)
    (h : ∀ p : PrimeIdeal K, ¬ nonsplit a (.inl p) →
      χ.value p.asIdeal ≠ -1 ∧ ψ.value p.asIdeal ≠ -1) :
    ¬ χ.Distinct ψ := by
  intro hd
  obtain ⟨Y, h₁, h₂, h₃⟩ := ((nonsplit_threshold a ha χ hχ qχ).and
    ((nonsplit_threshold a ha ψ hψ qψ).and
      (nonsplit_threshold a ha (χ.product ψ) (product_nonprincipal hd qψ)
        (product_quadratic qχ qψ)))).exists
  have he (θ : RayCharacter K) (hθ : θ.Quadratic) (p : PrimeIdeal K)
      (hp : θ.value p.asIdeal ≠ -1) :
      θ.value p.asIdeal = 0 ∨ θ.value p.asIdeal = 1 := by
    by_cases hc : IsCoprime p.asIdeal θ.modulus.val
    · exact Or.inr ((sq_eq_one_iff.mp (hθ (integralPrime p) hc)).resolve_right hp)
    · exact Or.inl (θ.vanishes (integralPrime p) hc)
  have ht (p : PrimeIdeal K) (hp : ¬ nonsplit a (.inl p)) :
      (χ.product ψ).value p.asIdeal ≠ -1 := by
    change χ.value p.asIdeal * ψ.value p.asIdeal ≠ -1
    rcases he χ qχ p (h p hp).1 with e | e <;>
      rcases he ψ qψ p (h p hp).2 with f | f <;> norm_num [e, f]
  have hb := negative_sum_le χ ψ (fun p => nonsplit a (.inl p))
    (fun p e => Classical.byContradiction fun hp => (h p hp).1 e)
    (fun p e => Classical.byContradiction fun hp => (h p hp).2 e)
    (fun p e => Classical.byContradiction fun hp => ht p hp e) Y
  linarith only [hb, h₁, h₂, h₃]

end B0198.Arithmetic
