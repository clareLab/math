module

public import B0198.RamifiedCharacters.Arithmetic.PrescribedLocalOrder
public import B0198.RamifiedCharacters.Arithmetic.QuadraticInertiaImage

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem quadratic_inertia_order : Statements.QuadraticInertiaOrder := by
  intro F L _ _ _ _ _ p P odd prime lies d card K D x y hx mx hy M _ _ _
    j σ base cs act k Q _ hk ρ cρ dx z hz fibers ζ hζ trivial
  let f := ρ.rangeRestrict
  have cf : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp cρ t] with s e
    exact Subtype.ext e
  have hf : ∀ a : ρ.range, a ^ (2 ^ k : ℕ) = 1 := fun a => Subtype.ext (hk a.val)
  have ex : f x ^ 2 = 1 := Subtype.ext dx
  have xy := (quadratic_inertia_image F L p P odd prime lies x y hx mx hy k hf f cf ex).1 x y
  choose s hs using (show ∀ a : ρ.range, ∃ b : D, f b = a from
    ρ.rangeRestrict_surjective)
  let w (a b : ρ.range) := z (s a) (s b)
  have pull (a b : D) : w (f a) (f b) = z a b :=
    fibers _ _ _ _ (congrArg Subtype.val (hs (f a))) (congrArg Subtype.val (hs (f b)))
  have hw (a b c : ρ.range) : w a b + w (a * b) c = w b c + w a (b * c) := by
    obtain ⟨a, rfl⟩ := ρ.rangeRestrict_surjective a
    obtain ⟨b, rfl⟩ := ρ.rangeRestrict_surjective b
    obtain ⟨c, rfl⟩ := ρ.rangeRestrict_surjective c
    change w (f a) (f b) + w (f a * f b) (f c) = w (f b) (f c) + w (f a) (f b * f c)
    rw [← map_mul, ← map_mul, pull, pull, pull, pull, hz]
  have e : Nat.card (𝓞 F ⧸ p.asIdeal) = 2 ^ 2 * (2 * d) + 1 := by
    rw [← Nat.mul_assoc, card]
    rfl
  have ed : f x ^ (2 * d) = 1 := by rw [pow_mul, ex, one_pow]
  have test (r : ℕ) : trivial r ↔ r • (w (f y) (f x) - w (f x) (f y)) = 0 := by
    have H := prescribed_local_order F L p P odd prime lies 2 (2 * d) (by decide)
      e x y hx mx hy M j σ base cs act k hf f cf ed w hw ζ hζ r
    change (∃ c : Gal(M/K) → Mˣ, IsLocallyConstant c ∧ ∀ g h : Gal(M/K),
      Units.map j.toMonoidHom ((ζ ^ (w (f (σ g)) (f (σ h))).val) ^ r) =
        c g * (g • c h) / c (g * h)) ↔ _ at H
    simpa only [trivial, pull] using H
  rw [test, test, one_smul, sub_eq_zero]
  constructor
  · have h := cocycle_commutator_pow w hw _ _ xy 2
    have a := cocycle_commutator_pow w hw _ _ xy 0
    rw [pow_zero, zero_smul] at a
    rw [ex, a] at h
    rw [← neg_sub, smul_neg, ← h, neg_zero]
  rw [pull, pull]

end B0198.RamifiedCharacters
