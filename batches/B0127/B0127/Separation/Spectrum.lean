module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

namespace B0127

open Polynomial

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [Nontrivial 𝒜] [FiniteDimensional ℂ 𝒜]

theorem spectrum_finite (g : 𝒜) : (spectrum ℂ g).Finite := by
  have hμ : minpoly ℂ g ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite ℂ g)
  refine (minpoly ℂ g).roots.toFinset.finite_toSet.subset fun l hl => ?_
  have h1 := spectrum.subset_polynomial_aeval g (minpoly ℂ g) ⟨l, hl, rfl⟩
  rw [minpoly.aeval, spectrum.zero_eq, Set.mem_singleton_iff] at h1
  exact Multiset.mem_toFinset.mpr ((mem_roots hμ).mpr h1)

theorem exists_pow_eq_one_of_conj_sq {g : 𝒜} (hg₁ : star g * g = 1) (hg₂ : g * star g = 1)
    (x : 𝒜ˣ) (h : (x : 𝒜) * g * ↑x⁻¹ = g ^ 2) : ∃ k : ℕ, 0 < k ∧ g ^ (2 ^ k - 1) = 1 := by
  have hne : (spectrum ℂ g).Nonempty :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ g
  have hsq : (· ^ 2) '' spectrum ℂ g = spectrum ℂ g := by
    rw [← spectrum.map_pow_of_nonempty hne 2, ← h, spectrum.units_conjugate]
  have hmaps : ∀ l ∈ spectrum ℂ g, l ^ 2 ∈ spectrum ℂ g := fun l hl => by
    rw [← hsq]
    exact ⟨l, hl, rfl⟩
  have : Finite (spectrum ℂ g) := (spectrum_finite g).to_subtype
  let f : spectrum ℂ g → spectrum ℂ g := fun l => ⟨l.1 ^ 2, hmaps l.1 l.2⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨l, hl⟩
    rw [← hsq] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact ⟨⟨l', hl'⟩, rfl⟩
  let φ : Equiv.Perm (spectrum ℂ g) :=
    Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hpow : ∀ (n : ℕ) (l : spectrum ℂ g), ((φ ^ n) l : ℂ) = (l : ℂ) ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => intro l; simp
    | succ n ih =>
      intro l
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      show ((l : ℂ) ^ 2) ^ 2 ^ n = (l : ℂ) ^ 2 ^ (n + 1)
      rw [← pow_mul, pow_succ']
  have hk : 0 < orderOf φ := orderOf_pos φ
  refine ⟨orderOf φ, hk, ?_⟩
  have hunit : IsUnit g := ⟨⟨g, star g, hg₂, hg₁⟩, rfl⟩
  have hg0 : ∀ l ∈ spectrum ℂ g, l ≠ 0 := fun l hl h0 =>
    (spectrum.zero_notMem_iff ℂ).mpr hunit (h0 ▸ hl)
  have hroot : ∀ l ∈ spectrum ℂ g, l ^ (2 ^ orderOf φ - 1) = 1 := by
    intro l hl
    have h1 : l ^ 2 ^ orderOf φ = l := by
      have h2 := hpow (orderOf φ) ⟨l, hl⟩
      rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at h2
      exact h2.symm
    have h2 : 2 ^ orderOf φ = (2 ^ orderOf φ - 1) + 1 :=
      (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    rw [h2, pow_succ] at h1
    exact mul_right_cancel₀ (hg0 l hl) (by rw [h1, one_mul])
  have hspec : spectrum ℂ (g ^ (2 ^ orderOf φ - 1) - 1) ⊆ {0} := by
    have h3 := spectrum.map_polynomial_aeval_of_nonempty g
      (X ^ (2 ^ orderOf φ - 1) - 1 : ℂ[X]) hne
    rw [map_sub, map_pow, aeval_X, map_one] at h3
    rw [h3]
    rintro _ ⟨l, hl, rfl⟩
    simp [hroot l hl]
  have hc : Commute (star g) g := hg₁.trans hg₂.symm
  have hnormal : IsStarNormal (g ^ (2 ^ orderOf φ - 1) - 1) := by
    refine ⟨?_⟩
    rw [star_sub, star_one, star_pow]
    exact ((hc.pow_pow _ _).sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  exact sub_eq_zero.mp (CFC.eq_zero_of_spectrum_subset_zero (R := ℂ) _ hspec hnormal)

end B0127
