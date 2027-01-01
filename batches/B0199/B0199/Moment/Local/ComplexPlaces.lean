module

public import B0199.Moment.Local.UnitReciprocity
import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open scoped ComplexConjugate

theorem eq_or_eq_conj {a b : ℂ} (h1 : ‖a‖ = ‖b‖) (h2 : ‖a + 1‖ = ‖b + 1‖) :
    a = b ∨ a = conj b := by
  have hn1 : a.re * a.re + a.im * a.im = b.re * b.re + b.im * b.im := by
    have e := congrArg (· ^ 2) h1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at e
    exact e
  have hn2 : (a.re + 1) * (a.re + 1) + a.im * a.im = (b.re + 1) * (b.re + 1) + b.im * b.im := by
    have e := congrArg (· ^ 2) h2
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at e
    exact e
  have hre : a.re = b.re := by nlinarith
  have him : a.im * a.im = b.im * b.im := by rw [hre] at hn1; linarith
  rcases mul_self_eq_mul_self_iff.mp him with h | h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext (by rw [Complex.conj_re, hre]) (by rw [Complex.conj_im, h]))

theorem isometry_eq_one {F L : Type} [Field F] [Field L] [Algebra F L] (σ : Gal(L/F))
    (ι : L →+* ℂ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {ζ : L} (hζ : IsPrimitiveRoot ζ p)
    (hσζ : σ ζ = ζ) (hσ : ∀ x, ‖ι (σ x)‖ = ‖ι x‖) : σ = 1 := by
  have key : ∀ x, ι (σ x) = ι x ∨ ι (σ x) = conj (ι x) := fun x =>
    eq_or_eq_conj (hσ x) (by
      have e := hσ (x + 1)
      rwa [map_add, map_one, map_add, map_one, map_add, map_one] at e)
  have hζ0 : ι ζ ≠ 0 := fun h => hζ.ne_zero hp.ne_zero (ι.injective (h.trans (map_zero ι).symm))
  have hreal : conj (ι ζ) ≠ ι ζ := by
    intro h
    have hz : (ι ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have hre : ((ι ζ).re : ℂ) = ι ζ := Complex.conj_eq_iff_re.mp h
    have hr : (ι ζ).re ^ p = 1 := by
      have e : (((ι ζ).re ^ p : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow, hre, hz, Complex.ofReal_one]
      exact Complex.ofReal_injective e
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hpos : 0 ≤ (ι ζ).re := by
      by_contra hn
      push Not at hn
      have := hodd.pow_neg hn
      rw [hr] at this
      exact absurd this (by norm_num)
    have h1 : (ι ζ).re = 1 := (pow_eq_one_iff_of_nonneg hpos hp.ne_zero).mp hr
    have h2 : ι ζ = ι 1 := by rw [← hre, h1, Complex.ofReal_one, map_one]
    exact hζ.ne_one hp.one_lt (ι.injective h2)
  ext x
  rcases key x with h | h
  · exact ι.injective h
  · by_cases hx : conj (ι x) = ι x
    · exact ι.injective (h.trans hx)
    · exfalso
      have hx0 : conj (ι x) ≠ 0 := by
        intro h0
        apply hx
        rw [h0, eq_comm, ← map_eq_zero (starRingEnd ℂ), h0]
      rcases key (ζ * x) with h' | h'
      · rw [map_mul, map_mul, map_mul, hσζ, h] at h'
        exact hx (mul_left_cancel₀ hζ0 h')
      · rw [map_mul, map_mul, map_mul, hσζ, h, map_mul] at h'
        exact hreal (mul_right_cancel₀ hx0 h').symm

variable {p : ℕ} [Fact p.Prime] {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsAlgClosure K L]

theorem decomposition_infinite_eq_one {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2)
    (v : InfinitePlace K) {σ : Gal(L/K)} (hσ : σ ∈ decomposition L (.inr v)) : σ = 1 := by
  obtain ⟨ι, hι, -⟩ := B0198.RamifiedCharacters.embeddingAbove_spec (L := L) v
  have e : decomposition L (.inr v) = infiniteDecomposition L ι := by
    simp [decomposition, hι]
  rw [e] at hσ
  have hp : p.Prime := Fact.out
  exact isometry_eq_one σ ι hp hp2 (hζ.map_of_injective (algebraMap K L).injective)
    (σ.commutes ζ) hσ

theorem inv_infinite_eq_zero
    (inv : ∀ v : B0198.Arithmetic.Place K,
      ((muModule p K L).restrict (decomposition L v)).Two →+ ZMod p)
    (h1 : ∀ v (b : ((muModule p K L).restrict (decomposition L v)).One), IsLocallyConstant b →
      inv v (((muModule p K L).restrict (decomposition L v)).d₁ b) = 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (hp2 : p ≠ 2) (v : InfinitePlace K)
    (ω : ((muModule p K L).restrict (decomposition L (.inr v))).Two) : inv (.inr v) ω = 0 := by
  have triv : ∀ g : decomposition L (.inr v), g = 1 := fun g =>
    Subtype.ext (decomposition_infinite_eq_one hζ hp2 v g.2)
  let b : ((muModule p K L).restrict (decomposition L (.inr v))).One := fun _ => ω 1 1
  have hb : ((muModule p K L).restrict (decomposition L (.inr v))).d₁ b = ω := by
    funext g h
    rw [triv g, triv h]
    simp only [DiscreteModule.d₁, b]
    rw [add_sub_cancel_left]
    exact @one_smul _ _ _
      ((muModule p K L).restrict (decomposition L (.inr v))).act.toMulAction (ω 1 1)
  rw [← hb]
  exact h1 _ b (IsLocallyConstant.const _)

end B0199.Moment.Local
