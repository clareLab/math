module

public import B0198.Arithmetic.PrincipalDivisors
public import B0198.Arithmetic.SUnits
import Mathlib.GroupTheory.FiniteAbelian.Basic

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem ord_prod {ι : Type*} (p : PrimeIdeal K) (s : Finset ι) (f : ι → Kˣ) :
    ord p (∏ i ∈ s, f i) = ∑ i ∈ s, ord p (f i) := by
  simp only [ord, map_prod, toAdd_prod, sum_neg_distrib]

theorem ord_zpow (p : PrimeIdeal K) (x : Kˣ) (m : ℤ) :
    ord p (x ^ m) = m * ord p x := by
  simp only [ord, map_zpow, toAdd_zpow, smul_eq_mul, mul_neg]

theorem outsidePrincipal.exists_ord {S : Finset (PrimeIdeal K)} (hS : outsidePrincipal S)
    (f : PrimeIdeal K → ℤ) (hf : (Function.support f).Finite) :
    ∃ x : Kˣ, ∀ q : PrimeIdeal K, q ∉ S → ord q x = f q := by
  unfold outsidePrincipal at hS
  choose! g hg using hS
  let t := hf.toFinset \ S
  refine ⟨∏ p ∈ t, g p ^ f p, ?_⟩
  intro q hq
  rw [ord_prod, sum_eq_single q]
  · rw [ord_zpow, hg q hq q hq, ite_eq_left rfl, mul_one]
  · intro p hp hpq
    rw [ord_zpow, hg p (mem_sdiff.mp hp).2 q hq, ite_eq_right (Ne.symm hpq), mul_zero]
  · intro h
    have hz : f q = 0 := by
      by_contra hn
      exact h (mem_sdiff.mpr ⟨hf.mem_toFinset.mpr hn, hq⟩)
    rw [ord_zpow, hz, zero_mul]

theorem outsidePrincipal.exists_sUnit {S : Finset (PrimeIdeal K)} (hS : outsidePrincipal S)
    (n : ℕ) (x : Kˣ) (hx : ∀ p : PrimeIdeal K, p ∉ S → (n : ℤ) ∣ ord p x) :
    ∃ u : sUnits S, (QuotientGroup.mk u.val : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) =
      QuotientGroup.mk x := by
  let f := fun p : PrimeIdeal K => ord p x / (n : ℤ)
  have hf : (Function.support f).Finite := by
    refine (ord_support_finite x).subset ?_
    intro p hp he
    exact hp (by simp [f, he])
  obtain ⟨y, hy⟩ := hS.exists_ord f hf
  have hu : x / y ^ n ∈ sUnits S := by
    rw [mem_sUnits]
    intro p hp
    have hdiv (a b : Kˣ) : ord p (a / b) = ord p a - ord p b := by
      simp only [ord, map_div, toAdd_div]
      ring
    rw [hdiv, ← zpow_natCast, ord_zpow, hy p hp, Int.mul_ediv_cancel' (hx p hp), sub_self]
  refine ⟨⟨_, hu⟩, QuotientGroup.eq.mpr ⟨y, ?_⟩⟩
  change y ^ n = (x / y ^ n)⁻¹ * x
  rw [inv_div, div_mul_cancel]

theorem finitePowerClasses : Statements.FinitePowerClasses := by
  intro K _ _ n hn S
  obtain ⟨T, hST, hT⟩ := principalOutsideFinite K S
  let A := (powMonoidHom n : sUnits T →* sUnits T).range
  let B := (powMonoidHom n : Kˣ →* Kˣ).range
  have : Group.FG (sUnits T) := finiteGenerationSUnits K T
  have : Finite (sUnits T ⧸ A) := Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg (sUnits T) hn.ne')
  have h : A ≤ B.comap (sUnits T).subtype := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u.val, rfl⟩
  let g := QuotientGroup.map A B (sUnits T).subtype h
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨x, rfl, hx⟩
  obtain ⟨u, hu⟩ := hT.exists_sUnit n x fun p hp => hx p (mt (@hST p) hp)
  exact ⟨QuotientGroup.mk u, hu⟩

end B0198.Arithmetic
