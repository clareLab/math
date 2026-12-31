module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective

@[expose] public section

noncomputable section

namespace B0198.Criteria

open scoped Classical

section Signs

variable {L : Type*} [Field L] [Algebra ℚ L] {n : ℕ} {s : Fin n → L} {d : Fin n → ℚ}

def rootSign (s : Fin n → L) (τ : Gal(L/ℚ)) : Fin n → ZMod 2 :=
  fun i => if τ (s i) = s i then 0 else 1

theorem ne_zero_of_independent
    (hd : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ i ∈ J, d i)) (i : Fin n) :
    d i ≠ 0 := by
  intro h
  exact hd {i} (Finset.singleton_nonempty i) ⟨0, by simp [h]⟩

theorem root_ne_neg [CharZero L] (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i))
    (hd0 : ∀ i, d i ≠ 0) (i : Fin n) : s i ≠ -s i := by
  intro h
  have h2 : (2 : L) * s i = 0 := by linear_combination h
  have hs0 : s i ≠ 0 := by
    intro h0
    have := hs i
    rw [h0, zero_pow two_ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap ℚ L).injective] at this
    exact hd0 i this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · exact hs0 h3

theorem apply_root_eq (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i)) (τ : Gal(L/ℚ)) (i : Fin n) :
    τ (s i) = s i ∨ τ (s i) = -s i := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hs, AlgEquiv.commutes]

theorem apply_root_eq_neg (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i)) {τ : Gal(L/ℚ)} {i : Fin n}
    (h : rootSign s τ i = 1) : τ (s i) = -s i := by
  rcases apply_root_eq hs τ i with h1 | h1
  · simp [rootSign, h1] at h
  · exact h1

theorem apply_root_eq_self {τ : Gal(L/ℚ)} {i : Fin n} (h : rootSign s τ i = 0) :
    τ (s i) = s i := by
  by_contra h1
  simp [rootSign, h1] at h

theorem apply_root_eq_pow (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i)) (τ : Gal(L/ℚ))
    (i : Fin n) : τ (s i) = (-1) ^ (rootSign s τ i).val * s i := by
  rcases apply_root_eq hs τ i with h1 | h1
  · simp [rootSign, h1]
  · by_cases h2 : τ (s i) = s i
    · simp [rootSign, h2]
    · have h3 : rootSign s τ i = 1 := by simp [rootSign, h2]
      rw [h3, h1]
      change -s i = (-1) ^ 1 * s i
      ring

theorem rootSign_mul [CharZero L] (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i))
    (hd0 : ∀ i, d i ≠ 0) (τ₁ τ₂ : Gal(L/ℚ)) :
    rootSign s (τ₁ * τ₂) = rootSign s τ₁ + rootSign s τ₂ := by
  funext i
  have hne := root_ne_neg hs hd0 i
  have hne' : -s i ≠ s i := fun h => hne h.symm
  simp only [rootSign, Pi.add_apply, AlgEquiv.mul_apply]
  rcases apply_root_eq hs τ₂ i with h2 | h2 <;> rcases apply_root_eq hs τ₁ i with h1 | h1
  · simp [h1, h2]
  · simp [h1, h2, hne']
  · simp [h1, h2, hne']
  · simp [h1, h2, hne']
    decide

theorem zmod_two_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
  decide

theorem rootSign_one : rootSign s (1 : Gal(L/ℚ)) = 0 := by
  funext i
  simp [rootSign]

theorem exists_dual_of_notMem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {p : Submodule K V} {x : V} (hx : x ∉ p) : ∃ f : Module.Dual K V, f x ≠ 0 ∧ p.map f = ⊥ :=
  Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance

variable [IsGalois ℚ L] [CharZero L]

theorem exists_rootSign_eq (hs : ∀ i, s i ^ 2 = algebraMap ℚ L (d i))
    (hd : ∀ J : Finset (Fin n), J.Nonempty → ¬ IsSquare (∏ i ∈ J, d i)) (e : Fin n → ZMod 2) :
    ∃ τ : Gal(L/ℚ), rootSign s τ = e := by
  have hd0 := ne_zero_of_independent hd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range (rootSign s))
  have hS : ∀ x ∈ S, x ∈ Set.range (rootSign s) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨1, rootSign_one⟩
    | add x y _ _ hx hy =>
      obtain ⟨τ₁, rfl⟩ := hx
      obtain ⟨τ₂, rfl⟩ := hy
      exact ⟨τ₁ * τ₂, rootSign_mul hs hd0 τ₁ τ₂⟩
    | smul c x _ hx =>
      rcases zmod_two_cases c with rfl | rfl
      · exact ⟨1, by rw [rootSign_one, zero_smul]⟩
      · rwa [one_smul]
  by_contra hne
  have he : e ∉ S := fun h => hne (hS e h)
  obtain ⟨f, hfe, hfS⟩ := exists_dual_of_notMem (K := ZMod 2) (V := Fin n → ZMod 2) he
  have hf0 : ∀ τ, f (rootSign s τ) = 0 := by
    intro τ
    have : f (rootSign s τ) ∈ S.map f := ⟨_, Submodule.subset_span ⟨τ, rfl⟩, rfl⟩
    rw [hfS] at this
    exact this
  let c : Fin n → ZMod 2 := fun i => f (Pi.single i 1)
  have hf : ∀ x, f x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [show x = ∑ i, x i • (Pi.single i 1 : Fin n → ZMod 2) by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, c]
  let K := Finset.univ.filter fun i => c i ≠ 0
  have hc1 : ∀ i ∈ K, c i = 1 := by
    intro i hi
    have := (Finset.mem_filter.mp hi).2
    generalize c i = z at this ⊢
    fin_cases z
    · exact absurd rfl this
    · rfl
  have hK : K.Nonempty := by
    by_contra hK
    rw [Finset.not_nonempty_iff_eq_empty] at hK
    apply hfe
    rw [hf]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : c i = 0 := by
      by_contra h
      have : i ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hK] at this
      simp at this
    rw [this, mul_zero]
  have hsum : ∀ τ, (∑ i ∈ K, rootSign s τ i) = 0 := by
    intro τ
    rw [← hf0 τ, hf, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 0
    · simp [h]
    · simp [hc1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)]
  have hfix : ∀ τ : Gal(L/ℚ), τ (∏ i ∈ K, s i) = ∏ i ∈ K, s i := by
    intro τ
    rw [map_prod]
    simp_rw [apply_root_eq_pow hs τ]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hev : Even (∑ i ∈ K, (rootSign s τ i).val) := by
      rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
      simp_rw [ZMod.natCast_zmod_val]
      exact hsum τ
    rw [hev.neg_one_pow, one_mul]
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hfix
  apply hd K hK
  refine ⟨q, (algebraMap ℚ L).injective ?_⟩
  rw [map_mul, hq, map_prod, ← sq, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (hs i).symm

end Signs

end B0198.Criteria
