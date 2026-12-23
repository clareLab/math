module

public import B0075.Polynomial.Morphism
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0075

open Finset

variable {Z C A : Type*} [AddCommGroup Z] [AddCommGroup C] [AddCommGroup A]

theorem cubeDiff_monoidHom_comp_eq_zero {R : Type*} [CommRing R] (e : Multiplicative C →* R)
    {D M t : ℕ} (ht : D * (M - 1) < t)
    (he : ∀ (s : Finset (Finset (Fin t))) (g : Finset (Fin t) → C),
      M ≤ s.card → ∏ T ∈ s, (e (Multiplicative.ofAdd (g T)) - 1) = 0)
    {f : Z → C} (hf : IsNonclassicalPoly D f) (h : Fin t → Z) (x : Z) :
    cubeDiff (fun x => e (Multiplicative.ofAdd (f x))) h x = 0 := by
  set u : Finset (Fin t) → R := fun T => e (Multiplicative.ofAdd (mixedDiff f h T x)) - 1 with hu
  have hE : ∀ S : Finset (Fin t), e (Multiplicative.ofAdd (f (x + ∑ i ∈ S, h i))) =
      ∑ 𝒯 ∈ S.powerset.powerset, ∏ T ∈ 𝒯, u T := by
    intro S
    rw [add_sum_eq_sum_mixedDiff f, ofAdd_sum, map_prod, ← prod_one_add]
    exact prod_congr rfl fun T _ => by simp [u]
  have h1 : ∀ S : Finset (Fin t), ((-1 : ℤ) ^ (t - S.card)) •
      ∑ 𝒯 ∈ S.powerset.powerset, ∏ T ∈ 𝒯, u T = ∑ 𝒯 : Finset (Finset (Fin t)),
        if 𝒯.biUnion id ⊆ S then ((-1 : ℤ) ^ (t - S.card)) • ∏ T ∈ 𝒯, u T else 0 := by
    intro S
    rw [smul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext 𝒯
    rw [mem_filter, mem_powerset, biUnion_subset]
    simp only [mem_univ, true_and, id]
    exact ⟨fun h T hT => mem_powerset.1 (h hT), fun h T hT => mem_powerset.2 (h T hT)⟩
  rw [cubeDiff_eq_sum, sum_congr rfl fun S _ => (congrArg _ (hE S)).trans (h1 S), sum_comm]
  refine sum_eq_zero fun 𝒯 _ => ?_
  rw [← sum_filter, ← sum_smul]
  have h2 := sum_filter_subset_neg_one_pow' (subset_univ (𝒯.biUnion id))
  rw [powerset_univ, card_univ, Fintype.card_fin] at h2
  rw [h2]
  split_ifs with hB
  · rw [one_smul]
    by_cases hD : ∃ T ∈ 𝒯, D < T.card
    · obtain ⟨T, hT, hTD⟩ := hD
      exact prod_eq_zero hT (by simp [u, hf.mixedDiff_eq_zero hTD h x])
    · push Not at hD
      have hcard : t ≤ 𝒯.card * D := by
        calc t = (𝒯.biUnion id).card := by rw [hB, card_univ, Fintype.card_fin]
          _ ≤ ∑ T ∈ 𝒯, (id T).card := card_biUnion_le
          _ ≤ ∑ T ∈ 𝒯, D := sum_le_sum fun T hT => hD T hT
          _ = 𝒯.card * D := by rw [sum_const, smul_eq_mul]
      have hM : M ≤ 𝒯.card := by
        by_contra hlt
        push Not at hlt
        have h3 : 𝒯.card * D ≤ (M - 1) * D := Nat.mul_le_mul_right D (by omega)
        rw [mul_comm D] at ht
        omega
      exact he 𝒯 (fun T => mixedDiff f h T x) hM
  · rw [zero_smul]

theorem isNonclassicalPoly_comp_monoidHom {R : Type*} [CommRing R] (e : Multiplicative C →* R)
    {D M : ℕ}
    (he : ∀ (t : ℕ) (s : Finset (Finset (Fin t))) (g : Finset (Fin t) → C),
      M ≤ s.card → ∏ T ∈ s, (e (Multiplicative.ofAdd (g T)) - 1) = 0)
    {f : Z → C} (hf : IsNonclassicalPoly D f) :
    IsNonclassicalPoly (D * (M - 1)) (fun x => e (Multiplicative.ofAdd (f x))) := fun h x =>
  cubeDiff_monoidHom_comp_eq_zero e (by omega) (he _) hf h x

theorem sub_one_pow_eq_zero {R : Type*} [CommRing R] {p a c : ℕ} (hp : p.Prime) (hc : 1 ≤ c)
    (hpa : (p : R) ^ a = 0) {x : R} (hx : x ^ p ^ c = 1) : (x - 1) ^ (a * p ^ c) = 0 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp x (-1) c
  have h : ∃ w, (x - 1) ^ p ^ c = p * w := by
    rw [sub_eq_add_neg, hr, hx]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · refine ⟨1 - x * r, ?_⟩
      rw [Even.neg_one_pow (Nat.even_pow.2 ⟨even_two, by omega⟩)]
      push_cast
      ring
    · refine ⟨-(x * r), ?_⟩
      rw [Odd.neg_one_pow hodd.pow]
      ring
  obtain ⟨w, hw⟩ := h
  rw [mul_comm, pow_mul, hw, mul_pow, hpa, zero_mul]

theorem prod_of_sub_one_eq_zero [Fintype C] {p a c : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hC : Fintype.card C = p ^ c) {ι : Type*} (s : Finset ι) (g : ι → C)
    (hs : a * Fintype.card C ^ 2 ≤ s.card) :
    ∏ i ∈ s, (AddMonoidAlgebra.of (ZMod (p ^ a)) C (Multiplicative.ofAdd (g i)) - 1) = 0 := by
  classical
  set e := AddMonoidAlgebra.of (ZMod (p ^ a)) C
  have hpow : ∀ y : C, (e (Multiplicative.ofAdd y) - 1) ^ (a * p ^ c) = 0 := by
    intro y
    refine sub_one_pow_eq_zero hp hc ?_ ?_
    · rw [← Nat.cast_pow, AddMonoidAlgebra.natCast_def, ZMod.natCast_self,
        AddMonoidAlgebra.single_zero]
    · rw [← map_pow, ← ofAdd_nsmul, ← hC, card_nsmul_eq_zero, ofAdd_zero, map_one]
  have hP : 1 ≤ p ^ c := Nat.one_le_pow _ _ hp.pos
  have hK : 1 ≤ a * p ^ c := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
  have key : (univ : Finset C).card * (a * p ^ c - 1) < s.card := by
    rw [card_univ, hC, Nat.mul_sub_one, show p ^ c * (a * p ^ c) = a * (p ^ c) ^ 2 by ring]
    rw [hC] at hs
    have h4 : p ^ c ≤ a * (p ^ c) ^ 2 :=
      (Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ ha)
    omega
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun i _ => mem_univ (g i)) key
  have h1 : ∏ i ∈ s.filter (fun i => g i = y), (e (Multiplicative.ofAdd (g i)) - 1) =
      (e (Multiplicative.ofAdd y) - 1) ^ (s.filter fun i => g i = y).card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
  rw [← prod_filter_mul_prod_filter_not s (fun i => g i = y), h1,
    pow_eq_zero_of_le (by omega) (hpow y), zero_mul]

theorem isNonclassicalPoly_comp [Finite C] {p a c D : ℕ} (hp : p.Prime) (hC : Nat.card C = p ^ c)
    (hA : ∀ x : A, p ^ a • x = 0) {f : Z → C} (hf : IsNonclassicalPoly D f) (R : C → A) :
    IsNonclassicalPoly (D * (a * Nat.card C ^ 2 - 1)) (fun z => R (f z)) := by
  classical
  have : Fintype C := Fintype.ofFinite C
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have h0 : ∀ z, R (f z) = 0 := fun z => by simpa using hA (R (f z))
    simp only [h0]
    exact isNonclassicalPoly_const _ 0
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hsub : Subsingleton C := (Nat.card_eq_one_iff_unique.1 (by simpa using hC)).1
    have h0 : ∀ z, f z = 0 := fun z => Subsingleton.elim _ _
    simp only [h0]
    exact isNonclassicalPoly_const _ _
  let _ : Module (ZMod (p ^ a)) A := AddCommGroup.zmodModule hA
  let Λ : AddMonoidAlgebra (ZMod (p ^ a)) C →+ A :=
    (Finsupp.linearCombination (ZMod (p ^ a)) R).toAddMonoidHom.comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hΛ : ∀ z, R (f z) = Λ (AddMonoidAlgebra.of (ZMod (p ^ a)) C (Multiplicative.ofAdd (f z))) :=
    fun z => by simp [Λ, AddMonoidAlgebra.coeff_single, Finsupp.linearCombination_single]
  simp only [hΛ]
  rw [Nat.card_eq_fintype_card] at hC ⊢
  exact (isNonclassicalPoly_comp_monoidHom _
    (fun _ s g hs => prod_of_sub_one_eq_zero hp ha hc hC s g hs) hf).addMonoidHom_comp Λ

end B0075
