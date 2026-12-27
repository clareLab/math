module

public import B0166.Contracted.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.CharP.Subring

@[expose] public section

noncomputable section

namespace B0166

open Module

variable {K : Type*} [CommRing K] {S : Type*} [SemigroupWithZero S]

theorem semigroupPower_zero {n : ℕ} (hn : 1 ≤ n) : semigroupPower n (0 : S) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · rfl
    · rw [semigroupPower, positivePower_succ _ hn']
      exact zero_mul _

theorem power_sum_char {A : Type*} [AddCommGroup A] [Module K A] (μ : BilinearProduct K A)
    (h : IsCommAssocProduct μ) (p : ℕ) [Fact p.Prime] [CharP K p] (a : ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → A) :
    power μ (p ^ a) (∑ i ∈ s, f i) = ∑ i ∈ s, power μ (p ^ a) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [power_zero_vector]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, power_add_char μ h p a, ih]

open scoped Classical in
theorem contracted_coeff_sum {ι : Type*} (s : Finset ι) (d : ι → K) (y : ι → S)
    (t : {s : S // s ≠ 0}) :
    (∑ i ∈ s, d i • contractedOf K (y i)) t = ∑ i ∈ s with y i = t.val, d i := by
  classical
  rw [Finset.sum_apply' , Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y i = 0
  · have : y i ≠ t.val := fun h => t.2 (h ▸ hy)
    rw [ite_eq_right_of_eq_false _ _ (eq_false this), hy, contractedOf_zero, smul_zero,
      Finsupp.coe_zero,
      Pi.zero_apply]
  · rw [contractedOf_of_ne hy, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases ht : y i = t.val
    · have : (⟨y i, hy⟩ : {s : S // s ≠ 0}) = t := Subtype.ext ht
      rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      simp [this]
    · have : (⟨y i, hy⟩ : {s : S // s ≠ 0}) ≠ t := fun h => ht (congrArg Subtype.val h)
      simp [this, ht]

theorem frobenius_contracted_ne_zero [IsMulCommutative S] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : ℕ) (X : Finset S) (hX : InjectivePowers (p ^ a) (X : Set S)) (c : S → K) {j : S}
    (hj : j ∈ X) (hj0 : j ≠ 0) (hc : c j ^ (p ^ a) ≠ 0) :
    power (contractedProduct K S) (p ^ a) (∑ x ∈ X, c x • contractedOf K x) ≠ 0 := by
  have hq : 1 ≤ p ^ a := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [power_sum_char _ contractedProduct_commAssoc p a]
  have e : ∀ x ∈ X, power (contractedProduct K S) (p ^ a) (c x • contractedOf K x) =
      c x ^ (p ^ a) • contractedOf K (semigroupPower (p ^ a) x) := by
    intro x _
    rw [power_smul _ hq, contractedOf_power]
  rw [Finset.sum_congr rfl e]
  intro h0
  have hjq := hX.2 j hj hj0
  have := congrArg (fun f => f ⟨semigroupPower (p ^ a) j, hjq⟩) h0
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  rw [contracted_coeff_sum, Finset.sum_eq_single_of_mem j (by simp [hj])] at this
  · exact hc this
  · intro x hx hxj
    simp only [Finset.mem_filter] at hx
    exact absurd (hX.1 hx.1 hj hx.2) hxj

theorem span_contractedOf_finset {F : Type*} [Field F] (X : Set S)
    {f : ContractedSemigroupAlgebra F S} (hf : f ∈ Submodule.span F (contractedOf F '' X)) :
    ∃ (s : Finset S) (c : S → F), (s : Set S) ⊆ X ∧ (∀ x ∈ s, c x ≠ 0) ∧
      f = ∑ x ∈ s, c x • contractedOf F x := by
  obtain ⟨l, hl, rfl⟩ := Finsupp.mem_span_image_iff_linearCombination F |>.mp hf
  refine ⟨l.support, l, fun x hx => hl hx, fun x hx => Finsupp.mem_support_iff.mp hx, ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

theorem exists_nonzero_letter {F : Type*} [Field F] (s : Finset S) (c : S → F)
    (hf : ∑ x ∈ s, c x • contractedOf F x ≠ 0) : ∃ j ∈ s, j ≠ 0 := by
  by_contra hne
  push Not at hne
  apply hf
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [hne x hx, contractedOf_zero, smul_zero]

theorem spanPowersNonzero_char (F : Type) [Field F] (p : ℕ) [CharP F p] (hp : p.Prime) (a : ℕ) :
    SpanPowersNonzero F (p ^ a) := by
  have : Fact p.Prime := ⟨hp⟩
  intro S _ _ X hX f hf hf0
  obtain ⟨s, c, hsX, hc, rfl⟩ := span_contractedOf_finset X hf
  obtain ⟨j, hj, hj0⟩ := exists_nonzero_letter s c hf0
  have hs : InjectivePowers (p ^ a) (s : Set S) :=
    ⟨hX.1.mono hsX, fun x hx => hX.2 x (hsX hx)⟩
  rw [contractedPow_eq]
  exact frobenius_contracted_ne_zero p a s hs c hj hj0 (pow_ne_zero _ (hc j hj))

end B0166
