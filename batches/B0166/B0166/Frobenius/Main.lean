module

public import B0166.Frobenius.BaseChange
public import B0166.Examples.MissingRoot
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section

namespace B0166

open Module Finset

theorem frobeniusSpanBound :
    ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
      ∀ (a : ℕ) (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
        p ^ a * finrank F (powerSpan μ (p ^ a)) ≤ finrank F A := by
  intro F _ p _ hp a A _ _ _ μ hμ hnil
  have := Fact.mk hp
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hμL := extendProduct_commAssoc (L := AlgebraicClosure F) μ hμ
  have hnilL := extendProduct_nilpotent (L := AlgebraicClosure F) μ hnil
  have h1 := frobenius_span_closed (K := AlgebraicClosure F) p a _ _ hμL hnilL
  rw [Module.finrank_fin_fun] at h1
  have e1 := powerSpan_eq_span_basis μ hμ p a (Module.finBasis F A)
  have e2 := powerSpan_eq_span_basis (extendProduct (AlgebraicClosure F) μ) hμL p a
    (Pi.basisFun (AlgebraicClosure F) (Fin (finrank F A)))
  have e3 : (fun i => power (extendProduct (AlgebraicClosure F) μ) (p ^ a)
      (Pi.basisFun (AlgebraicClosure F) (Fin (finrank F A)) i)) =
        fun i => extendMap F (AlgebraicClosure F) A (power μ (p ^ a) (Module.finBasis F A i)) := by
    funext i
    rw [extendMap_power, extendMap_basis]
  rw [e2, e3, finrank_span_extendMap, ← e1] at h1
  exact h1

theorem powerSpan_restrict {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (μ : BilinearProduct F A) (hμ : IsCommAssocProduct μ) (p : ℕ) [Fact p.Prime] [CharP F p]
    (a : ℕ) : ∀ x ∈ powerSpan μ (p ^ a), ∀ y ∈ powerSpan μ (p ^ a),
      μ x y ∈ powerSpan μ (p ^ a) :=
  fun _ hx _ hy => powerSpan_mul_mem μ hμ p a hx hy

theorem nilpotent_restrict {F A : Type} [Field F] [AddCommGroup A] [Module F A]
    (μ : BilinearProduct F A) (W : Submodule F A) (hW : ∀ x ∈ W, ∀ y ∈ W, μ x y ∈ W)
    (hnil : IsNilpotentProduct (binaryProduct μ)) :
    IsNilpotentProduct (binaryProduct (restrictProduct μ W hW)) := by
  obtain ⟨k, hk⟩ := hnil
  exact ⟨k, restrict_productsVanish μ W hW hk⟩

theorem exists_prime_pow_root {F : Type} [Field F] (p : ℕ)
    (hsurj : Function.Surjective fun t : F => t ^ p) (b : ℕ) (c : F) :
    ∃ d : F, d ^ (p ^ b) = c := by
  induction b generalizing c with
  | zero => exact ⟨c, by rw [pow_zero, pow_one]⟩
  | succ b ih =>
    obtain ⟨e, he⟩ := hsurj c
    obtain ⟨d, hd⟩ := ih e
    exact ⟨d, by rw [pow_succ, pow_mul, hd]; exact he⟩

theorem perfect_power_bound (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hsurj : Function.Surjective fun t : F => t ^ p) (b : ℕ) :
    PowerSubspaceInequality F (p ^ b) := by
  intro A _ _ _ μ hμ hnil V hV
  obtain ⟨U, hUle, hUrank, -⟩ := exists_powerSpan_subspace μ hμ p b V
    (exists_prime_pow_root p hsurj b) hV
  have h1 := frobeniusSpanBound F p (Fact.out) b A μ hμ hnil
  calc p ^ b * finrank F V = p ^ b * finrank F U := by rw [hUrank]
    _ ≤ p ^ b * finrank F (powerSpan μ (p ^ b)) :=
        Nat.mul_le_mul_left _ (Submodule.finrank_mono hUle)
    _ ≤ finrank F A := h1

theorem powerSubspaceBound :
    ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ), 0 < n →
      (CharZero F ∨ ∃ p a m : ℕ, p.Prime ∧ CharP F p ∧ n = p ^ a * m ∧ 1 ≤ m ∧ m < p) →
      PowerSubspaceInequality F n := by
  intro F _ _ n hn hchar A _ _ _ μ hμ hnil V hV
  rcases hchar with hc | ⟨p, a, m, hp, hcp, rfl, hm1, hmp⟩
  · exact corePowerBound F n hn (fun i h1 _ => Nat.cast_ne_zero.mpr (by omega)) A μ hμ hnil V hV
  have := Fact.mk hp
  have hq := one_le_prime_pow p a
  have hR := powerSpan_restrict μ hμ p a
  let μR := restrictProduct μ (powerSpan μ (p ^ a)) hR
  have hμR := restrict_commAssoc μ _ hR hμ
  have hnilR := nilpotent_restrict μ _ hR hnil
  have hVq : ∀ v ∈ V, v ≠ 0 → power μ (p ^ a) v ≠ 0 := by
    intro v hv hv0 h0
    apply hV v hv hv0
    rw [power_mul μ hμ hq hm1, h0, power_zero_vector]
  obtain ⟨U, hUle, hUrank, hUpow⟩ := exists_powerSpan_subspace μ hμ p a V
    (fun c => IsAlgClosed.exists_pow_nat_eq c (by omega)) hVq
  let U' := U.comap (powerSpan μ (p ^ a)).subtype
  have hU'rank : finrank F U' = finrank F U := (Submodule.comapSubtypeEquivOfLe hUle).finrank_eq
  have hU' : NonzeroPowers μR m U' := by
    intro w hw hw0 h0
    obtain ⟨v, hv, hvw⟩ := hUpow w hw
    have hpow : power μ (p ^ a * m) v = 0 := by
      rw [power_mul μ hμ hq hm1, hvw, ← restrict_power μ _ hR m w]
      show ((power μR m w : powerSpan μ (p ^ a)) : A) = 0
      rw [h0]
      rfl
    have hv0 : v = 0 := by
      by_contra hne
      exact hV v hv hne hpow
    apply hw0
    apply Subtype.ext
    rw [← hvw, hv0, power_zero_vector]
    rfl
  have h1 := corePowerBound F m (by omega) (fun i h1 h2 => natCast_ne_zero_of_lt p h1 (by omega))
    _ μR hμR hnilR U' hU'
  have h2 := frobeniusSpanBound F p hp a A μ hμ hnil
  calc p ^ a * m * finrank F V = p ^ a * (m * finrank F U') := by rw [hU'rank, hUrank]; ring
    _ ≤ p ^ a * finrank F (powerSpan μ (p ^ a)) := Nat.mul_le_mul_left _ h1
    _ ≤ finrank F A := h2

theorem perfectFieldCriterion :
    ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
      ∀ a : ℕ, 0 < a →
        (PowerSubspaceInequality F (p ^ a) ↔ Function.Surjective (fun t : F => t ^ p)) := by
  intro F _ p _ hp a ha
  have := Fact.mk hp
  constructor
  · intro hineq
    by_contra hns
    obtain ⟨c, hc⟩ : ∃ c : F, ∀ b : F, b ^ p ≠ c := by
      by_contra h
      push Not at h
      exact hns h
    have hc' : ∃ c : F, ∀ b : F, b ^ (p ^ a) ≠ c := by
      refine ⟨c, fun b hb => hc (b ^ (p ^ (a - 1))) ?_⟩
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel ha, hb]
    have h2 : 2 ≤ p ^ a := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    obtain ⟨μ, V, hμ, hvan, -, hV, hlt⟩ := missingRootPlane F (p ^ a) h2 hc'
    have := hineq _ μ hμ ⟨_, hvan⟩ V hV
    omega
  · intro hsurj
    exact perfect_power_bound F p hsurj a

theorem frobeniusPowerSpaceBound :
    ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
      ∀ (a : ℕ) (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
        (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
        ∀ W : Submodule F A, ConsistsOfPowers μ (p ^ a) W → p ^ a * finrank F W ≤ finrank F A := by
  intro F _ p _ hp a A _ _ _ μ hμ hnil W hW
  have hle : W ≤ powerSpan μ (p ^ a) := by
    intro w hw
    obtain ⟨r, rfl⟩ := hW w hw
    exact Submodule.subset_span ⟨r, rfl⟩
  calc p ^ a * finrank F W ≤ p ^ a * finrank F (powerSpan μ (p ^ a)) :=
        Nat.mul_le_mul_left _ (Submodule.finrank_mono hle)
    _ ≤ finrank F A := frobeniusSpanBound F p hp a A μ hμ hnil

theorem frobeniusRootBound :
    ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
      ∀ a b j : ℕ, 1 ≤ j → j < p →
        (IsAlgClosed F ∨ (j = 1 ∧ (b = 0 ∨ Function.Surjective (fun t : F => t ^ p)))) →
        ∀ (A : Type) [AddCommGroup A] [Module F A] [FiniteDimensional F A]
          (μ : BilinearProduct F A), IsCommAssocProduct μ → IsNilpotentProduct (binaryProduct μ) →
          ∀ U : Submodule F A, HasRootsWithNonzeroPower μ (p ^ a) (p ^ a * (p ^ b * j)) U →
            p ^ a * (p ^ b * j) * finrank F U ≤ finrank F A := by
  intro F _ p _ hp a b j hj1 hjp hfield A _ _ _ μ hμ hnil U hU
  have := Fact.mk hp
  have hq := one_le_prime_pow p a
  have hR := powerSpan_restrict μ hμ p a
  let μR := restrictProduct μ (powerSpan μ (p ^ a)) hR
  have hμR := restrict_commAssoc μ _ hR hμ
  have hnilR := nilpotent_restrict μ _ hR hnil
  have hle : U ≤ powerSpan μ (p ^ a) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]
      exact Submodule.zero_mem _
    obtain ⟨r, rfl, -⟩ := hU w hw hw0
    exact Submodule.subset_span ⟨r, rfl⟩
  have hh : 1 ≤ p ^ b * j := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ hp.ne_zero) (by omega))
  let U' := U.comap (powerSpan μ (p ^ a)).subtype
  have hU'rank : finrank F U' = finrank F U := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hU' : NonzeroPowers μR (p ^ b * j) U' := by
    intro w hw hw0 h0
    have hw0' : (w : A) ≠ 0 := fun h => hw0 (Subtype.ext h)
    obtain ⟨r, hr, hrn⟩ := hU w hw hw0'
    apply hrn
    rw [power_mul μ hμ hq hh, hr, ← restrict_power μ _ hR _ w]
    show ((power μR (p ^ b * j) w : powerSpan μ (p ^ a)) : A) = 0
    rw [h0]
    rfl
  have h1 : p ^ b * j * finrank F U' ≤ finrank F (powerSpan μ (p ^ a)) := by
    rcases hfield with hac | ⟨rfl, hb⟩
    · exact powerSubspaceBound F (p ^ b * j) (by omega)
        (Or.inr ⟨p, b, j, hp, inferInstance, rfl, hj1, hjp⟩) _ μR hμR hnilR U' (by
          simpa using hU')
    · rw [mul_one] at hU' ⊢
      rcases hb with rfl | hsurj
      · rw [pow_zero, one_mul]
        exact Submodule.finrank_le U'
      · exact perfect_power_bound F p hsurj b _ μR hμR hnilR U' hU'
  have h2 := frobeniusSpanBound F p hp a A μ hμ hnil
  calc p ^ a * (p ^ b * j) * finrank F U = p ^ a * (p ^ b * j * finrank F U') := by
        rw [hU'rank]; ring
    _ ≤ p ^ a * finrank F (powerSpan μ (p ^ a)) := Nat.mul_le_mul_left _ h1
    _ ≤ finrank F A := h2

end B0166
