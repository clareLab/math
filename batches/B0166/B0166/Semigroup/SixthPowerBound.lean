module

public import B0166.Semigroup.SignedLowerBound
public import B0166.Semigroup.SixthPowerTables

@[expose] public section

noncomputable section

namespace B0166

open Finset

variable {S : Type} [SemigroupWithZero S] [IsMulCommutative S]

omit [IsMulCommutative S] in
theorem signedSum_map {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (X : Finset S)
    (ε : S → ℤ) : mapContracted φ (signedSum K X ε) = signedSum L X ε := by
  simp only [signedSum, mapContracted_sum, mapContracted_smul, mapContracted_of, map_intCast]

theorem sign_cube_zmod {e : ℤ} (he : e = 1 ∨ e = -1) : ((e : ZMod 3)) ^ 3 = e := by
  rcases he with rfl | rfl <;> decide

theorem sign_sq {e : ℤ} (he : e = 1 ∨ e = -1) : e * e = 1 := by
  rcases he with rfl | rfl <;> norm_num

theorem sign_eq_of_mul {e f : ℤ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1) (h : e * f = 1) :
    e = f := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> first | rfl | norm_num at h

theorem sign_mul_of_zmod {e f : ℤ} (he : e = 1 ∨ e = -1) (hf : f = 1 ∨ f = -1)
    (h : (((1 + (e * f + e * f)) : ℤ) : ZMod 3) = 0) : e * f = 1 := by
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> revert h <;> decide

open scoped Classical in
theorem sixth_power_coeff_zmod (X : Finset S) (ε : S → ℤ) (hX : InjectivePowers 6 (X : Set S))
    (hs : ∀ x ∈ X, ε x = 1 ∨ ε x = -1)
    (hz : power (contractedProduct (ZMod 3) S) 6 (signedSum (ZMod 3) X ε) = 0) {x₀ : S}
    (hx₀ : x₀ ∈ X) (hx₀0 : x₀ ≠ 0) :
    (((1 + ∑ p ∈ X.offDiag with semigroupPower 3 p.1 * semigroupPower 3 p.2 =
      semigroupPower 6 x₀, ε p.1 * ε p.2 : ℤ)) : ZMod 3) = 0 := by
  classical
  have hcomm := contractedProduct_commAssoc (K := ZMod 3) (S := S)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set μ := contractedProduct (ZMod 3) S
  have h3 : power μ 3 (signedSum (ZMod 3) X ε) =
      ∑ x ∈ X, (ε x : ZMod 3) • contractedOf (ZMod 3) (semigroupPower 3 x) := by
    have := power_sum_char μ hcomm 3 1 X fun x => (ε x : ZMod 3) • contractedOf (ZMod 3) x
    rw [pow_one] at this
    rw [signedSum, this]
    refine sum_congr rfl fun x hx => ?_
    rw [power_smul _ (by norm_num), contractedOf_power, sign_cube_zmod (hs x hx)]
  have h6 : power μ 6 (signedSum (ZMod 3) X ε) =
      ∑ p ∈ X ×ˢ X, ((ε p.1 : ZMod 3) * ε p.2) •
        contractedOf (ZMod 3) (semigroupPower 3 p.1 * semigroupPower 3 p.2) := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, power_mul μ hcomm (by norm_num) (by norm_num), h3,
      power_two, sum_product]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_sum, smul_smul]
    simp only [μ, contractedProduct_of]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [mul_comm (ε v : ZMod 3)]
  have hx6 : semigroupPower 6 x₀ ≠ 0 := hX.2 x₀ hx₀ hx₀0
  have hc := congrArg (fun f => f ⟨semigroupPower 6 x₀, hx6⟩) hz
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hc
  rw [h6, contracted_coeff_sum, ← diag_union_offDiag, filter_union,
    sum_union (disjoint_filter_filter (disjoint_diag_offDiag X))] at hc
  have hdiag : (X.diag.filter fun p : S × S =>
      semigroupPower 3 p.1 * semigroupPower 3 p.2 = semigroupPower 6 x₀) = {(x₀, x₀)} := by
    ext p
    simp only [mem_filter, mem_diag, mem_singleton]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      rw [← hp2, ← semigroupPower_add (by norm_num) (by norm_num)] at hp3
      have := hX.1 hp1 hx₀ hp3
      exact Prod.ext this (hp2 ▸ this)
    · rintro rfl
      exact ⟨⟨hx₀, rfl⟩, (semigroupPower_add (by norm_num) (by norm_num) x₀).symm⟩
  rw [hdiag, sum_singleton] at hc
  push_cast
  have hsq : ((ε x₀ : ZMod 3)) * ε x₀ = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod 3) (sign_sq (hs x₀ hx₀))
    push_cast at this
    exact this
  rw [hsq] at hc
  exact hc

theorem sixth_lower_bound (F : Type) [Field F] [CharZero F] (X : Finset S) (ε : S → ℤ)
    (h0 : 0 ∉ X) (hX : InjectivePowers 6 (X : Set S)) (hs : ∀ x ∈ X, ε x = 1 ∨ ε x = -1)
    (hne : signedSum F X ε ≠ 0) (hz : contractedPow 6 (signedSum F X ε) = 0) : 4 ≤ X.card := by
  classical
  have hzZ : power (contractedProduct ℤ S) 6 (signedSum ℤ X ε) = 0 := by
    apply mapContracted_injective (Int.castRingHom F) Int.cast_injective
    rw [mapContracted_power, signedSum_map, ← contractedPow_eq, hz, mapContracted_zero]
  have hz3 : power (contractedProduct (ZMod 3) S) 6 (signedSum (ZMod 3) X ε) = 0 := by
    have := mapContracted_power (Int.castRingHom (ZMod 3)) 6 (signedSum ℤ X ε)
    rw [hzZ, mapContracted_zero, signedSum_map] at this
    exact this.symm
  have hX0 : ∀ x ∈ X, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  let A : S → Finset (S × S) := fun x₀ => X.offDiag.filter fun p =>
    semigroupPower 3 p.1 * semigroupPower 3 p.2 = semigroupPower 6 x₀
  have key : ∀ x₀ ∈ X, (((1 + ∑ p ∈ A x₀, ε p.1 * ε p.2 : ℤ)) : ZMod 3) = 0 :=
    fun x₀ hx₀ => sixth_power_coeff_zmod X ε hX hs hz3 hx₀ (hX0 x₀ hx₀)
  have hsymm : ∀ x₀ p, p ∈ A x₀ → p.swap ∈ A x₀ := by
    intro x₀ p hp
    simp only [A, mem_filter, mem_offDiag] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.1.1, Ne.symm hp.1.2.2⟩, by rw [Prod.fst_swap, Prod.snd_swap, mul_comm',
      hp.2]⟩
  have htwo : ∀ x₀ ∈ X, 2 ≤ (A x₀).card := by
    intro x₀ hx₀
    have hnonempty : (A x₀).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have := key x₀ hx₀
      rw [hemp, sum_empty, add_zero, Int.cast_one] at this
      exact absurd this (by decide)
    obtain ⟨p, hp⟩ := hnonempty
    have hne' : p ≠ p.swap := by
      intro h
      have hp' := hp
      simp only [A, mem_filter, mem_offDiag] at hp'
      exact hp'.1.2.2 (congrArg Prod.fst h)
    have hsub : ({p, p.swap} : Finset (S × S)) ⊆ A x₀ := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact hp
      · exact hsymm x₀ p hp
    calc 2 = ({p, p.swap} : Finset (S × S)).card := (card_pair hne').symm
      _ ≤ (A x₀).card := card_le_card hsub
  have hdisj : ∀ x₀ ∈ X, ∀ x₁ ∈ X, x₀ ≠ x₁ → Disjoint (A x₀) (A x₁) := by
    intro x₀ hx₀ x₁ hx₁ hne'
    rw [disjoint_left]
    intro p hp hp'
    simp only [A, mem_filter] at hp hp'
    exact hne' (hX.1 hx₀ hx₁ (hp.2.symm.trans hp'.2))
  have hsub : X.biUnion A ⊆ X.offDiag := by
    intro p hp
    simp only [mem_biUnion, A, mem_filter] at hp
    obtain ⟨_, _, hp, _⟩ := hp
    exact hp
  have hcard : (X.biUnion A).card = ∑ x₀ ∈ X, (A x₀).card :=
    card_biUnion fun x₀ hx₀ x₁ hx₁ hne' => hdisj x₀ hx₀ x₁ hx₁ hne'
  have hoff : X.offDiag.card = X.card * X.card - X.card := offDiag_card X
  have hlow : 2 * X.card ≤ ∑ x₀ ∈ X, (A x₀).card := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum X _ 2 htwo
  have hup : ∑ x₀ ∈ X, (A x₀).card ≤ X.card * X.card - X.card := by
    rw [← hcard, ← hoff]
    exact card_le_card hsub
  have hpos : 0 < X.card := by
    rw [card_pos]
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hne
    rw [hemp, signedSum, sum_empty]
  by_contra hlt
  push Not at hlt
  have hd3 : X.card = 3 := by
    rcases Nat.lt_or_ge X.card 3 with h | h
    · interval_cases h' : X.card <;> omega
    · omega
  rw [hd3] at hlow hup hoff
  have heach : ∀ x₀ ∈ X, (A x₀).card = 2 := by
    intro x₀ hx₀
    by_contra hc
    have h3 : 3 ≤ (A x₀).card := by have := htwo x₀ hx₀; omega
    have hrest : 2 * (X.erase x₀).card ≤ ∑ x ∈ X.erase x₀, (A x).card := by
      rw [mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ 2 fun x hx => htwo x (mem_of_mem_erase hx)
    rw [card_erase_of_mem hx₀, hd3] at hrest
    have := add_sum_erase X (fun x => (A x).card) hx₀
    omega
  have hcover : X.biUnion A = X.offDiag := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [hcard, hoff]
    omega
  have hpairs : ∀ p ∈ X.offDiag, ε p.1 * ε p.2 = 1 := by
    intro p hp
    rw [← hcover, mem_biUnion] at hp
    obtain ⟨x₀, hx₀, hpA⟩ := hp
    have hne' : p ≠ p.swap := by
      intro h
      have hp' := hpA
      simp only [A, mem_filter, mem_offDiag] at hp'
      exact hp'.1.2.2 (congrArg Prod.fst h)
    have hAeq : A x₀ = {p, p.swap} := by
      symm
      refine eq_of_subset_of_card_le ?_ ?_
      · intro q hq
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact hpA
        · exact hsymm x₀ p hpA
      · rw [heach x₀ hx₀, card_pair hne']
    have := key x₀ hx₀
    rw [hAeq, sum_pair hne', Prod.fst_swap, Prod.snd_swap, mul_comm (ε p.2)] at this
    have hp' : p ∈ X.offDiag := (mem_filter.mp hpA).1
    have hp1 : p.1 ∈ X := (mem_offDiag.mp hp').1
    have hp2 : p.2 ∈ X := (mem_offDiag.mp hp').2.1
    exact sign_mul_of_zmod (hs p.1 hp1) (hs p.2 hp2) this
  obtain ⟨x₀, hx₀⟩ := card_pos.mp hpos
  have hall : ∀ x ∈ X, ε x = ε x₀ := by
    intro x hx
    by_cases hxx : x = x₀
    · rw [hxx]
    · have := hpairs (x, x₀) (mem_offDiag.mpr ⟨hx, hx₀, hxx⟩)
      exact sign_eq_of_mul (hs x hx) (hs x₀ hx₀) this
  have hsum : signedSum ℤ X ε = (ε x₀) • ∑ x ∈ X, contractedOf ℤ x := by
    rw [signedSum, smul_sum]
    exact sum_congr rfl fun x hx => by rw [hall x hx, Int.cast_id]
  rw [hsum, power_smul _ (by norm_num)] at hzZ
  have he6 : ε x₀ ^ 6 = 1 := by rcases hs x₀ hx₀ with h | h <;> rw [h] <;> norm_num
  rw [he6, one_smul] at hzZ
  have hx6 : semigroupPower 6 x₀ ≠ 0 := hX.2 x₀ hx₀ (hX0 x₀ hx₀)
  have := (power_sum_coeff_pos X hx₀ 6 (by norm_num) hx6).2
  rw [hzZ] at this
  simp at this

theorem signedSixthPowers :
    SignedZeroPowerExample 6 10 ∧ SignedZeroPowerExample 6 4 ∧
    ∀ (F : Type) [Field F] [CharZero F] (S : Type) [SemigroupWithZero S] [IsMulCommutative S]
      (X : Finset S) (ε : S → ℤ), 0 ∉ X → InjectivePowers 6 (X : Set S) →
      (∀ x ∈ X, ε x = 1 ∨ ε x = -1) →
      signedSum F X ε ≠ 0 → contractedPow 6 (signedSum F X ε) = 0 → 4 ≤ X.card :=
  ⟨signedSixth_ten, signedSixth_four,
    fun F _ _ _S _ _ X ε h0 hX hs hne hz => sixth_lower_bound F X ε h0 hX hs hne hz⟩

end B0166
