module

public import B0116.SpecialLinear.Height

@[expose] public section

namespace B0116

open Finset

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

def boxPairs (a : ZMod p) (e : ℤ) (m : ℕ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun s => ((s.2 : ℤ) : ZMod p) = a * (s.1 : ℤ) + e

omit hp in
theorem card_progression_le (c δ0 : ℤ) (ℓ : ℕ) (hp0 : 0 < p) (T : Finset ℤ)
    (hT : ∀ δ ∈ T, c ≤ δ ∧ δ ≤ c + ℓ ∧ δ ≡ δ0 [ZMOD p]) : #T ≤ ℓ / p + 1 := by
  have hp0' : (0 : ℤ) < p := by exact_mod_cast hp0
  have hcast : ((ℓ / p : ℕ) : ℤ) = (ℓ : ℤ) / p := Int.natCast_div ℓ p
  calc #T ≤ #(range (ℓ / p + 1)) := by
        refine card_le_card_of_injOn (fun δ => ((δ - c) / p).toNat) (fun δ hδ => ?_)
          (fun δ hδ δ' hδ' heq => ?_)
        · obtain ⟨h1, h2, -⟩ := hT δ (mem_coe.1 hδ)
          rw [mem_coe, mem_range]
          have h3 : (δ - c) / p ≤ (ℓ : ℤ) / p := Int.ediv_le_ediv hp0' (by linarith)
          have h0 : 0 ≤ (δ - c) / p := Int.ediv_nonneg (by linarith) hp0'.le
          show ((δ - c) / (p : ℤ)).toNat < ℓ / p + 1
          omega
        · obtain ⟨h1, -, h3⟩ := hT δ (mem_coe.1 hδ)
          obtain ⟨h1', -, h3'⟩ := hT δ' (mem_coe.1 hδ')
          have h0 : 0 ≤ (δ - c) / p := Int.ediv_nonneg (by linarith) hp0'.le
          have h0' : 0 ≤ (δ' - c) / p := Int.ediv_nonneg (by linarith) hp0'.le
          have hq : (δ - c) / p = (δ' - c) / p := by
            simp only at heq
            omega
          have hr : (δ - c) % p = (δ' - c) % p := Int.ModEq.sub_right c (h3.trans h3'.symm)
          have e1 := Int.mul_ediv_add_emod (δ - c) p
          have e2 := Int.mul_ediv_add_emod (δ' - c) p
          rw [hq, hr] at e1
          linarith
    _ = ℓ / p + 1 := card_range _

theorem card_boxPairs_le_nat (a : ZMod p) (e : ℤ) (m : ℕ) :
    #(boxPairs a e m) ≤ (m / rationalHeight p a + 1) *
      ((4 * rationalHeight p a * m) / p + 1) := by
  obtain ⟨u, v, hv, huv, hu, hvL⟩ := exists_rationalHeight_rep a
  set L := rationalHeight p a with hLdef
  have hL1 : 1 ≤ L := one_le_rationalHeight a
  set S := boxPairs a e m with hSdef
  have hmem : ∀ s ∈ S, s.1 < m ∧ s.2 < m ∧ ((s.2 : ℤ) : ZMod p) = a * (s.1 : ℤ) + e := by
    intro s hs
    simp only [hSdef, boxPairs, mem_filter, mem_product, mem_range] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2⟩
  have hvb : |v| ≤ L := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hvL
  have hub : |u| ≤ L := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hu
  let D : ℕ × ℕ → ℤ := fun s => v * s.2 - u * s.1
  have hD : ∀ s ∈ S, ((D s : ℤ) : ZMod p) = v * e := by
    intro s hs
    obtain ⟨-, -, h⟩ := hmem s hs
    simp only [D]
    push_cast
    push_cast at h
    rw [h]
    have huv' : ((u : ℤ) : ZMod p) = a * v := huv
    rw [huv']
    ring
  have himage : #(S.image D) ≤ (4 * L * m) / p + 1 := by
    rcases S.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
    · rw [h, image_empty, card_empty]
      exact Nat.zero_le _
    refine card_progression_le (-(2 * L * m : ℤ)) (D s0) (4 * L * m) hp.out.pos _ fun δ hδ => ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hδ
    obtain ⟨h1, h2, -⟩ := hmem s hs
    have h1' : (s.1 : ℤ) ≤ m := by exact_mod_cast h1.le
    have h2' : (s.2 : ℤ) ≤ m := by exact_mod_cast h2.le
    have h1'' : (0 : ℤ) ≤ s.1 := Nat.cast_nonneg _
    have h2'' : (0 : ℤ) ≤ s.2 := Nat.cast_nonneg _
    have hv1 := abs_le.1 hvb
    have hu1 := abs_le.1 hub
    have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg L
    have e1 : -(L : ℤ) * s.2 ≤ v * s.2 := mul_le_mul_of_nonneg_right hv1.1 h2''
    have e2 : v * s.2 ≤ (L : ℤ) * s.2 := mul_le_mul_of_nonneg_right hv1.2 h2''
    have e3 : -(L : ℤ) * s.1 ≤ u * s.1 := mul_le_mul_of_nonneg_right hu1.1 h1''
    have e4 : u * s.1 ≤ (L : ℤ) * s.1 := mul_le_mul_of_nonneg_right hu1.2 h1''
    have e5 : (L : ℤ) * s.2 ≤ L * m := mul_le_mul_of_nonneg_left h2' hL0
    have e6 : (L : ℤ) * s.1 ≤ L * m := mul_le_mul_of_nonneg_left h1' hL0
    refine ⟨?_, ?_, ?_⟩
    · simp only [D]
      linarith
    · simp only [D]
      push_cast
      linarith
    · exact (ZMod.intCast_eq_intCast_iff _ _ _).1 ((hD s hs).trans (hD s0 hs0).symm)
  have hmax : L ≤ max u.natAbs v.natAbs := rationalHeight_le hv huv
  have hfiber : ∀ δ ∈ S.image D, #(S.filter fun s => D s = δ) ≤ m / L + 1 := by
    intro δ _
    have hline : ∀ s ∈ S, ∀ s' ∈ S, D s = D s' → ∃ r : ℤ, (s'.1 : ℤ) - s.1 = r * v ∧
        (s'.2 : ℤ) - s.2 = r * u := by
      intro s hs s' hs' hDs
      obtain ⟨-, -, h⟩ := hmem s hs
      obtain ⟨-, -, h'⟩ := hmem s' hs'
      refine lattice_eq_mul hv huv hu hvL (τ := (s'.1 : ℤ) - s.1) (σ := (s'.2 : ℤ) - s.2) ?_ ?_
      · push_cast at h h' ⊢
        rw [h, h']
        ring
      · simp only [D] at hDs
        linear_combination -hDs
    rcases le_max_iff.1 hmax with hmu | hmv
    · have huL : u.natAbs = L := le_antisymm hu hmu
      calc #(S.filter fun s => D s = δ) ≤ #(range (m / L + 1)) := by
            refine card_le_card_of_injOn (fun s => s.2 / L) (fun s hs => ?_)
              (fun s hs s' hs' heq => ?_)
            · rw [mem_coe, mem_filter] at hs
              rw [mem_coe, mem_range]
              have := (hmem s hs.1).2.1
              exact Nat.lt_succ_of_le (Nat.div_le_div_right this.le)
            · rw [mem_coe, mem_filter] at hs hs'
              obtain ⟨r, hr1, hr2⟩ := hline s hs.1 s' hs'.1 (hs.2.trans hs'.2.symm)
              simp only at heq
              have hq := Nat.div_add_mod s.2 L
              have hq' := Nat.div_add_mod s'.2 L
              have hm1 := Nat.mod_lt s.2 (by omega : 0 < L)
              have hm2 := Nat.mod_lt s'.2 (by omega : 0 < L)
              rw [heq] at hq
              have hσ : |(s'.2 : ℤ) - s.2| < L := by
                rw [abs_lt]
                constructor <;> omega
              rw [hr2, abs_mul, Int.abs_eq_natAbs u, huL] at hσ
              have hr0 : r = 0 := by
                by_contra hr0
                have : 1 ≤ |r| := Int.one_le_abs hr0
                nlinarith
              rw [hr0, zero_mul] at hr1 hr2
              exact Prod.ext (by omega) (by omega)
        _ = m / L + 1 := card_range _
    · have hvL' : v.natAbs = L := le_antisymm hvL hmv
      calc #(S.filter fun s => D s = δ) ≤ #(range (m / L + 1)) := by
            refine card_le_card_of_injOn (fun s => s.1 / L) (fun s hs => ?_)
              (fun s hs s' hs' heq => ?_)
            · rw [mem_coe, mem_filter] at hs
              rw [mem_coe, mem_range]
              have := (hmem s hs.1).1
              exact Nat.lt_succ_of_le (Nat.div_le_div_right this.le)
            · rw [mem_coe, mem_filter] at hs hs'
              obtain ⟨r, hr1, hr2⟩ := hline s hs.1 s' hs'.1 (hs.2.trans hs'.2.symm)
              simp only at heq
              have hq := Nat.div_add_mod s.1 L
              have hq' := Nat.div_add_mod s'.1 L
              have hm1 := Nat.mod_lt s.1 (by omega : 0 < L)
              have hm2 := Nat.mod_lt s'.1 (by omega : 0 < L)
              rw [heq] at hq
              have hτ : |(s'.1 : ℤ) - s.1| < L := by
                rw [abs_lt]
                constructor <;> omega
              rw [hr1, abs_mul, Int.abs_eq_natAbs v, hvL'] at hτ
              have hr0 : r = 0 := by
                by_contra hr0
                have : 1 ≤ |r| := Int.one_le_abs hr0
                nlinarith
              rw [hr0, zero_mul] at hr1 hr2
              exact Prod.ext (by omega) (by omega)
        _ = m / L + 1 := card_range _
  exact (card_le_mul_card_image (f := D) S (m / L + 1) hfiber).trans
    (Nat.mul_le_mul_left _ himage)

theorem card_boxPairs_le (a : ZMod p) (e : ℤ) (hp5 : 5 ≤ p) :
    (#(boxPairs a e (Nat.sqrt p)) : ℝ) ≤ 21 * Nat.sqrt p / rationalHeight p a := by
  set m := Nat.sqrt p with hm
  set L := rationalHeight p a with hL
  have hL1 : 1 ≤ L := one_le_rationalHeight a
  have hLm : L ≤ m + 1 := rationalHeight_le_sqrt_add_one a
  have hm2 : 2 ≤ m := by
    rw [hm, Nat.le_sqrt]
    omega
  have hmm : m * m ≤ p := Nat.sqrt_le p
  have h := card_boxPairs_le_nat a e m
  have h1 : m / L + 1 ≤ 3 * m / L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self m L
    have h3 : m % L + L * (m / L) = m := Nat.mod_add_div m L
    nlinarith [Nat.mod_lt m (by omega : 0 < L)]
  have h2 : (4 * L * m) / p + 1 ≤ 7 := by
    have h2a : 2 * m ≤ p := by nlinarith
    have h2b : 4 * L * m ≤ p * 6 := by nlinarith
    have := Nat.div_le_of_le_mul h2b
    omega
  have h4 : #(boxPairs a e m) ≤ 3 * m / L * 7 :=
    h.trans (Nat.mul_le_mul h1 h2)
  have h5 : ((3 * m / L : ℕ) : ℝ) ≤ 3 * m / L := by
    have := Nat.cast_div_le (α := ℝ) (m := 3 * m) (n := L)
    push_cast at this
    exact this
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
  calc (#(boxPairs a e m) : ℝ) ≤ ((3 * m / L * 7 : ℕ) : ℝ) := by exact_mod_cast h4
    _ = ((3 * m / L : ℕ) : ℝ) * 7 := by push_cast; ring
    _ ≤ 3 * m / L * 7 := by nlinarith
    _ = 21 * m / L := by ring

end

end B0116
