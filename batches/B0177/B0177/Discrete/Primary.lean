module

public import B0177.Discrete.Sum

@[expose] public noncomputable section

namespace B0177

open PPFormula

universe u

namespace SylvesterRank

variable {R : Type u} [Ring R] (r : SylvesterRank R)

theorem exists_minimum_remainder {d : ℝ} (hd : 0 < d) (h : r.HasDenominator d) :
    ∃ k, ∀ i, r.remainderWeight k ≤ r.remainderWeight i := by
  classical
  have he (k : ℕ) : ∃ n : ℕ, d * r.remainderWeight k = n := by
    obtain ⟨z, hz⟩ := h.dim (rangeSmul (primeProduct k))
    have hz' : d * r.remainderWeight k = z := hz
    have hn : 0 ≤ (z : ℝ) := hz' ▸ mul_nonneg hd.le (r.remainderWeight_nonneg k)
    have h0 : 0 ≤ z := by exact_mod_cast hn
    exact ⟨z.toNat, by rw [hz', ← Int.cast_natCast, Int.toNat_of_nonneg h0]⟩
  choose n hn using he
  have hex : ∃ m, ∃ k, n k = m := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  refine ⟨k, fun i => (mul_le_mul_iff_right₀ hd).mp ?_⟩
  rw [hn, hn, hk]
  exact_mod_cast Nat.find_min' hex (show ∃ j, n j = n i from ⟨i, rfl⟩)

theorem remainder_implies {k i : ℕ} (h : k ≤ i) :
    (rangeSmul (primeProduct i) : PPFormula R Unit).Implies (rangeSmul (primeProduct k)) := by
  induction i, h using Nat.le_induction with
  | base => exact implies_refl _
  | succ i _ ih =>
    rw [primeProduct, Finset.prod_range_succ]
    exact implies_trans (rangeSmul_mul_implies' _ _) ih

theorem isDiscreteMultiple_remainder
    (h : ∀ p : ℕ, p.Prime → r.rankOf ((p : R) ^ 2) = r.rankOf (p : R))
    (k : ℕ) (hk : ∀ i, r.remainderWeight k ≤ r.remainderWeight i) :
    r.IsDiscreteMultiple (r.remainderWeight k)
      (r.restrictedRank (rangeSmul (primeProduct k))) := by
  refine r.isDiscreteMultiple_restrictedRank _ (rangeSmul_sMulClosed _) fun hw => ?_
  apply hasDiscreteRealization_of_prime_one
  intro p hp
  obtain ⟨l, _, hl⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
  let i := max k (l + 1)
  have hi : p ∣ primeProduct i := by
    rw [← hl]
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_right k _)))
  have hs := remainder_implies (R := R) (show k ≤ i from le_max_left _ _)
  have he := le_antisymm (dim_le_of_implies r hs) (hk i)
  have hi' : 0 < r.remainderWeight i := hw.trans_le he.symm.le
  obtain ⟨s, hs', hfull⟩ := r.remainder_eq i
  let A := (Matrix.of fun _ _ => (p : R) : RM R 1 1)
  have ha := hs' A
  rw [show s.rank A = 1 from hfull hi' p hi (h p hp), mul_one] at ha
  have ht : r.restrictedRank (rangeSmul (primeProduct i)) A ≤
      r.restrictedRank (rangeSmul (primeProduct k)) A := by
    refine dim_le_of_implies r fun M _ _ z hz => ?_
    rw [mem_map_sol] at hz ⊢
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, (mem_pow_sol _ _).2 fun j => hs M ((mem_pow_sol _ _).1 hx j), rfl⟩
  have hu := r.restrictedRank_le_cols (rangeSmul (primeProduct k)) A
  rw [Nat.cast_one, one_mul] at hu
  rw [rankOf, restriction_rank, div_eq_one_iff_eq hw.ne']
  exact le_antisymm hu ((he.symm.trans ha.symm).le.trans ht)

theorem IsRegular.hasDiscreteRealization {s : SylvesterRank R} (h : s.IsRegular) :
    s.HasDiscreteRealization := by
  by_cases hd : ∃ d : ℝ, 0 < d ∧ s.HasDenominator d
  · obtain ⟨d, h0, hd⟩ := hd
    obtain ⟨k, hk⟩ := s.exists_minimum_remainder h0 hd
    have hp (p : ℕ) (_ : p.Prime) := h.rankOf_natCast_sq p
    have ht := (s.isDiscreteMultiple_prime_sum k).add (s.isDiscreteMultiple_remainder hp k hk)
    have he := rank_eq_sum_restrictedRank s hp k (1 : RM R 1 1)
    simp only [rank_one, restrictedRank_one] at he
    change 1 = _ + s.remainderWeight k at he
    rw [← he] at ht
    obtain ⟨_, U, _, t, f, hU, hD, hF⟩ := ht
    refine ⟨U, inferInstance, t, f, hU one_pos, fun A => ?_, fun d h' => ?_⟩
    · have hA := hF A
      rw [one_mul] at hA
      exact hA.symm.trans (rank_eq_sum_restrictedRank s hp k A).symm
    · intro m n A
      simpa only [mul_one] using hD d h' A
  · obtain ⟨U, _, t, f, hU, hf⟩ := h
    refine ⟨U, inferInstance, t, f, hU, hf, fun d h' => ?_⟩
    rcases lt_trichotomy d 0 with hneg | rfl | hpos
    · refine (hd ⟨-d, neg_pos.mpr hneg, ?_⟩).elim
      intro m n A
      obtain ⟨z, hz⟩ := h' A
      exact ⟨-z, by rw [neg_mul, hz, Int.cast_neg]⟩
    · exact fun A => ⟨0, by simp⟩
    · exact (hd ⟨d, hpos, h'⟩).elim

end SylvesterRank

end B0177
