module

public import B0189.Haemers.RankRatios

@[expose] public section

noncomputable section

namespace B0189.FittingPencil

open Statements Matrix B0189.LinearPencil B0189.Pencil

variable {G : Graph} {n m : ℕ}

theorem ratio_le (hn : 0 < n) (hm : 0 < m)
    (hd : Degenerates (copies n (source G)) (copies m (target G))) :
    (m : ℝ) / n ≤ fittingRate G Set.univ := by
  obtain ⟨h, he⟩ := exists_degeneration hd
  exact le_csSup (show BddAbove (ratios G) from ⟨_, upper_bound (order_mem G)⟩)
    (Or.inr ⟨n, m, h, hn, hm, Set.mem_univ _, he, rfl⟩)

theorem rate_pos (hg : 0 < G.n) : 0 < fittingRate G Set.univ := by
  obtain ⟨_, n, m, hn, hm, hd, rfl⟩ :=
    ratioSet_nonempty (Q := target G) (spans hg)
  exact lt_of_lt_of_le (by positivity) (ratio_le hn hm hd)

theorem reciprocal_le (hg : 0 < G.n) {c : ℝ}
    (hc : IsGLB (ratioSet (source G) (target G)) c) :
    1 / fittingRate G Set.univ ≤ c := by
  refine hc.2 ?_
  rintro _ ⟨n, m, hn, hm, hd, rfl⟩
  have he := ratio_le hn hm hd
  rw [div_le_iff₀ (by positivity)] at he
  rw [div_le_div_iff₀ (rate_pos hg) (by positivity), one_mul, mul_comm (n : ℝ)]
  exact he

theorem product_zero (i j k l : Fin G.n) :
    pencilMatrix (source G) i j * pencilMatrix (source G) k l = 0 := by
  let I := Ideal.span (Set.range
    (MvPolynomial.X : Fin (size G) → MvPolynomial (Fin (size G)) ℂ))
  have h (u v : Fin G.n) :
      ∑ a, MvPolynomial.C (source G a u v) * MvPolynomial.X a ∈ I := by
    refine Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _ ?_
    exact Ideal.subset_span ⟨a, rfl⟩
  unfold pencilMatrix
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, pow_two]
  exact Ideal.mul_mem_mul (h i j) (h k l)

theorem minimum : FittingRankMinimum := by
  intro G hg s
  obtain ⟨c, hc, _, ⟨ρ, hp, he⟩, _⟩ :=
    pencil_duality_degeneration _ _ _ _ _ (source G) (target G) (size_pos G) (spans hg)
  let p := ρ.toFun G.n G.n (pencilMatrix (source G))
  let q := ρ.toFun 1 1 (pencilMatrix (target G))
  change 0 < p at hp
  have ht := rate_pos hg
  have hu : 1 / fittingRate G Set.univ ≤ q / p := he ▸ reciprocal_le hg hc
  have hq : 0 < q := by
    have h := (le_div_iff₀ hp).mp hu
    exact lt_of_lt_of_le (by positivity) h
  have hle : p / q ≤ fittingRate G Set.univ := by
    rw [div_le_div_iff₀ ht hp, one_mul, mul_comm q] at hu
    exact (div_le_iff₀ hq).mpr hu
  have hm : p / q ∈ fittingRankRatios G s := by
    refine ⟨SquareZeroAlgebra (size G), inferInstance, inferInstance, toRank ρ,
      pencilMatrix (source G), generator ((index G).symm none), ?_, ?_,
      fun _ => product_zero, ?_, ?_⟩
    · rw [pencilMatrix_eq_ev]
      exact ev_diagonal _
    · rw [pencilMatrix_eq_ev]
      exact fun _ _ h => ev_zero _ h
    · unfold q at hq
      rw [pencilMatrix_eq_ev, ev_target] at hq
      exact hq
    · unfold q
      rw [pencilMatrix_eq_ev (target G), ev_target]
      rfl
  refine ⟨⟨(le_antisymm hle (rate_le hm)) ▸ hm, fun _ hx => rate_le hx⟩, ?_⟩
  have hd : ∀ v, pencilMatrix (source G) v v = generator ((index G).symm none) := by
    rw [pencilMatrix_eq_ev]
    exact ev_diagonal _
  have hz : ∀ v w, ¬ G.rel v w → pencilMatrix (source G) v w = 0 := by
    rw [pencilMatrix_eq_ev]
    exact fun _ _ h => ev_zero _ h
  refine ⟨toRank ρ, pencilMatrix (source G), generator ((index G).symm none), hd, hz,
    product_zero, ?_, ?_⟩
  · unfold q at hq
    rw [pencilMatrix_eq_ev, ev_target] at hq
    exact hq
  · refine (le_antisymm hle (rate_le hm)).symm.trans ?_
    unfold q
    rw [pencilMatrix_eq_ev (target G), ev_target]
    rfl

theorem exists_strict_degeneration (hg : 0 < G.n) {b : ℕ} {s : Prop}
    (h : ∀ x ∈ fittingRankRatios G s, (b : ℝ) < x) :
    ∃ n m k, 0 < n ∧ b * n < m ∧ IsFittingPencilDegeneration G n m k := by
  have ht := h _ (minimum G hg s).1.1
  obtain ⟨x, hx, hlt⟩ := exists_lt_of_lt_csSup
    (show (ratios G).Nonempty from ⟨0, Or.inl rfl⟩) ht
  rcases hx with rfl | ⟨n, m, k, hn, _, _, hd, rfl⟩
  · exact (not_lt_of_ge (Nat.cast_nonneg _) hlt).elim
  rw [lt_div_iff₀ (by positivity)] at hlt
  exact ⟨n, m, k, hn, by exact_mod_cast hlt, hd⟩

end B0189.FittingPencil

end
