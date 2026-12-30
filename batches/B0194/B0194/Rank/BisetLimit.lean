module

public import B0194.Rank.BisetColumn

@[expose] public noncomputable section

namespace B0194.Biset

open Filter Topology MonoidAlgebra

universe u

variable {F G I : Type*} [Group F] [Group G] {q : F →* G} {X : I → Biset.{u} F}
  {l : Filter I} {m n : ℕ}

theorem Approximates.projection_bound [l.NeBot] (h : Approximates q X l)
    (A : Mat (MonoidAlgebra ℂ F) m m) {b : ℝ}
    (ht : Tendsto (fun i => (X i).rank.rank A) l (𝓝 b)) : columnForm q A ≤ b := by
  by_cases hb : columnForm q A ≤ 0
  · exact hb.trans (ge_of_tendsto' ht fun i => (X i).rank.rank_nonneg _)
  have hc : 0 < columnForm q A := lt_of_not_ge hb
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have he := h (tests (support A)) _ (div_pos hε hc)
  suffices columnForm q A - ε ≤ b by linarith
  apply ge_of_tendsto ht
  filter_upwards [he] with i hi
  obtain ⟨P, hp, hn⟩ := hi
  rw [rank_eq, le_div_iff₀ (by exact_mod_cast NeZero.pos (X i).n : 0 < ((X i).n : ℝ))]
  refine le_trans ?_ (columnForm_bound A P hp)
  have hm := mul_le_mul_of_nonneg_right hn hc.le
  rw [mul_right_comm, sub_mul, one_mul, div_mul_cancel₀ _ hc.ne'] at hm
  exact hm

theorem Approximates.lower_bound [l.NeBot] (h : Approximates q X l)
    (hq : Function.Surjective q) (r : SylvesterRank (MonoidAlgebra ℂ F))
    (hr : ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
      Tendsto (fun i => (X i).rank.rank A) l (𝓝 (r.rank A)))
    (A : Mat (MonoidAlgebra ℂ F) m n) : vnRank (A.map (mapDomain q)) ≤ r.rank A := by
  rw [vnRank_eq_sum_markedRankTerm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (m + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  choose x hx using fun j => exists_markedColumn_lt hq A j
    (sub_lt_self (markedRankTerm q A j) hd)
  let B : Mat (MonoidAlgebra ℂ F) n m := fun a b => x b a
  have he : ∑ j, (markedRankTerm q A j - δ) ≤ r.rank A := by
    refine le_trans ?_ ((h.projection_bound (A * B) (hr _ _ _)).trans (r.rank_mul_le_left A B))
    exact Finset.sum_le_sum fun j _ => (hx j).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at he
  have hm : δ * (m + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem Approximates.exists_rank {ω : Ultrafilter I} (h : Approximates q X (ω : Filter I))
    (hq : Function.Surjective q) :
    ∃ r : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ r.rank A) ∧
      ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
        Tendsto (fun i => (X i).rank.rank A) ω (𝓝 (r.rank (A.map (mapDomain q)))) := by
  obtain ⟨s, hs⟩ := SylvesterRank.exists_limit ω fun i => (X i).rank
  let f := mapDomainRingHom ℂ q
  have hf : Function.Surjective f := mapDomainRingHom_surjective hq
  have he (m n : ℕ) (A B : Mat (MonoidAlgebra ℂ F) m n) (hab : A.map f = B.map f) :
      s.rank A = s.rank B := by
    apply s.rank_eq_of_congruent
    refine Matrix.ext fun i j => ?_
    apply Quotient.sound (s := s.rankCongruence.toSetoid)
    change s.scalarRank (A i j - B i j) = 0
    have hz : f (A i j - B i j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun M => M i j) hab
    exact tendsto_nhds_unique (hs _ _ _) (h.scalarRank_zero (x := A i j - B i j) hz)
  obtain ⟨r, hr⟩ := SylvesterRank.exists_of_surjective f hf s he
  refine ⟨r, ?_, ?_⟩
  · intro m n A
    obtain ⟨B, rfl⟩ := SylvesterRank.lift_matrix f hf A
    rw [hr]
    exact h.lower_bound hq s hs B
  · intro m n A
    change Tendsto _ _ (𝓝 (r.rank (A.map f)))
    rw [hr]
    exact hs m n A

theorem Approximates.mono (h : Approximates q X l) {l' : Filter I} (hl : l' ≤ l) :
    Approximates q X l' := fun S ε hε => (h S ε hε).filter_mono hl

theorem Approximates.rangeRestrict (h : Approximates q X l) :
    Approximates q.rangeRestrict X l := by
  intro S ε hε
  filter_upwards [h S ε hε] with i hi
  obtain ⟨P, hp, he⟩ := hi
  refine ⟨P, fun a ha g hg => ?_, he⟩
  exact (hp a ha g hg).trans ⟨fun hq => Subtype.ext hq, fun hq => congrArg Subtype.val hq⟩

theorem Approximates.converges_of_maximal (h : Approximates q X l)
    (hm : MaximalComplexRank q.range) : Converges q X l := by
  intro m n A
  rw [← vnRank_rangeRestrict, Filter.tendsto_iff_ultrafilter]
  intro ω hω
  obtain ⟨r, hd, hr⟩ := (h.rangeRestrict.mono hω).exists_rank q.rangeRestrict_surjective
  have ht := hr m n A
  rw [hm r hd] at ht
  exact ht

theorem Approximates.converges_of_classLPlus (h : Approximates q X l) (hg : ClassLPlus G) :
    Converges q X l :=
  h.converges_of_maximal (hg.maximalPreimages.of_injective q.range.subtype_injective).maximal

end B0194.Biset
