module

public import B0194.Rank.TracialColumn

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

variable {G I : Type*} [Group G] {q : F →* G} {Y : I → TracialRepresentation F}
  {l : Filter I}

theorem Approximates.limit_rank (h : Approximates q Y l) (hq : Function.Surjective q)
    {ω : Ultrafilter I} (hw : (ω : Filter I) ≤ l) :
    ∃ r : SylvesterRank (MonoidAlgebra ℂ G),
      (∀ m n (A : Mat (MonoidAlgebra ℂ G) m n), vnRank A ≤ r.rank A) ∧
      ∀ m n (A : Mat (MonoidAlgebra ℂ F) m n),
        Tendsto (fun i => (Y i).rank A) ω (𝓝 (r.rank (A.map (mapDomain q)))) := by
  obtain ⟨p, hp⟩ := SylvesterRank.exists_limit ω fun i => (Y i).sylvesterRank
  have hz (g : F) (hg : q g = 1) : p.scalarRank (single g 1 - 1) = 0 :=
    tendsto_nhds_unique (hp 1 1 (Matrix.of fun _ _ => single g 1 - 1)) ((h.2 g hg).mono_left hw)
  obtain ⟨r, hr⟩ := p.exists_quotient hq hz
  refine ⟨r, ?_, fun m n A => by rw [hr]; exact hp _ _ _⟩
  have h' : Approximates q Y (ω : Filter I) :=
    ⟨fun g => (h.1 g).mono_left hw, fun g hg => (h.2 g hg).mono_left hw⟩
  intro m n M
  obtain ⟨A, rfl⟩ := SylvesterRank.lift_matrix (mapDomainRingHom ℂ q)
    (mapDomainRingHom_surjective hq) M
  change vnRank (A.map (mapDomain q)) ≤ r.rank (A.map (mapDomain q))
  rw [hr, vnRank_eq_sum_markedRankTerm]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (m + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  choose x hx using fun j => exists_markedColumn_lt hq A j
    (sub_lt_self (markedRankTerm q A j) hd)
  let B : Mat (MonoidAlgebra ℂ F) n m := fun a b => x b a
  have he : ∑ j, (markedRankTerm q A j - δ) ≤ p.rank A := by
    refine le_trans ?_ ((h'.projection_bound (A * B) (hp _ _ _)).trans (p.rank_mul_le_left A B))
    exact Finset.sum_le_sum fun j _ => (hx j).le
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at he
  have hm : δ * (m + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

theorem Approximates.rangeRestrict (h : Approximates q Y l) :
    Approximates q.rangeRestrict Y l := by
  refine ⟨fun g => ?_, fun g hg => h.2 g (congrArg Subtype.val hg)⟩
  have he : q.rangeRestrict g = 1 ↔ q g = 1 :=
    ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  simp only [he]
  exact h.1 g

theorem Approximates.converges (h : Approximates q Y l) (hg : ClassLPlus G) :
    Converges q Y l := by
  intro m n A
  rw [← vnRank_rangeRestrict, Filter.tendsto_iff_ultrafilter]
  intro ω hw
  obtain ⟨r, hd, hr⟩ := h.rangeRestrict.limit_rank q.rangeRestrict_surjective hw
  have ht := hr m n A
  rw [(hg.maximalPreimages.of_injective q.range.subtype_injective).maximal r hd] at ht
  exact ht

end B0194.TracialRepresentation
