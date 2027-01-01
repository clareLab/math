module

public import B0194.Rank.LocalDegree
public import B0194.Rank.LeadingCoefficient
public import B0194.Rank.DivisionRank
public import B0194.Rank.RegularRankLimit

@[expose] public noncomputable section

namespace B0194.FiniteQuotientFamily

open MonoidAlgebra Filter Topology
open scoped Classical

universe u v

variable {G I : Type u} [Group G] (P : FiniteQuotientFamily G I) {ω : Ultrafilter I}

theorem exists_uniform_coefficient (h : P.Growing ω) (T : Finset G) (ht : T.Nonempty) :
    ∃ g ∈ T, ∀ δ : ℝ, 0 < δ → ∀ᶠ i in (ω : Filter I),
      ∀ (E : Type v) [DivisionRing E] (m n : ℕ) (a : G → Mat E m n),
        (rowRank (a g) : ℝ) ≤
          (1 + δ) * regularRank ((groupMatrix a T).map (mapDomain (P.π i))) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain ⟨x, hx⟩ := ht
    by_cases hn : ∃ g ∈ T, g ≠ x
    · obtain ⟨f, hx', ⟨y, hy, hy'⟩, he⟩ := P.exists_nonconstant_degree h T x hx hn
      obtain ⟨z, hz, hm⟩ := T.exists_max_image f ⟨x, hx⟩
      let V := T.filter fun g => f g = f z
      have hv : V ⊂ T := by
        refine ⟨Finset.filter_subset _ _, fun hh => hy' ?_⟩
        exact (Finset.mem_filter.mp (hh hy)).2.trans
          ((Finset.mem_filter.mp (hh hx)).2.symm.trans hx')
      obtain ⟨g, hg, hg'⟩ := ih V hv ⟨z, Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
      refine ⟨g, hv.1 hg, ?_⟩
      intro δ hd
      let η := δ / (2 + δ)
      have hη : 0 < η := by unfold η; positivity
      have heq : (1 + δ / 2) * (1 + η) = 1 + δ := by
        have hη' : η * (2 + δ) = δ := div_mul_cancel₀ _ (by positivity)
        linarith
      filter_upwards [he η hη, hg' _ (half_pos hd)] with i hi hi'
      obtain ⟨S, U, b, c, hs', hu, hb⟩ := hi
      intro E _ m n a
      rw [← heq, mul_assoc]
      exact (hi' E m n a).trans (mul_le_mul_of_nonneg_left
        (regularRank_leading_coefficient_le a T _ f _ hm S b c
          (fun g hg x hx => (hb g hg x hx).2) (fun g hg x hx => (hb g hg x hx).1) hs' hu)
        (by positivity))
    · push Not at hn
      refine ⟨x, hx, fun δ hd => Eventually.of_forall fun i => ?_⟩
      intro E _ m n a
      have ht : T = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, hn⟩
      have he : groupMatrix a T = (a x).map (single x) := by
        ext i j
        simp [groupMatrix, ht]
      rw [← finiteImageRank_eq, he, SylvesterRank.rank_single]
      exact le_mul_of_one_le_left (by positivity) (by linarith)

theorem eventually_coefficient_le {l : Filter I} (h : P.Growing l) (T : Finset G)
    (ht : T.Nonempty) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in l, ∃ g ∈ T, ∀ (E : Type v) [DivisionRing E] (m n : ℕ) (a : G → Mat E m n),
      (rowRank (a g) : ℝ) ≤
          (1 + δ) * regularRank ((groupMatrix a T).map (mapDomain (P.π i))) := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro ω hω
  have hw : P.Growing ω := fun H hn hg => (h H hn hg).mono_left hω
  obtain ⟨g, hg, he⟩ := P.exists_uniform_coefficient hw T ht
  exact (he δ hd).mono fun i hi => ⟨g, hg, hi⟩

theorem exists_coefficient_le (h : P.Growing ω) (T : Finset G) (ht : T.Nonempty) :
    ∃ g ∈ T, ∀ (E : Type v) [DivisionRing E] (s : SylvesterRank (MonoidAlgebra E G)),
      (∀ m n (A : Mat (MonoidAlgebra E G) m n),
        Tendsto (fun i => regularRank (A.map (mapDomain (P.π i)))) ω (𝓝 (s.rank A))) →
      ∀ m n (a : G → Mat E m n), (rowRank (a g) : ℝ) ≤ s.rank (groupMatrix a T) := by
  obtain ⟨g, hg, he⟩ := P.exists_uniform_coefficient h T ht
  refine ⟨g, hg, ?_⟩
  intro E _ s hs m n a
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let r := s.rank (groupMatrix a T)
  have hr : 0 ≤ r := s.rank_nonneg _
  let δ := ε / (r + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hl : (rowRank (a g) : ℝ) ≤ (1 + δ) * r :=
    ge_of_tendsto (tendsto_const_nhds.mul (hs _ _ _)) ((he δ hd).mono fun i hi => hi E m n a)
  have hd' : δ * (r + 1) = ε := div_mul_cancel₀ _ (by positivity)
  change _ ≤ r + ε
  linarith

end B0194.FiniteQuotientFamily
