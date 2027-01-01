module

public import B0205.GroupRing.TwistComparison
public import B0194.Rank.CyclicRegular
public import B0194.Rank.CosetHeight
public import B0194.Rank.RankLimit
public import B0194.Rank.RankRealization
public import B0194.Rank.CyclicRankEquality
public import B0194.Rank.CyclicComparison
public import B0194.Rank.MatrixModels
public import B0194.Rank.DivisionRank

@[expose] public noncomputable section

namespace B0205.GroupRing

open Filter Topology Matrix MonoidAlgebra B0194
open scoped Classical

universe u v w

section Cyclic

variable {G E Q C : Type*} [Group G] [DivisionRing E] [Group Q] [Fintype Q] [Group C]
  [Fintype C] {H : Subgroup G} {m n l k : ℕ}

theorem permutationTwist_cyclicExpansion (π : G →* Q) (χ : H →* Multiplicative ℤ)
    (b : Multiplicative ℤ →* C) (T : Finset H) (A : H → Mat E m n)
    (e : Fin l ≃ Fin m × C) (f : Fin k ≃ Fin n × C) :
    permutationTwist π (cyclicExpansion χ b T A e f) =
      ((permutationTwist ((π.comp H.subtype).prod (b.comp χ)) (groupMatrix A T)).map
        (mapDomainRingHom E H.subtype)).submatrix (regularProductEquiv e)
          (regularProductEquiv f) := by
  rw [← flatten_map_diagonalTwist, ← flatten_map_diagonalTwist]
  refine Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_
  change diagonalTwist π (cyclicExpansion χ b T A e f i j) x y =
    mapDomainRingHom E H.subtype (diagonalTwist ((π.comp H.subtype).prod (b.comp χ))
      (groupMatrix A T (e i).1 (f j).1) (x, (e i).2) (y, (f j).2))
  simp only [cyclicExpansion, groupMatrix, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h1 : b (χ g) * (f j).2 = (e i).2 <;> by_cases h2 : π g * y = x <;>
    simp [h1, h2, Prod.ext_iff, diagonalTwist_single, mapDomainRingHom_apply, mapDomain_single]

theorem permutationTwistRank_cyclicExpansion (s : SylvesterRank (MonoidAlgebra E G))
    (π : G →* Q) (χ : H →* Multiplicative ℤ) (b : Multiplicative ℤ →* C) (T : Finset H)
    (A : H → Mat E m n) (e : Fin l ≃ Fin m × C) (f : Fin k ≃ Fin n × C) :
    permutationTwistRank s π (cyclicExpansion χ b T A e f) =
      Fintype.card C * permutationTwistRank (s.comap (mapDomainRingHom E H.subtype))
        ((π.comp H.subtype).prod (b.comp χ)) (groupMatrix A T) := by
  rw [permutationTwistRank, permutationTwist_cyclicExpansion, s.rankOf_submatrix_equiv,
    permutationTwistRank, Fintype.card_prod, Nat.cast_mul]
  rw [show (s.comap (mapDomainRingHom E H.subtype)).rankOf
      (permutationTwist ((π.comp H.subtype).prod (b.comp χ)) (groupMatrix A T)) =
    s.rankOf ((permutationTwist ((π.comp H.subtype).prod (b.comp χ)) (groupMatrix A T)).map
      (mapDomainRingHom E H.subtype)) from rfl]
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hq : (Fintype.card Q : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem permutationTwistRank_subgroupSum (s : SylvesterRank (MonoidAlgebra E G)) (π : G →* Q)
    (T : Finset H) (A : H → Mat E m n) :
    permutationTwistRank s π (subgroupSum T A) =
      permutationTwistRank (s.comap (mapDomainRingHom E H.subtype)) (π.comp H.subtype)
        (groupMatrix A T) := by
  have he : subgroupSum T A = (groupMatrix A T).map (mapDomainRingHom E H.subtype) :=
    subgroupSum_eq T A
  rw [he, permutationTwistRank_map_subtype]

end Cyclic

section Limit

variable {E : Type v} [DivisionRing E]

theorem cyclicInvariant_of_tendsto {G I : Type u} [Group G] (P : FiniteQuotientFamily G I)
    (ω : Ultrafilter I) (hP : P.Growing ω) (s r : SylvesterRank (MonoidAlgebra E G))
    (hr : ∀ a c (B : Mat (MonoidAlgebra E G) a c),
      Tendsto (fun i => permutationTwistRank s (P.π i) B) ω (𝓝 (r.rank B)))
    (H : Subgroup G) (hn : H ≠ ⊥) (hg : H.FG) :
    ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ := by
  obtain ⟨χ, hc, he⟩ := P.exists_height (ω := ω) H hg (hP H hn hg)
  refine ⟨χ, hc, ?_⟩
  intro C _ _ b T a c A k t e f
  let s' := s.comap (mapDomainRingHom E H.subtype)
  have h1 := hr _ _ (cyclicExpansion χ b T A e f)
  have h2 := (hr _ _ (subgroupSum T A)).const_mul (Fintype.card C : ℝ)
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hd : Tendsto (fun i => permutationTwistRank s (P.π i) (cyclicExpansion χ b T A e f) -
      Fintype.card C * permutationTwistRank s (P.π i) (subgroupSum T A)) ω (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε / (Fintype.card C * (c + 1))
    have hδ : 0 < δ := by positivity
    filter_upwards [he (inverseSupport (groupMatrix A T)) δ hδ] with i hi
    rw [permutationTwistRank_cyclicExpansion, permutationTwistRank_subgroupSum, Real.dist_eq,
      sub_zero, ← mul_sub, abs_mul, abs_of_pos hC]
    have herr := permutationTwistRank_prod_error s' (groupMatrix A T)
      ((P.π i).comp H.subtype) χ b hδ hi
    have hδc : (Fintype.card C : ℝ) * (δ * (c + 1)) = ε := by
      change (Fintype.card C : ℝ) * (ε / (Fintype.card C * (c + 1)) * (c + 1)) = ε
      field_simp
    have hcn : (c : ℝ) < c + 1 := by linarith
    calc (Fintype.card C : ℝ) * |_| ≤ Fintype.card C * (δ * c) :=
          mul_le_mul_of_nonneg_left herr hC.le
      _ < Fintype.card C * (δ * (c + 1)) := by
          apply mul_lt_mul_of_pos_left _ hC
          exact mul_lt_mul_of_pos_left hcn hδ
      _ = ε := hδc
  have hu := tendsto_nhds_unique (h1.sub h2) hd
  linarith

theorem rank_eq_rowRank_of_cyclicInvariant {G : Type u} [Group G]
    (r : SylvesterRank (MonoidAlgebra E G)) {D : Type w} [DivisionRing D]
    (φ : MonoidAlgebra E G →+* D) (hf : IsHughesFree E G D φ)
    (hc : ∀ H : Subgroup G, H ≠ ⊥ → H.FG →
      ∃ χ : H →* Multiplicative ℤ, Function.Surjective χ ∧ CyclicInvariant r χ)
    {m n : ℕ} (A : Mat (MonoidAlgebra E G) m n) :
    r.rank A = rowRank (A.map φ) := by
  obtain ⟨U, _, ψ, p, hp, hz, hu⟩ := r.exists_realization
  have h := rank_eq_of_common_cyclicInvariant p (divisionRank D) ψ φ (fun n X => hz n n X) hu
    (divisionRank_faithful D) (divisionRank_isUnit D) ?_ A
  · rw [← hp, h, SylvesterRank.rank_eq_rowRank]
  · intro H hn hg
    obtain ⟨χ, hs, hi⟩ := hc H hn hg
    refine ⟨χ, hs, ?_, hf.cyclicInvariant φ χ hg hs⟩
    intro C _ _ b T a c M k t e f
    rw [SylvesterRank.comap_rank, SylvesterRank.comap_rank, hp, hp]
    exact hi C b T a c M k t e f

theorem twisted_approximation : Statements.TwistedApproximation.{u, v, w} := by
  intro G I E _ _ l _ P h D _ φ hφ s m n A
  rw [Filter.tendsto_iff_ultrafilter]
  intro ω hω
  have hw : P.Growing ω := fun H hn hg => (h H hn hg).mono_left hω
  obtain ⟨r, hr⟩ := SylvesterRank.exists_limit ω (fun i => twistRank s (P.π i))
  have hr' : ∀ a c (B : Mat (MonoidAlgebra E G) a c),
      Tendsto (fun i => permutationTwistRank s (P.π i) B) ω (𝓝 (r.rank B)) := by
    intro a c B
    simpa only [twistRank_rank] using hr a c B
  rw [← rank_eq_rowRank_of_cyclicInvariant r φ hφ
    (fun H hn hg => cyclicInvariant_of_tendsto P ω hw s r hr' H hn hg) A]
  exact hr' m n A

end Limit

end B0205.GroupRing
