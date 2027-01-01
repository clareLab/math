module

public import B0194.Rank.MarkedApproximation
public import B0194.Rank.FiniteGroup
public import B0194.Groups.Indicable

@[expose] public noncomputable section

namespace B0194

open Filter Topology

universe u

variable {G I : Type u} [Group G] {l : Filter I} (P : FiniteQuotientFamily G I)

theorem FiniteQuotientFamily.markedConvergence (h : P.Growing l) :
    MarkedConvergence (MonoidHom.id G) P.π l := by
  intro g
  by_cases hg : g = 1
  · subst g
    simp
  let H := Subgroup.closure ({g} : Set G)
  have hn : H ≠ ⊥ := by
    intro he
    have hm : g ∈ H := Subgroup.subset_closure (Set.mem_singleton g)
    rw [he] at hm
    exact hg hm
  have hf : H.FG := (Subgroup.fg_iff H).mpr ⟨{g}, rfl, Set.finite_singleton _⟩
  filter_upwards [(h H hn hf).eventually_gt_atTop 1] with i hi
  refine iff_of_false ?_ hg
  intro he
  have hb : H.map (P.π i) = ⊥ := by
    rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
    unfold H
    rw [Subgroup.closure_le]
    exact Set.singleton_subset_iff.mpr he
  have hle : Nat.card (Group.Abelianization (H.map (P.π i))) ≤ Nat.card (H.map (P.π i)) :=
    Nat.card_le_card_of_surjective _ (Group.Abelianization.surjective_of _)
  have heq : Nat.card (H.map (P.π i)) = 1 := by rw [hb, Subgroup.card_bot]
  exact (not_lt_of_ge (hle.trans_eq heq)) hi

theorem mapDomain_id_matrix {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    A.map (MonoidAlgebra.mapDomain (MonoidHom.id G)) = A := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply]
  induction A i j using MonoidAlgebra.induction_linear with
  | zero => rw [MonoidAlgebra.mapDomain_zero]
  | add x y hx hy => rw [MonoidAlgebra.mapDomain_add, hx, hy]
  | single g c => rw [MonoidAlgebra.mapDomain_single]; rfl

theorem FiniteQuotientFamily.regularRank_lower_bound (h : P.Growing l)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) {r : ℝ} (hr : r < vnRank A) :
    ∀ᶠ i in l, r < regularRank (A.map (MonoidAlgebra.mapDomain (P.π i))) := by
  have he := (P.markedConvergence h).rank_lower_bound (fun g => ⟨g, rfl⟩) A
    (r := r) (by rwa [mapDomain_id_matrix])
  filter_upwards [he] with i hi
  rw [← vnRank_eq_regularRank]
  exact hi

theorem FiniteQuotientFamily.regularRank_tendsto (h : P.Growing l)
    (hm : IsMaximalRank (tauFun ⊤ G)) {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l (𝓝 (vnRank A)) := by
  have he := (P.markedConvergence h).tendsto_of_maximal (fun g => ⟨g, rfl⟩) (maximal_vnRank hm) A
  rw [mapDomain_id_matrix] at he
  exact he.congr' (Eventually.of_forall fun _ => vnRank_eq_regularRank _)

theorem FiniteQuotientFamily.regularRank_tendsto_of_amenable (h : P.Growing l) (ha : IsAmenable G)
    {m n : ℕ} (A : Mat (MonoidAlgebra ℂ G) m n) :
    Tendsto (fun i => regularRank (A.map (MonoidAlgebra.mapDomain (P.π i)))) l (𝓝 (vnRank A)) :=
  P.regularRank_tendsto h (maximalRank_of_amenable ⊤ ha) A

end B0194
