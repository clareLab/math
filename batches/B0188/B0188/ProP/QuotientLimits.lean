module

public import B0188.ProP.LimitRank
public import B0188.ProP.PositiveRank
public import B0188.ProP.CompactApproximation
public import B0188.Statements.Main
public import B0183.Main

@[expose] public section

namespace B0188

open B0176 B0183 Filter Topology IsLocalRing

universe v u z

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Type u} [CommRing R] [IsDomain R]

theorem openNormal_nonempty (G : Type v) [Group G] [TopologicalSpace G] :
    Nonempty (OpenNormalSubgroup G) :=
  ⟨⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup G).Normal⟩⟩

theorem sylvester_of_net
    (r : ∀ {a b : ℕ}, Mat (LocalizedGroupAlgebra G R) a b → ℝ)
    (hr : ∀ {a b : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b), QuotientRankLimit A (r A)) :
    IsSylvesterMatrixRank @r := by
  have := openNormal_nonempty G
  have h := fun U : OpenNormalSubgroup G => normalizedRank_sylvester (R := R) U
  unfold QuotientRankLimit at hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b A
    exact ge_of_tendsto (hr A) (Eventually.of_forall fun i => (h i).1 A)
  · intro a b
    refine tendsto_nhds_unique (hr _) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i => ((h i).2.1 a b).symm
  · intro a
    refine tendsto_nhds_unique (hr _) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i => ((h i).2.2.1 a).symm
  · intro a b c A B
    apply le_of_tendsto_of_tendsto (hr _) ((hr A).min (hr B))
    exact Eventually.of_forall fun i => (h i).2.2.2.1 A B
  · intro a b c d A D
    refine tendsto_nhds_unique (hr _) (((hr A).add (hr D)).congr' ?_)
    exact Eventually.of_forall fun i => (normalizedRank_diagonal A D _).symm
  · intro a b c d A B D
    apply le_of_tendsto_of_tendsto ((hr A).add (hr D)) (hr _)
    exact Eventually.of_forall fun i => normalizedRank_triangular A B D _

theorem rankLimits_of_net {q : ℕ} (hq : 0 < q) (H : Subgroup G)
    (hw : ∃ W : OpenNormalSubgroup G, W.toSubgroup ≤ H)
    (h : ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
      ∃ d : ℕ, QuotientRankLimit A ((d : ℝ) / q) ∧
        ∀ U : OpenNormalSubgroup G, U.toSubgroup ≤ H → normalizedRank A U ≤ (d : ℝ) / q) :
    RankLimits.{v,u,z} G R H q := by
  have := openNormal_nonempty G
  choose r hr hb using fun a c (A : Mat (LocalizedGroupAlgebra G R) a c) => h A
  have lower {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (hn : A ≠ 0) :
      1 / (q : ℝ) ≤ (r _ _ A : ℝ) / q := by
    obtain ⟨W, hw⟩ := hw
    obtain ⟨U, hu, hp⟩ := positive_rank_refinement W A hn
    have ht := hp.trans_le (hb _ _ A U (fun _ hx => hw (hu hx)))
    have hn : r _ _ A ≠ 0 := by
      intro hz
      simp [hz] at ht
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      (Nat.cast_nonneg _)
  have upper {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) :
      (r _ _ A : ℝ) / q ≤ innerRank A :=
    le_of_tendsto (hr _ _ A) (Eventually.of_forall (normalizedRank_le_innerRank A))
  have hom {a b c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a b)
      (B : Mat (LocalizedGroupAlgebra G R) b c) (hab : A * B = 0) :
      Tendsto (normalizedHomology A B) atBot (𝓝 (b - r _ _ A / (q : ℝ) - r _ _ B / (q : ℝ))) := by
    rw [show normalizedHomology A B = _ from funext (normalizedHomology_eq A B hab)]
    exact (tendsto_const_nhds.sub (hr _ _ A)).sub (hr _ _ B)
  refine ⟨⟨fun {_ _} A => (r _ _ A : ℝ) / q, sylvester_of_net _ (fun {_ _} A => hr _ _ A),
    fun {_ _} A => ⟨⟨_, rfl⟩, hr _ _ A, hb _ _ A, lower A, upper A⟩, @hom, ?_⟩, ?_, ?_⟩
  · intro hq1
    have one {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c) (hn : A ≠ 0) :
        1 ≤ (r _ _ A : ℝ) / q := by
      simpa only [hq1, Nat.cast_one, div_one] using lower A hn
    refine ⟨⟨fun {x y} hxy => ?_⟩, fun {_ _} A ha => le_antisymm (upper A) ?_⟩
    · by_contra! hne
      let M (t : LocalizedGroupAlgebra G R) : Mat (LocalizedGroupAlgebra G R) 1 1 :=
        Matrix.of fun _ _ => t
      have hm (t) (ht : t ≠ 0) : M t ≠ 0 := fun he => ht (congrFun (congrFun he 0) 0)
      have he : M x * M y = 0 := by ext; simp [M, Matrix.mul_apply, hxy]
      have hn := ge_of_tendsto (hom _ _ he) (Eventually.of_forall fun U =>
        show 0 ≤ normalizedHomology (M x) (M y) U by unfold normalizedHomology; positivity)
      rw [Nat.cast_one] at hn
      linarith [one _ (hm x hne.1), one _ (hm y hne.2)]
    by_cases hz : A = 0
    · have h0 := innerRank_le_of_eq_mul (A := A) (r := 0) 0 0 (by rw [hz, Matrix.zero_mul])
      rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero]
      positivity
    exact (show (innerRank A : ℝ) ≤ 1 by exact_mod_cast ha).trans (one A hz)
  · intro a b c A B hab
    obtain ⟨i, hi, _⟩ := h A
    obtain ⟨j, hj, _⟩ := h B
    unfold QuotientRankLimit at hi hj
    have ht : Tendsto (normalizedHomology A B) atBot (𝓝 (b - i / (q : ℝ) - j / (q : ℝ))) := by
      rw [show normalizedHomology A B = _ from funext (normalizedHomology_eq A B hab)]
      exact (tendsto_const_nhds.sub hi).sub hj
    have hp : (0 : ℝ) < q := by exact_mod_cast hq
    have hn := ge_of_tendsto ht (Eventually.of_forall fun U =>
      show 0 ≤ normalizedHomology A B U by unfold normalizedHomology; positivity)
    rw [sub_sub, ← add_div, sub_nonneg, div_le_iff₀ hp] at hn
    have he : i + j ≤ b * q := by exact_mod_cast hn
    refine ⟨b * q - (i + j), ?_⟩
    rw [Nat.cast_sub he, Nat.cast_mul, Nat.cast_add, sub_div, mul_div_cancel_right₀ _ hp.ne',
      add_div, ← sub_sub]
    exact ht
  intro T _ d _ f a c P
  obtain ⟨i, hi, _⟩ := h (blockMatrix f P)
  unfold QuotientRankLimit at hi
  refine ⟨i, ?_⟩
  rw [div_mul_eq_div_div_swap]
  exact hi.div_const _

def IntegralNet (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (R : Type u) [CommRing R] [IsDomain R] : Prop :=
  ∀ {a c : ℕ} (A : Mat (LocalizedGroupAlgebra G R) a c),
    ∃ d : ℕ, QuotientRankLimit A d ∧ QuotientRankBound A d

theorem IntegralNet.limits (h : IntegralNet G R) : RankLimits.{v,u,z} G R ⊤ 1 := by
  apply rankLimits_of_net Nat.zero_lt_one _ ⟨(openNormal_nonempty G).some, le_top⟩
  intro a c A
  obtain ⟨d, hl, hu⟩ := h A
  refine ⟨d, ?_⟩
  rw [Nat.cast_one, div_one]
  exact ⟨hl, fun U _ => hu U⟩

theorem IntegralNet.overgroup [T2Space G] (H : Subgroup G) [CompactSpace H]
    (ho : IsOpen (H : Set G)) (h : IntegralNet H R) : RankLimits.{v,u,z} G R H H.index := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have hp : 0 < H.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
  obtain ⟨W, hw, _⟩ := exists_subgroupIntersection_le H ho (openNormal_nonempty H).some
  apply rankLimits_of_net hp H ⟨W, hw⟩
  intro a c A
  obtain ⟨s, hs, M, hm⟩ := exists_smul_matrix_eq A
  obtain ⟨B, he⟩ := exists_integral_restriction H ho M
  obtain ⟨d, hd, hu⟩ := h (B.map (toLocalization H R))
  have ht : Tendsto (subgroupIntersection H) atBot atBot := by
    refine Filter.tendsto_atBot.mpr fun W => ?_
    obtain ⟨U, _, hw⟩ := exists_subgroupIntersection_le H ho W
    exact (eventually_le_atBot U).mono fun _ hv => (subgroupIntersection_mono H hv).trans hw
  refine ⟨d, ?_, fun U hU => ?_⟩
  · rw [← quotientRankLimit_smul_iff hs, hm]
    unfold QuotientRankLimit at hd ⊢
    refine ((hd.comp ht).div_const (H.index : ℝ)).congr' ?_
    obtain ⟨V, hv, _⟩ := exists_subgroupIntersection_le H ho (openNormal_nonempty H).some
    filter_upwards [eventually_le_atBot V] with U hU
    exact (he U (fun _ hx => hv (hU hx))).symm
  rw [← normalizedRank_smul hs, hm]
  change integralRank M U ≤ _
  rw [he U hU]
  exact div_le_div_of_nonneg_right (hu _) (Nat.cast_nonneg _)

end B0188
