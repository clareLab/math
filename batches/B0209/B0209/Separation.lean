module

public import B0209.Ranks
public import B0209.CliqueBound
public import B0209.MagicSquareOrderTwo
public import B0209.SeventeenRadius
public import B0189.Petz.ApproximationLimit

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Filter Topology

theorem magic_radius_lower {G : Graph} (hG : IsMagicSquareGraph G) {a : ℝ} (ha : 1 < a) :
    240 ≤ petzRenyiRadius a G := by
  obtain ⟨e, he⟩ := hG
  have hcard : Fintype.card (Σ x : Bool × Bool, Fin (squareMultiplicity (0, x))) = 240 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact context_card 0
  let g : (Σ x : Bool × Bool, Fin (squareMultiplicity (0, x))) → Fin G.n :=
    fun y => e.symm ⟨(0, y.1), y.2⟩
  have hg : Function.Injective g := by
    rintro ⟨x, k⟩ ⟨x', k'⟩ h
    have h' := e.symm.injective h
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, true_and] at h'
    obtain ⟨rfl, h2⟩ := h'
    exact Sigma.ext rfl h2
  let f : Fin 240 ↪ Fin G.n := (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans ⟨g, hg⟩
  have h := cliqueRadiusBound G 240 f (fun i j hij hrel => by
    rw [he] at hrel
    rcases hrel with h | ⟨h, -⟩
    · exact hij (f.injective h)
    · simp [f, g] at h) a ha
  exact_mod_cast h

theorem magicSquareRadii (G : Graph) (hG : IsMagicSquareGraph G) :
    (∀ a : ℝ, 1 < a → 240 ≤ petzRenyiRadius a G ∧
      petzRenyiRadius a G ≤ 241 - min 1 (a - 1)⁻¹ / 4) ∧
    petzRenyiRadius 2 G ≤ (80328 - 342 * Real.sqrt 1018) / 289 ∧
    (∀ a : ℝ, 1 < a → petzRenyiRadius a G < complementTracialRank G) ∧
    ∀ a : ℝ, 1 < a → ∃ b, a < b ∧ petzRenyiRadius a G < petzRenyiRadius b G := by
  have hC := isCloneGraph_of_isMagicSquareGraph hG
  obtain ⟨hT, hA, -⟩ := magicSquareRanks G hG
  have hup : ∀ a : ℝ, 1 < a → petzRenyiRadius a G < 241 := fun a ha => by
    have h1 := magic_radius_upper hC ha
    have h2 : 0 < min 1 (a - 1)⁻¹ := lt_min one_pos (inv_pos.mpr (by linarith))
    linarith
  refine ⟨fun a ha => ⟨magic_radius_lower hG ha, magic_radius_upper hC ha⟩, magic_radius_two hC,
    fun a ha => by rw [hT]; exact hup a ha, fun a ha => ?_⟩
  have hlim := approximateProjectiveRankLimit.2.1 G
  rw [hA] at hlim
  obtain ⟨b, hb1, hb2⟩ :=
    (((tendsto_order.1 hlim).1 _ (hup a ha)).and (eventually_gt_atTop a)).exists
  exact ⟨b, hb2, hb1⟩

theorem seventeenVertexSeparation : SeventeenVertexSeparation := by
  obtain ⟨hT, hA, hP⟩ := seventeen_ranks
  refine ⟨seventeenGraph_order, hT, hA, hP, seventeen_radius_two,
    fun a ha => seventeen_radius_upper ha, ?_⟩
  have hlim := approximateProjectiveRankLimit.2.1 seventeenGraph
  rw [hA] at hlim
  have hlt : petzRenyiRadius 2 seventeenGraph < 17 / 4 :=
    lt_of_le_of_lt seventeen_radius_two (by norm_num)
  exact eventually_atTop.mp ((tendsto_order.1 hlim).1 _ hlt)

end B0209
