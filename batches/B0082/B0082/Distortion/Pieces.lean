module

public import B0082.Distortion.Space

@[expose] public section

namespace B0082

open Real SimpleGraph
open scoped NNReal

theorem isCompact_circularSector (ℓ : ℝ) : IsCompact (circularSector ℓ) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun ζ hζ => by
      simpa using hζ.1)
  exact (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le ((Complex.continuous_im.mul continuous_const).sub
        (Complex.continuous_re.mul continuous_const)) continuous_const))

theorem convex_circularSector (ℓ : ℝ) : Convex ℝ (circularSector ℓ) := by
  have h1 : Convex ℝ {ζ : ℂ | ‖ζ‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using convex_closedBall (0 : ℂ) 1
  have h2 : Convex ℝ {ζ : ℂ | 0 ≤ ζ.im} := convex_halfSpace_ge Complex.imLm.isLinear 0
  have h3 : Convex ℝ {ζ : ℂ | ζ.im * Real.cos ℓ - ζ.re * Real.sin ℓ ≤ 0} :=
    convex_halfSpace_le ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring,
      fun c x => by simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul]; ring⟩ 0
  exact h1.inter (h2.inter h3)

theorem exists_open_subset_circularSector {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π) :
    ∃ U : Set ℂ, IsOpen U ∧ U ⊆ circularSector ℓ ∧ U.Nonempty := by
  refine ⟨{ζ | ‖ζ‖ < 1} ∩ ({ζ | 0 < ζ.im} ∩ {ζ | ζ.im * Real.cos ℓ - ζ.re * Real.sin ℓ < 0}),
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt ((Complex.continuous_im.mul continuous_const).sub
          (Complex.continuous_re.mul continuous_const)) continuous_const)),
    fun ζ hζ => ⟨hζ.1.le, hζ.2.1.le, hζ.2.2.le⟩, ⟨polar (1 / 2) (ℓ / 2), ?_, ?_, ?_⟩⟩
  · show ‖polar (1 / 2) (ℓ / 2)‖ < 1
    rw [norm_polar (by norm_num)]
    norm_num
  · show 0 < 1 / 2 * Real.sin (ℓ / 2)
    exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  · show 1 / 2 * Real.sin (ℓ / 2) * Real.cos ℓ - 1 / 2 * Real.cos (ℓ / 2) * Real.sin ℓ < 0
    have h := Real.sin_pos_of_pos_of_lt_pi (x := ℓ / 2) (by linarith) (by linarith)
    have e : Real.sin (ℓ / 2) * Real.cos ℓ - Real.cos (ℓ / 2) * Real.sin ℓ = -Real.sin (ℓ / 2) := by
      rw [← Real.sin_sub, show ℓ / 2 - ℓ = -(ℓ / 2) by ring, Real.sin_neg]
    nlinarith

variable {V : Type} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ}

theorem planar_pieces (hw : IsEdgeWeight G w) (hG : G.Connected)
    (hgeo : ∀ d : G.Dart, w d.fst d.snd ≤ weightedDist G w d.fst d.snd)
    (hπ : ∀ d : G.Dart, w d.fst d.snd < π) [Nonempty G.Dart]
    [PseudoMetricSpace {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}]
    (hdist : ∀ a b : {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1},
      dist a b = euclideanConeDist (metricGraphDist G w) a.1 b.1) :
    IsFiniteUnionOfPlanarConvexSets
        (SeparationQuotient {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1}) ∧
      dimH (Set.univ : Set
        (SeparationQuotient {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1})) = 2 := by
  classical
  set n := Fintype.card G.Dart
  let σ : Fin n ≃ G.Dart := (Fintype.equivFin G.Dart).symm
  let e := Complex.orthonormalBasisOneI.repr
  let K : Fin n → Set (EuclideanSpace ℝ (Fin 2)) := fun i =>
    e '' circularSector (w (σ i).fst (σ i).snd)
  let f : Fin n → EuclideanSpace ℝ (Fin 2) →
      SeparationQuotient {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} :=
    fun i v => SeparationQuotient.mk (sectorPoint (w := w) (σ i) (e.symm v))
  have hiso : ∀ i, ∀ a ∈ K i, ∀ b ∈ K i, dist (f i a) (f i b) = dist a b := by
    rintro i _ ⟨ζ, hζ, rfl⟩ _ ⟨ζ', hζ', rfl⟩
    show dist (SeparationQuotient.mk (sectorPoint (w := w) (σ i) (e.symm (e ζ))))
      (SeparationQuotient.mk (sectorPoint (w := w) (σ i) (e.symm (e ζ')))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
      SeparationQuotient.dist_mk, hdist, sectorPoint_dist hw hG hgeo (σ i) (hπ _) hζ hζ',
      LinearIsometryEquiv.dist_map, dist_eq_norm]
  have hint : ∀ i, (interior (K i)).Nonempty := by
    intro i
    obtain ⟨U, hU, hUS, ζ₀, hζ₀⟩ :=
      exists_open_subset_circularSector (dartLength_pos hw (σ i)) (hπ (σ i))
    exact ⟨e ζ₀, interior_maximal (Set.image_mono hUS)
      (e.toHomeomorph.isOpenMap U hU) ⟨ζ₀, hζ₀, rfl⟩⟩
  have hcov : ∀ x, ∃ i, ∃ a ∈ K i, f i a = x := by
    intro x
    obtain ⟨⟨⟨r, d, s⟩, hr⟩, rfl⟩ := SeparationQuotient.surjective_mk x
    have hr1 : (r : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hr
    have hr0 := NNReal.coe_nonneg r
    have hσd : σ (Fintype.equivFin G.Dart d) = d := Equiv.symm_apply_apply _ d
    have ha := dartLength_pos hw d
    have hmem : polar r (w d.fst d.snd * s) ∈ circularSector (w d.fst d.snd) :=
      polar_mem_circularSector ha (hπ d) hr0 hr1 (unitInterval.nonneg s) (unitInterval.le_one s)
    refine ⟨Fintype.equivFin G.Dart d, e (polar r (w d.fst d.snd * s)), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [hσd]
      exact hmem
    show SeparationQuotient.mk (sectorPoint (w := w) (σ (Fintype.equivFin G.Dart d))
      (e.symm (e (polar r (w d.fst d.snd * s))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply, hσd]
    refine SeparationQuotient.mk_eq_mk.mpr (Metric.inseparable_iff.mpr ?_)
    rw [hdist]
    rcases eq_or_lt_of_le hr0 with h0 | hpos
    · show √((min ‖polar r (w d.fst d.snd * s)‖ 1) ^ 2 + (r : ℝ) ^ 2 -
        2 * min ‖polar r (w d.fst d.snd * s)‖ 1 * r * Real.cos _) = 0
      rw [norm_polar hr0, ← h0, min_eq_left zero_le_one]
      simp
    · have hpt : sectorPoint (w := w) d (polar r (w d.fst d.snd * s)) = ⟨(r, (d, s)), hr⟩ := by
        refine Subtype.ext (Prod.ext (NNReal.eq ?_) (Prod.ext rfl ?_))
        · show min ‖polar r (w d.fst d.snd * s)‖ 1 = r
          rw [norm_polar hr0, min_eq_left hr1]
        · show Set.projIcc 0 1 zero_le_one
            (Complex.arg (polar r (w d.fst d.snd * s)) / w d.fst d.snd) = s
          rw [arg_polar_mul ha (hπ d) hpos (unitInterval.nonneg s) (unitInterval.le_one s),
            mul_div_cancel_left₀ _ ha.ne', Set.projIcc_val]
      rw [hpt]
      exact euclideanConeDist_self _ (metricGraphDist_self hw hG) _
  refine ⟨⟨n, K, f, fun i => ⟨(isCompact_circularSector _).image e.continuous,
    (convex_circularSector _).linear_image e.toLinearEquiv.toLinearMap, hint i, hiso i⟩, hcov⟩,
    ?_⟩
  have hU : (Set.univ : Set (SeparationQuotient
      {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1})) = ⋃ i, f i '' K i := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    obtain ⟨i, a, ha, hfa⟩ := hcov x
    exact ⟨i, a, ha, hfa⟩
  have hdim : ∀ i, dimH (f i '' K i) = 2 := by
    intro i
    have hg : Isometry fun a : K i => f i a :=
      Isometry.of_dist_eq fun a b => hiso i a.1 a.2 b.1 b.2
    rw [Set.image_eq_range, ← Set.image_univ, hg.dimH_image,
      ← isometry_subtype_coe.dimH_image, Subtype.coe_image_univ,
      Real.dimH_of_nonempty_interior (hint i), finrank_euclideanSpace_fin]
    rfl
  have hn : Nonempty (Fin n) := ⟨⟨0, Fintype.card_pos⟩⟩
  rw [hU, dimH_iUnion]
  simp only [hdim, iSup_const]

end B0082
