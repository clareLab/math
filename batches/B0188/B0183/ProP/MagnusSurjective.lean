module

public import B0183.ProP.MagnusLift

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X)

theorem exists_quotientSeriesEval_coeff_mem (h : ℕ) (w : List X) :
    ∃ U : OpenNormalSubgroup G, ∀ f : Series R X, quotientSeriesEval I hp hG b U f = 0 →
      f.coeff w ∈ I ^ h := by
  classical
  obtain ⟨U, hU⟩ :=
    exists_quotientSeriesEval_ker_le I hp hG b h (w.length + 1) (by omega) w.toFinset
  exact ⟨U, fun f hf => hU f hf w (by omega) fun x hx => List.mem_toFinset.mpr hx⟩

theorem quotientSeriesEval_mem_adicLevel (U : OpenNormalSubgroup G) {h : ℕ} {f : Series R X}
    (hf : ∀ m < (quotientFamily I hp hG b U).bound h,
      ∀ w ∈ Series.words (quotientFamily I hp hG b U).support m, f.coeff w ∈ I ^ h) :
    quotientSeriesEval I hp hG b U f ∈ Series.adicLevel I h := by
  set y := quotientFamily I hp hG b U
  have h1 := y.eval_sub_partialSum_mem (le_refl (y.bound h)) f
  have h2 : y.partialSum (y.bound h) f ∈ Series.adicLevel I h := by
    unfold Series.NilpotentFamily.partialSum Series.NilpotentFamily.term
    refine Submodule.sum_mem _ fun m hm => Submodule.sum_mem _ fun w hw => ?_
    exact Submodule.smul_mem_smul (hf m (Finset.mem_range.mp hm) w hw) Submodule.mem_top
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem exists_le_forall_le (V : OpenNormalSubgroup G) (U : List X → OpenNormalSubgroup G)
    (W : Finset (List X)) : ∃ V' : OpenNormalSubgroup G, V' ≤ V ∧ ∀ w ∈ W, V' ≤ U w := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨V, le_rfl, fun w hw => by simp at hw⟩
  | @insert w W _ ih =>
    obtain ⟨V', hV', hW⟩ := ih
    refine ⟨V' ⊓ U w, inf_le_left.trans hV', fun w' hw' => ?_⟩
    rcases Finset.mem_insert.mp hw' with rfl | hw'
    · exact inf_le_right
    · exact inf_le_left.trans (hW w' hw')

theorem basisEvaluation_surjective : Function.Surjective (basisEvaluation I hp hG b) := by
  classical
  intro a
  choose U hU using fun hw : ℕ × List X => exists_quotientSeriesEval_coeff_mem I hp hG b hw.1 hw.2
  choose s hs using fun V : OpenNormalSubgroup G =>
    quotientSeriesEval_surjective I hp hG b V (quotientEvaluation R V a)
  have hcompat : ∀ (h : ℕ) (w : List X) (V : OpenNormalSubgroup G), V ≤ U (h, w) →
      (s V).coeff w - (s (U (h, w))).coeff w ∈ I ^ h := by
    intro h w V hV
    have h0 : quotientSeriesEval I hp hG b (U (h, w)) (s V - s (U (h, w))) = 0 := by
      rw [map_sub, ← quotientAlgebraMap_quotientSeriesEval I hp hG b hV (s V), hs V,
        hs (U (h, w)), quotientEvaluation_compatible, sub_self]
    have h1 := hU (h, w) _ h0
    rwa [Series.coeff_sub] at h1
  have hlim : ∀ w : List X, ∃ L : R, ∀ h, (s (U (h, w))).coeff w - L ∈ I ^ h := by
    intro w
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance
      (f := fun h => (s (U (h, w))).coeff w) (by
        intro m n hmn
        rw [SModEq.sub_mem]
        refine mem_adicLevel_self_iff.mpr ?_
        obtain ⟨V, hV, hV'⟩ := exists_le_forall_le (U (m, w)) (fun _ => U (n, w)) {w}
        have e1 := hcompat m w V hV
        have e2 := Ideal.pow_le_pow_right hmn (hcompat n w V (hV' w (Finset.mem_singleton_self w)))
        have e3 := sub_mem e2 e1
        rwa [sub_sub_sub_cancel_left] at e3)
    refine ⟨L, fun h => ?_⟩
    have := hL h
    rw [SModEq.sub_mem] at this
    exact mem_adicLevel_self_iff.mp this
  choose L hL using hlim
  refine ⟨⟨L⟩, Subtype.ext (funext fun V => ?_)⟩
  show quotientSeriesEval I hp hG b V ⟨L⟩ = quotientEvaluation R V a
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro h
  rw [SModEq.sub_mem]
  set y := quotientFamily I hp hG b V
  obtain ⟨V', hV', hW⟩ := exists_le_forall_le V (fun w => U (h, w))
    ((Finset.range (y.bound h)).biUnion fun m => Series.words y.support m)
  have hV'a : quotientSeriesEval I hp hG b V (s V') = quotientEvaluation R V a := by
    rw [← quotientAlgebraMap_quotientSeriesEval I hp hG b hV' (s V'), hs V',
      quotientEvaluation_compatible]
  rw [← hV'a, ← map_sub]
  refine quotientSeriesEval_mem_adicLevel I hp hG b V fun m hm w hw => ?_
  have hwW : w ∈ (Finset.range (y.bound h)).biUnion fun m => Series.words y.support m :=
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, hw⟩
  have e1 := hL w h
  have e2 := hcompat h w V' (hW w hwW)
  rw [Series.coeff_sub]
  have e3 := add_mem e2 e1
  rw [sub_add_sub_cancel] at e3
  have e4 := neg_mem e3
  rwa [neg_sub] at e4

end B0183
