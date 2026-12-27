module

public import B0170.Closure.Separation
public import Mathlib.Topology.Order.Lattice

@[expose] public section

namespace B0170

open B0047

variable {L V : Type} [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V]

def gluingMap {X : Type} : V ⊕ L → L ⊕ (V ⊕ X)
  | .inl v => .inr (.inl v)
  | .inr a => .inl a

omit [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V] in
theorem gluingMap_inl {X : Type} (v : V) :
    (gluingMap (L := L) (X := X) (.inl v)) = .inr (.inl v) :=
  rfl

omit [Fintype L] [DecidableEq L] [Fintype V] [DecidableEq V] in
theorem gluingMap_inr {X : Type} (a : L) : (gluingMap (V := V) (X := X) (.inr a)) = .inl a :=
  rfl

omit [Fintype L] in
theorem filter_inr_mem_disjSum {X : Type} [Fintype X] [DecidableEq X] (S : Finset L)
    (J : Finset (V ⊕ X)) :
    (Finset.univ.filter fun u => (Sum.inr u : L ⊕ (V ⊕ X)) ∈ S.disjSum J) = J := by
  ext u
  simp

theorem filter_gluingMap_mem_disjSum {X : Type} [Fintype X] [DecidableEq X] (S : Finset L)
    (J : Finset (V ⊕ X)) :
    (Finset.univ.filter fun u => (gluingMap u : L ⊕ (V ⊕ X)) ∈ S.disjSum J) =
      (Finset.univ.filter fun v => Sum.inl v ∈ J).disjSum S := by
  ext u
  rcases u with v | a <;> simp [gluingMap_inl, gluingMap_inr]

theorem minGeneralizedEntropy_minCut {X : Type} [Fintype X] [DecidableEq X]
    (w : V ⊕ L → V ⊕ L → ℝ) (wh : V ⊕ X → V ⊕ X → ℝ) :
    minGeneralizedEntropy w (minCut wh) =
      minCut (pushWeight Sum.inr wh + pushWeight (gluingMap (X := X)) w) := by
  funext S
  apply le_antisymm
  · unfold minCut
    refine Finset.le_inf' _ _ fun J _ => ?_
    rw [cutWeight_add, cutWeight_pushWeight, cutWeight_pushWeight, filter_inr_mem_disjSum,
      filter_gluingMap_mem_disjSum]
    have hJ : (Finset.univ.filter fun v => Sum.inl v ∈ J).disjSum
        (Finset.univ.filter fun x => Sum.inr x ∈ J) = J := by
      ext u
      rcases u with v | x <;> simp
    calc minGeneralizedEntropy w (fun W => Finset.univ.inf' Finset.univ_nonempty
            fun Y : Finset X => cutWeight wh (W.disjSum Y)) S
        ≤ cutWeight w ((Finset.univ.filter fun v => Sum.inl v ∈ J).disjSum S) +
            minCut wh (Finset.univ.filter fun v => Sum.inl v ∈ J) :=
          Finset.inf'_le (fun W : Finset V => cutWeight w (W.disjSum S) + minCut wh W)
            (Finset.mem_univ _)
      _ ≤ cutWeight w ((Finset.univ.filter fun v => Sum.inl v ∈ J).disjSum S) +
            cutWeight wh J := by
          gcongr
          exact (minCut_le wh _ _).trans_eq (by rw [hJ])
      _ = _ := by ring
  · unfold minGeneralizedEntropy
    refine Finset.le_inf' _ _ fun W _ => ?_
    obtain ⟨Y, hY⟩ := exists_minCut_eq wh W
    have hW : (Finset.univ.filter fun v => Sum.inl v ∈ W.disjSum Y) = W := by
      ext
      simp
    calc minCut (pushWeight Sum.inr wh + pushWeight (gluingMap (X := X)) w) S
        ≤ cutWeight (pushWeight Sum.inr wh + pushWeight (gluingMap (X := X)) w)
            (S.disjSum (W.disjSum Y)) := minCut_le _ S _
      _ = cutWeight w (W.disjSum S) + minCut wh W := by
        rw [cutWeight_add, cutWeight_pushWeight, cutWeight_pushWeight, filter_inr_mem_disjSum,
          filter_gluingMap_mem_disjSum, hW, hY]
        ring

theorem isMinCutTable_minGeneralizedEntropy {w : V ⊕ L → V ⊕ L → ℝ}
    (hs : ∀ u v, w u v = w v u) (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ}
    (hh : IsMinCutTable h) : IsMinCutTable (minGeneralizedEntropy w h) := by
  obtain ⟨X, _, _, wh, hs', hn', rfl⟩ := hh.exists_minCut
  rw [minGeneralizedEntropy_minCut]
  refine isMinCutTable_minCut _ (fun u v => ?_) (fun u v => ?_)
  · simp only [Pi.add_apply]
    rw [pushWeight_symm _ hs' u v, pushWeight_symm _ hs u v]
  · exact add_nonneg (pushWeight_nonneg _ hn' u v) (pushWeight_nonneg _ hn u v)

theorem continuous_minGeneralizedEntropy (w : V ⊕ L → V ⊕ L → ℝ) :
    Continuous fun h : Finset V → ℝ => minGeneralizedEntropy w h := by
  unfold minGeneralizedEntropy
  refine continuous_pi fun S => ?_
  exact Continuous.finset_inf'_apply Finset.univ_nonempty fun W _ =>
    continuous_const.add (continuous_apply W)

theorem satisfies_minGeneralizedEntropy {w : V ⊕ L → V ⊕ L → ℝ}
    (hs : ∀ u v, w u v = w v u) (hn : ∀ u v, 0 ≤ w u v) {h : Finset V → ℝ}
    (hh : SatisfiesHolographicEntropyInequalities h) :
    SatisfiesHolographicEntropyInequalities (minGeneralizedEntropy w h) := by
  intro F hF
  have hc : Continuous fun g : Finset V → ℝ => F (minGeneralizedEntropy w g) :=
    (LinearMap.continuous_of_finiteDimensional (IsLinearMap.mk' F hF.1)).comp
      (continuous_minGeneralizedEntropy w)
  have hsub : {s : Finset V → ℝ | IsMinCutTable s} ⊆
      {g | 0 ≤ F (minGeneralizedEntropy w g)} :=
    fun s hs' => hF.2 _ (isMinCutTable_minGeneralizedEntropy hs hn hs')
  exact closure_minimal hsub (isClosed_le continuous_const hc) (mem_closure_of_satisfies hh)

end B0170
