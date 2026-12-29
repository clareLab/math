module

public import B0179.Machine.Transition

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

theorem eval_source (q : Fin M.states) (β : Fin 2) (s : Fin 64) :
    eval v (M.source q β s) = v (.branch (if s.val < 32 then 1 else 0) q β) := by
  unfold source
  split <;> rfl

variable (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ) (hw : M.WellFormed)
  {q : Fin M.states} {i : Fin M.counters} (hq : M.test q = some i)
  {a : Fin M.counters → ℕ} {t : ℕ} (ha : ∀ j, a j ≤ t)

include hres hδ hw hq ha

theorem secondary_sum {d : ℕ} (hd : d ≤ 64)
    (hn : (M.edge q (M.branch i a)).label ≠ Label.divide)
    (hact : ∀ s : Fin d, (M.edge q (M.branch i a)).label.Active (s.castLE hd)) :
    ∑ s : Fin d, (stateLayer v (if s.val < 32 then 1 else 0) q a).dim r ≤
      (stateLayer v 1 (M.move (M.edge q (M.branch i a)) a).1
        (M.move (M.edge q (M.branch i a)) a).2).dim r + stepError M.counters δ t := by
  let β := M.branch i a
  refine transition_sum hres hδ hw hq ha hd (fun s => if s.val < 32 then 1 else 0) 1
    (fun s => v (.secondaryMap q β (s.castLE hd)))
    (fun s => v (.secondaryRetraction q β (s.castLE hd))) ?_ ?_ ?_ ?_ ?_
  · intro s
    have h := hres (.secondarySupport q β (s.castLE hd))
    simp only [residual, system, hq, β, hact, hn, ↓reduceIte, eval, eval_source] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h
  · intro s
    have h := hres (.secondaryRetraction q β (s.castLE hd) (s.castLE hd))
    simp only [residual, system, hq, β, hn, hact, and_self, ↓reduceIte, eval, eval_source] at h
    exact h
  · intro s s' hne
    have hn' : s.castLE hd ≠ s'.castLE hd :=
      fun h => hne (Fin.ext (congrArg (@Fin.val 64) h))
    have h := hres (.secondaryRetraction q β (s.castLE hd) (s'.castLE hd))
    simp only [residual, system, hq, β, hn, hact, and_self, hn', ↓reduceIte, eval, zero_sub,
      r.rank_neg] at h
    exact h
  · intro s
    have h := hres (.secondaryCommute q β (s.castLE hd))
    simp only [residual, system, hq, β, hact, ↓reduceIte, commute, eval] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h
  · intro s j
    have h := hres (.secondaryTransport q β (s.castLE hd) j)
    simp only [residual, system, hq, β, hact, ↓reduceIte, eval, eval_shiftWord] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h

theorem divide_le (hl : (M.edge q (M.branch i a)).label = Label.divide) :
    (stateLayer v 1 q a).dim r / 32 ≤
      (stateLayer v 1 (M.move (M.edge q (M.branch i a)) a).1
        (M.move (M.edge q (M.branch i a)) a).2).dim r + stepError M.counters δ t := by
  let β := M.branch i a
  let e := M.edge q β
  let B := v (.branch 1 q β)
  let V := (stateLayer v 1 q a).inf (ker (1 - B))
  let f : Fin 32 → Fin 64 := Fin.castLE (by decide)
  let J (s : Fin 32) := v (.secondaryMap q β (f s))
  let L (s : Fin 32) := v (.secondaryRetraction q β (f s))
  have hg : (stateLayer v 1 q a).dim r ≤ V.dim r + guardCost δ t :=
    (stateLayer_le_branch hres hδ 1 hq a).trans
      (add_le_add le_rfl (guardCost_mono hδ (ha i)))
  have hb : r.rank (B - ∑ s, L s * J s) ≤ δ := by
    have h := hres (.secondaryCover q β)
    simp only [residual, system, hq, β, hl, ↓reduceIte, eval, eval_sumFin] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h
  have act (s : Fin 32) : Label.divide.Active (f s) := s.isLt
  have hs (s : Fin 32) : r.rank (J s - v (.region 1 e.target) * J s * B) ≤ δ := by
    have h := hres (.secondarySupport q β (f s))
    simp only [residual, system, hq, β, hl, act, ↓reduceIte, eval] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h
  have ht (s : Fin 32) (j : Fin M.counters) :
      imageDim r V ((v (.counter j) - v .generator ^ (M.move e a).2 j) * J s) ≤
        (t + 2) * δ := by
    have h := hres (.secondaryTransport q β (f s) j)
    have hc := hres (.secondaryCommute q β (f s))
    simp only [residual, system, hq, β, hl, act, ↓reduceIte, commute, eval, eval_shiftWord]
      at h hc
    rw [SylvesterRank.rank_sub_comm r] at h hc
    refine (imageDim_transport_le hres hδ V (J s) (v (.counter j)) (e.shift j)
      (a j) ?_ h hc (down_positive hw hq a j)).trans ?_
    · exact implies_trans (inf_implies_left _ _)
        (layer_implies_counter _ _ (fun j => v (.counter j)) a j)
    · gcongr
      exact ha j
  have hu := dim_le_layer_copies r V B J L (v (.region 1 e.target)) (v .generator)
    (fun j => v (.counter j)) (M.move e a).2 (inf_implies_right _ _) hb hs ht
  rw [Fintype.card_fin, Nat.cast_ofNat] at hu
  have h₁ : 0 ≤ guardCost δ t := by unfold guardCost; positivity
  have h₂ : 0 ≤ (M.counters : ℝ) * ((t + 2) * δ) := by positivity
  dsimp only [e, β, stateLayer, stepError, move] at hu hg ⊢
  linarith only [hu, hg, h₁, h₂, hδ]

theorem secondary_le :
    (M.edge q (M.branch i a)).label.factor 32 * (stateLayer v 1 q a).dim r +
      (M.edge q (M.branch i a)).label.increment * 32 * (stateLayer v 0 q a).dim r ≤
      (stateLayer v 1 (M.move (M.edge q (M.branch i a)) a).1
        (M.move (M.edge q (M.branch i a)) a).2).dim r + stepError M.counters δ t := by
  cases hl : (M.edge q (M.branch i a)).label with
  | divide =>
    have h := divide_le hres hδ hw hq ha hl
    simp only [Label.factor, Label.increment]
    linarith
  | plain =>
    have h := secondary_sum hres hδ hw hq ha (d := 32) (by decide)
      (by rw [hl]; decide) (fun s => by rw [hl]; exact s.isLt)
    simpa only [Label.factor, Label.increment, zero_mul, add_zero, Fin.isLt, ↓reduceIte,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] using h
  | halve =>
    have h := secondary_sum hres hδ hw hq ha (d := 16) (by decide)
      (by rw [hl]; decide) (fun s => by rw [hl]; exact s.isLt)
    have hs (s : Fin 16) : s.val < 32 := by omega
    simp only [hs, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin, Nat.cast_ofNat] at h
    simp only [Label.factor, Label.increment]
    linarith
  | add =>
    have h := secondary_sum hres hδ hw hq ha (d := 32 + 32) (by decide)
      (by rw [hl]; decide) (fun _ => by rw [hl]; trivial)
    rw [Fin.sum_univ_add] at h
    have hs (s : Fin 32) : ¬32 + s.val < 32 := by omega
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.isLt, hs, ↓reduceIte, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at h
    simpa only [Label.factor, Label.increment, one_mul] using h

end B0179.Machine
