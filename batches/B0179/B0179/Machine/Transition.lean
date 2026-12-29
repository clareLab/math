module

public import B0179.Machine.Step

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

def stepError (k : ℕ) (δ : ℝ) (t : ℕ) : ℝ :=
  64 * (guardCost δ t + 67 * δ + k * ((t + 2) * δ))

theorem guardCost_mono (hδ : 0 ≤ δ) {s t : ℕ} (h : s ≤ t) :
    guardCost δ s ≤ guardCost δ t := by
  unfold guardCost
  gcongr
  norm_num

theorem down_positive (hw : M.WellFormed) {q : Fin M.states} {i : Fin M.counters}
    (hq : M.test q = some i) (a : Fin M.counters → ℕ) (j : Fin M.counters)
    (hd : (M.edge q (M.branch i a)).shift j = Shift.down) : 1 ≤ a j := by
  obtain ⟨hj, hb⟩ := hw _ _ _ hd
  rw [hq, Option.some.injEq] at hj
  subst j
  by_contra! h
  simp [branch, show a i = 0 by omega] at hb

variable (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ) (hw : M.WellFormed)
  {q : Fin M.states} {i : Fin M.counters} (hq : M.test q = some i)
  {a : Fin M.counters → ℕ} {t : ℕ} (ha : ∀ j, a j ≤ t)

include hres hδ hw hq ha

theorem transition_sum {d : ℕ} (hd : d ≤ 64) (side : Fin d → Fin 2) (out : Fin 2)
    (J L : Fin d → RM R n n)
    (hs : ∀ s, r.rank (J s - v (.region out (M.edge q (M.branch i a)).target) * J s *
      v (.branch (side s) q (M.branch i a))) ≤ δ)
    (hl : ∀ s, r.rank (v (.branch (side s) q (M.branch i a)) - L s * J s) ≤ δ)
    (ho : ∀ s s', s ≠ s' → r.rank (L s * J s') ≤ δ)
    (hc : ∀ s, r.rank (v .generator * J s - J s * v .generator) ≤ δ)
    (ht : ∀ s j, r.rank (v (.counter j) * J s - J s *
      shiftMatrix (v .generator) (v .inverse) ((M.edge q (M.branch i a)).shift j) *
        v (.counter j)) ≤ δ) :
    ∑ s, (stateLayer v (side s) q a).dim r ≤
      (stateLayer v out (M.move (M.edge q (M.branch i a)) a).1
        (M.move (M.edge q (M.branch i a)) a).2).dim r + stepError M.counters δ t := by
  let e := M.edge q (M.branch i a)
  let B (s : Fin d) := v (.branch (side s) q (M.branch i a))
  let V (s : Fin d) := (stateLayer v (side s) q a).inf (ker (1 - B s))
  have hg (s : Fin d) : (stateLayer v (side s) q a).dim r ≤ (V s).dim r + guardCost δ t :=
    (stateLayer_le_branch hres hδ _ hq a).trans
      (add_le_add le_rfl (guardCost_mono hδ (ha i)))
  have hg' := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hg s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin] at hg'
  have hu := sum_dim_le_layer r V B J L (v (.region out e.target)) (v .generator)
    (fun j => v (.counter j)) (M.move e a).2 (ε := (t + 2) * δ) hδ
    (fun _ => inf_implies_right _ _) hs hl ho (fun s j => by
      refine (imageDim_transport_le hres hδ (V s) (J s) (v (.counter j)) (e.shift j)
        (a j) ?_ (ht s j) (hc s) (down_positive hw hq a j)).trans ?_
      · exact implies_trans (inf_implies_left _ _)
          (layer_implies_counter _ _ (fun j => v (.counter j)) a j)
      · gcongr
        exact ha j)
  rw [Fintype.card_fin] at hu
  have hd' : (d : ℝ) ≤ 64 := by exact_mod_cast hd
  have h₁ : (d : ℝ) * ((d + 3) * δ + M.counters * ((t + 2) * δ)) ≤
      64 * (67 * δ + M.counters * ((t + 2) * δ)) := by
    gcongr
    linarith
  have h₂ := mul_le_mul_of_nonneg_right hd' (show 0 ≤ guardCost δ t by
    unfold guardCost
    positivity)
  dsimp only [e, stepError, stateLayer, move] at hg' hu ⊢
  linarith only [hg', hu, h₁, h₂]

theorem primary_le :
    32 * (stateLayer v 0 q a).dim r ≤
      (stateLayer v 0 (M.move (M.edge q (M.branch i a)) a).1
        (M.move (M.edge q (M.branch i a)) a).2).dim r + stepError M.counters δ t := by
  let β := M.branch i a
  have H := transition_sum hres hδ hw hq ha (d := 32) (by decide) (fun _ => 0) 0
    (fun s => v (.primaryMap q β s)) (fun s => v (.primaryRetraction q β s))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at H
  apply H
  · intro s
    have h := hres (.primarySupport q β s)
    simp only [residual, system, hq, eval] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h
  · intro s
    have h := hres (.primaryRetraction q β s s)
    simp only [residual, system, hq, ↓reduceIte, eval] at h
    exact h
  · intro s s' hne
    have h := hres (.primaryRetraction q β s s')
    simp only [residual, system, hq, hne, ↓reduceIte, eval, zero_sub, r.rank_neg] at h
    exact h
  · intro s
    have h := hres (.primaryCommute q β s)
    simp only [residual, system, commute, hq, eval] at h
    rwa [SylvesterRank.rank_sub_comm r]
  · intro s j
    have h := hres (.primaryTransport q β s j)
    simp only [residual, system, hq, eval, eval_shiftWord] at h
    rw [SylvesterRank.rank_sub_comm r]
    exact h

end B0179.Machine
