module

public import B0126.Flow.Walk
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network}

theorem exists_walk_of_netOutflow {g : N.E → Bool → ℝ} (hg : ∀ e b, 0 ≤ g e b) {r : ℝ}
    (hr : 0 < r) {s t : N.V}
    (hcons : ∀ v, N.netOutflow g v = (if s = v then r else 0) - (if t = v then r else 0)) :
    ∃ W, IsWalk N s W t ∧ ∀ d ∈ W, 0 < g d.1 d.2 := by
  classical
  by_contra hne
  let R : Finset N.V := Finset.univ.filter fun v => ∃ W, IsWalk N s W v ∧ ∀ d ∈ W, 0 < g d.1 d.2
  have hs : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], isWalk_nil.mpr rfl, by simp⟩
  have ht : t ∉ R := fun h => hne (Finset.mem_filter.mp h).2
  have hstep : ∀ d : N.E × Bool, tail N d ∈ R → 0 < g d.1 d.2 → head N d ∈ R := by
    intro d hd hpos
    obtain ⟨W, hW, hWpos⟩ := (Finset.mem_filter.mp hd).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, W ++ [d], hW.append (isWalk_singleton d),
      fun d' hd' => ?_⟩
    rcases List.mem_append.mp hd' with h | h
    · exact hWpos d' h
    · rw [List.mem_singleton.mp h]
      exact hpos
  have hzero : ∀ d : N.E × Bool, tail N d ∈ R → head N d ∉ R → g d.1 d.2 = 0 := by
    intro d hd hnd
    by_contra h
    exact hnd (hstep d hd (lt_of_le_of_ne (hg _ _) (Ne.symm h)))
  have hsum : ∑ v ∈ R, N.netOutflow g v = r := by
    rw [Finset.sum_congr rfl fun v _ => hcons v, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq, ite_eq_left hs, ite_eq_right ht, sub_zero]
  have hle : ∑ v ∈ R, N.netOutflow g v ≤ 0 := by
    unfold netOutflow
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun e _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    by_cases ha : (N.ends e).1 ∈ R <;> by_cases hb : (N.ends e).2 ∈ R
    · simp [ha, hb]
    · have h0 : g e true = 0 := hzero (e, true) ha hb
      rw [ite_eq_left ha, ite_eq_right hb, h0]
      linarith [hg e false]
    · have h0 : g e false = 0 := hzero (e, false) hb ha
      rw [ite_eq_right ha, ite_eq_left hb, h0]
      linarith [hg e true]
    · simp [ha, hb]
  linarith

theorem exists_walk_decomposition (n : ℕ) : ∀ (g : N.E → Bool → ℝ) (r : ℝ),
    (Finset.univ.filter fun d : N.E × Bool => 0 < g d.1 d.2).card ≤ n → (∀ e b, 0 ≤ g e b) →
    0 ≤ r → ∀ s t : N.V,
    (∀ v, N.netOutflow g v = (if s = v then r else 0) - (if t = v then r else 0)) →
    ∃ P : List (List (N.E × Bool) × ℝ), (∀ p ∈ P, IsWalk N s p.1 t ∧ 0 ≤ p.2) ∧
      (P.map Prod.snd).sum = r ∧
      ∀ e b, (P.map fun p => p.2 * (p.1.count (e, b) : ℝ)).sum ≤ g e b := by
  classical
  induction n using Nat.strong_induction_on
  rename_i n ih
  intro g r hcard hg hr s t hcons
  by_cases hst : s = t
  · refine ⟨[([], r)], ?_, by simp, fun e b => by simpa using hg e b⟩
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨hst, hr⟩
  rcases hr.eq_or_lt with hr0 | hrpos
  · exact ⟨[], by simp, by simpa using hr0, fun e b => by simpa using hg e b⟩
  obtain ⟨W, hW, hpos⟩ := exists_walk_of_netOutflow hg hrpos hcons
  have hWne : W.toFinset.Nonempty := by
    cases W with
    | nil => exact absurd (isWalk_nil.mp hW) hst
    | cons d W => exact ⟨d, by simp⟩
  obtain ⟨d₀, hd₀, hmin⟩ :=
    Finset.exists_min_image W.toFinset (fun d => g d.1 d.2 / (W.count d : ℝ)) hWne
  have hd₀W : d₀ ∈ W := List.mem_toFinset.mp hd₀
  have hc : ∀ d ∈ W, (0 : ℝ) < W.count d := fun d hd => by
    exact_mod_cast List.count_pos_iff.mpr hd
  set w₀ := g d₀.1 d₀.2 / (W.count d₀ : ℝ) with hw₀
  have hw₀pos : 0 < w₀ := div_pos (hpos d₀ hd₀W) (hc d₀ hd₀W)
  set w := min r w₀ with hw
  have hwpos : 0 < w := lt_min hrpos hw₀pos
  let g' : N.E → Bool → ℝ := fun e b => g e b - w * (W.count (e, b) : ℝ)
  have hg' : ∀ e b, 0 ≤ g' e b := by
    intro e b
    by_cases hm : (e, b) ∈ W
    · have h1 : w ≤ g e b / (W.count (e, b) : ℝ) :=
        (min_le_right _ _).trans (hmin (e, b) (List.mem_toFinset.mpr hm))
      have h2 := (le_div_iff₀ (hc _ hm)).mp h1
      simp only [g']
      linarith
    · simp [g', List.count_eq_zero_of_not_mem hm, hg e b]
  have hcons' : ∀ v, N.netOutflow g' v =
      (if s = v then r - w else 0) - (if t = v then r - w else 0) := by
    intro v
    rw [netOutflow_sub_mul, hcons, netOutflow_count hW]
    split_ifs <;> ring
  by_cases hrw : r ≤ w₀
  · have hwr : w = r := min_eq_left hrw
    refine ⟨[(W, r)], ?_, by simp, fun e b => ?_⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      exact ⟨hW, hr⟩
    · have := hg' e b
      simp only [g', hwr] at this
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
  · have hww : w = w₀ := min_eq_right (not_le.mp hrw).le
    have hsub : (Finset.univ.filter fun d : N.E × Bool => 0 < g' d.1 d.2) ⊂
        Finset.univ.filter fun d : N.E × Bool => 0 < g d.1 d.2 := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos d₀ hd₀W⟩, fun h => ?_⟩
        have h1 := (Finset.mem_filter.mp h).2
        have h2 : g' d₀.1 d₀.2 = 0 := by
          simp only [g', Prod.mk.eta, hww, hw₀]
          rw [div_mul_cancel₀ _ (hc d₀ hd₀W).ne']
          ring
        linarith
      · intro d hd
        have h1 := (Finset.mem_filter.mp hd).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h2 : 0 ≤ w * (W.count (d.1, d.2) : ℝ) := mul_nonneg hwpos.le (Nat.cast_nonneg _)
        simp only [g'] at h1
        linarith
    have hlt := (Finset.card_lt_card hsub).trans_le hcard
    obtain ⟨P, hP, hPsum, hPle⟩ := ih _ hlt g' (r - w) le_rfl hg'
      (sub_nonneg.mpr (min_le_left _ _)) s t hcons'
    refine ⟨(W, w) :: P, ?_, ?_, fun e b => ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hW, hwpos.le⟩
      · exact hP p hp
    · simp only [List.map_cons, List.sum_cons, hPsum]
      ring
    · have := hPle e b
      simp only [List.map_cons, List.sum_cons]
      simp only [g'] at this
      linarith

end Network

end B0126
