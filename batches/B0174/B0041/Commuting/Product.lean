module

public import B0041.Commuting.Basic

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ}

def InBox (F : Finset (Fin d)) (lo hi z : Fin d → ℤ) : Prop := ∀ t ∈ F, lo t ≤ z t ∧ z t ≤ hi t

instance (F : Finset (Fin d)) (lo hi : Fin d → ℤ) : DecidablePred (InBox F lo hi) := fun z => by
  unfold InBox
  infer_instance

theorem dispBound_le_succ (d i : ℕ) : dispBound d i ≤ dispBound d (i + 1) := by
  show dispBound d i ≤ muB d *
      (2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i))
  have h2 : 1 ≤ tau d := one_le_tau d
  calc dispBound d i ≤ 2 * tau d * dispBound d i := by nlinarith
    _ ≤ 2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i) := Nat.le_add_right _ _
    _ ≤ muB d * (2 * tau d * dispBound d i + c2B d * (kB d + 1) * (1 + dispBound d i)) :=
        Nat.le_mul_of_pos_left _ (by unfold muB; positivity)

theorem dispBound_mono {i j : ℕ} (h : i ≤ j) : dispBound d i ≤ dispBound d j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (dispBound_le_succ d _)

variable [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

theorem card_pivots {i : ℕ} (hg : HasPivots (cv Λ) i) : (pivots Λ i).card = i := by
  unfold pivots
  rw [card_image_of_injOn, card_range]
  intro j hj k hk hjk
  by_contra hne
  have hj' := mem_range.1 (mem_coe.1 hj)
  have hk' := mem_range.1 (mem_coe.1 hk)
  rcases lt_or_gt_of_ne hne with h | h
  · exact pv_ne (cv Λ) (hg.mono _ (by omega)) h hjk
  · exact pv_ne (cv Λ) (hg.mono _ (by omega)) h hjk.symm

theorem card_free {i : ℕ} (hg : HasPivots (cv Λ) i) : (pivots Λ i)ᶜ.card = d - i := by
  rw [card_compl, Fintype.card_fin, card_pivots Λ hg]

omit [NeZero d] in
theorem le_d_of_out {i : ℕ} (hout : ∀ m < i, Out Λ (chainSpan Λ m)) : i ≤ d := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · omega
  · have := lt_d_of_out Λ (hout (i - 1) (by omega))
    omega

open Classical in
noncomputable def prism (i : ℕ) (lo hi : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun t =>
    if t ∈ pivots Λ i then Icc (0 : ℤ) (pbd Λ i) else Icc (lo t) (hi t)).filter
    (· ∈ canS Λ i)

theorem mem_prism {i : ℕ} (h : IsSection Λ i) {lo hi z : Fin d → ℤ} :
    z ∈ prism Λ i lo hi ↔ z ∈ canS Λ i ∧ InBox (pivots Λ i)ᶜ lo hi z := by
  classical
  simp only [prism, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hz, hc⟩
    refine ⟨hc, fun t ht => ?_⟩
    have := hz t
    rw [ite_eq_right (mem_compl.1 ht), mem_Icc] at this
    exact this
  · rintro ⟨hc, hb⟩
    refine ⟨fun t => ?_, hc⟩
    by_cases ht : t ∈ pivots Λ i
    · rw [ite_eq_left ht, mem_Icc]
      obtain ⟨j, hj, rfl⟩ := (mem_pivots Λ).1 ht
      obtain ⟨h0, h1⟩ := h.piv z hc j hj
      refine ⟨h0, ?_⟩
      have h2 : z (pv (cv Λ) j) ≤ (tau j * cl Λ j : ℕ) := by
        have : (z (pv (cv Λ) j) : ℚ) ≤ ((tau j * cl Λ j : ℕ) : ℚ) := by push_cast; exact h1
        exact_mod_cast this
      have h3 : tau j * cl Λ j ≤ pbd Λ i :=
        single_le_sum (f := fun j => tau j * cl Λ j) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
      exact h2.trans (by exact_mod_cast h3)
    · rw [ite_eq_right ht, mem_Icc]
      exact hb t (mem_compl.2 ht)

noncomputable def wrap (i : ℕ) (lo hi y : Fin d → ℤ) : Fin d → ℤ :=
  fun t => if t ∈ pivots Λ i then y t else lo t + (y t - lo t) % (hi t - lo t + 1)

noncomputable def rep (i : ℕ) (lo hi z : Fin d → ℤ) : Fin d → ℤ := wrap Λ i lo hi (redS Λ i z)

theorem wrap_piv {i : ℕ} (lo hi y : Fin d → ℤ) {j : ℕ} (hj : j < i) :
    wrap Λ i lo hi y (pv (cv Λ) j) = y (pv (cv Λ) j) := by
  simp [wrap, pv_mem_pivots Λ hj]

theorem wrap_sub_piv {i : ℕ} (lo hi y : Fin d → ℤ) :
    ∀ j < i, (wrap Λ i lo hi y - y) (pv (cv Λ) j) = 0 := by
  intro j hj
  rw [Pi.sub_apply, wrap_piv Λ lo hi y hj, sub_self]

theorem dvd_wrap_sub {i : ℕ} (lo hi y : Fin d → ℤ) {t : Fin d} (ht : t ∉ pivots Λ i) :
    (hi t - lo t + 1) ∣ (wrap Λ i lo hi y - y) t := by
  rw [Pi.sub_apply]
  simp only [wrap, ite_eq_right ht]
  refine ⟨-((y t - lo t) / (hi t - lo t + 1)), ?_⟩
  rw [Int.emod_def]
  ring

theorem wrap_box {i : ℕ} {lo hi : Fin d → ℤ} (hlh : ∀ t ∉ pivots Λ i, lo t ≤ hi t) (y : Fin d → ℤ) :
    InBox (pivots Λ i)ᶜ lo hi (wrap Λ i lo hi y) := by
  intro t ht
  have ht' := mem_compl.1 ht
  have hL : 0 < hi t - lo t + 1 := by have := hlh t ht'; omega
  simp only [wrap, ite_eq_right ht']
  have h1 := Int.emod_nonneg (y t - lo t) hL.ne'
  have h2 := Int.emod_lt_of_pos (y t - lo t) hL
  omega

theorem wrap_eq_self {i : ℕ} {lo hi y : Fin d → ℤ} (hy : InBox (pivots Λ i)ᶜ lo hi y) :
    wrap Λ i lo hi y = y := by
  funext t
  by_cases ht : t ∈ pivots Λ i
  · simp [wrap, ht]
  · simp only [wrap, ite_eq_right ht]
    obtain ⟨h1, h2⟩ := hy t (mem_compl.2 ht)
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring

section Rep

variable {Λ} {i : ℕ} (h : IsSection Λ i) {lo hi : Fin d → ℤ}
include h

theorem wrap_mem_canS {y : Fin d → ℤ} (hy : y ∈ canS Λ i) : wrap Λ i lo hi y ∈ canS Λ i := by
  have := h.shift y (wrap Λ i lo hi y - y) (wrap_sub_piv Λ lo hi y) hy
  rwa [add_sub_cancel] at this

theorem rep_mem (hlh : ∀ t ∉ pivots Λ i, lo t ≤ hi t) (z : Fin d → ℤ) :
    rep Λ i lo hi z ∈ prism Λ i lo hi :=
  (mem_prism Λ h).2 ⟨wrap_mem_canS h (h.red_mem z), wrap_box Λ hlh _⟩

theorem rep_eq_self {z : Fin d → ℤ} (hz : z ∈ prism Λ i lo hi) : rep Λ i lo hi z = z := by
  obtain ⟨hc, hb⟩ := (mem_prism Λ h).1 hz
  unfold rep
  rw [h.red_eq_self hc, wrap_eq_self Λ hb]

theorem rep_add_of_mem_chainGroup (z : Fin d → ℤ) {η : Fin d → ℤ} (hη : η ∈ chainGroup Λ i) :
    rep Λ i lo hi (z + η) = rep Λ i lo hi z := by
  unfold rep
  rw [h.red_add hη]

theorem rep_add_per (y f : Fin d → ℤ) (hf : ∀ j < i, f (pv (cv Λ) j) = 0)
    (hdvd : ∀ t ∉ pivots Λ i, (hi t - lo t + 1) ∣ f t) :
    rep Λ i lo hi (y + f) = rep Λ i lo hi y := by
  unfold rep
  rw [h.red_shift hf]
  funext t
  by_cases ht : t ∈ pivots Λ i
  · obtain ⟨j, hj, rfl⟩ := (mem_pivots Λ).1 ht
    simp only [wrap, ite_eq_left ht, Pi.add_apply, hf j hj, add_zero]
  · simp only [wrap, ite_eq_right ht, Pi.add_apply]
    obtain ⟨m, hm⟩ := hdvd t ht
    rw [hm, show redS Λ i y t + (hi t - lo t + 1) * m - lo t =
      redS Λ i y t - lo t + (hi t - lo t + 1) * m by ring, Int.add_mul_emod_self_left]

theorem rep_rep (a c : Fin d → ℤ) :
    rep Λ i lo hi (rep Λ i lo hi a + c) = rep Λ i lo hi (a + c) := by
  have e : rep Λ i lo hi a + c =
      (redS Λ i a + c) + (wrap Λ i lo hi (redS Λ i a) - redS Λ i a) := by
    unfold rep
    abel
  rw [e, rep_add_per h _ _ (wrap_sub_piv Λ lo hi _) (fun t ht => dvd_wrap_sub Λ lo hi _ ht)]
  have e2 : redS Λ i a + c = (a + c) + (redS Λ i a - a) := by abel
  rw [e2, rep_add_of_mem_chainGroup h _ (h.red_sub a)]

theorem isCommutingOn_rep (hlh : ∀ t ∉ pivots Λ i, lo t ≤ hi t) :
    IsCommutingOn (prism Λ i lo hi) fun j z => rep Λ i lo hi (z + Pi.single j 1) := by
  refine ⟨fun j z _ => rep_mem h hlh _, fun j z hz z' hz' he => ?_, fun j k z _ => ?_⟩
  · have he' : rep Λ i lo hi (z + Pi.single j 1) = rep Λ i lo hi (z' + Pi.single j 1) := he
    have a := congrArg (fun w => rep Λ i lo hi (w + -Pi.single j 1)) he'
    simp only [rep_rep h, add_neg_cancel_right] at a
    rwa [rep_eq_self h hz, rep_eq_self h hz'] at a
  · show rep Λ i lo hi (rep Λ i lo hi (z + Pi.single k 1) + Pi.single j 1) =
      rep Λ i lo hi (rep Λ i lo hi (z + Pi.single j 1) + Pi.single k 1)
    rw [rep_rep h, rep_rep h, add_assoc, add_assoc, add_comm (Pi.single k 1 : Fin d → ℤ)]

theorem stepS_apply (j : Fin d) (z : Fin d → ℤ) (t : Fin d) :
    stepS Λ i j z t =
      z t + (Pi.single j 1 : Fin d → ℤ) t - nuS Λ i (pp Λ i z + pp Λ i (Pi.single j 1)) t := by
  have e := h.red_pp (z + Pi.single j 1)
  unfold stepS
  rw [e, pp_add]
  simp only [nuS, Pi.add_apply, Pi.sub_apply]
  ring

theorem pp_mem_cell_of_canS {z : Fin d → ℤ} (hz : z ∈ canS Λ i) : pp Λ i z ∈ cell Λ i :=
  (mem_cell Λ h).2 ⟨h.mem_iff_pp.1 hz, fun t ht => by simp [pp, ht]⟩

theorem card_fiber_le {t : Fin d} (ht : t ∉ pivots Λ i) (u : Fin d → ℤ) (δ : ℤ) (L : ℕ)
    (hL : ∀ t' ∉ pivots Λ i, hi t' - lo t' + 1 ≤ L) :
    ((prism Λ i lo hi).filter fun z => pp Λ i z = u ∧ ¬ (lo t ≤ z t + δ ∧ z t + δ ≤ hi t)).card ≤
      2 * δ.natAbs * L ^ ((pivots Λ i)ᶜ.card - 1) := by
  classical
  set S := (pivots Λ i)ᶜ.erase t with hS
  set A := (Icc (lo t) (hi t)).filter fun x => ¬ (lo t ≤ x + δ ∧ x + δ ≤ hi t) with hA
  set B := Fintype.piFinset fun t' => if t' ∈ S then Icc (lo t') (hi t') else ({0} : Finset ℤ)
    with hB
  have hmap : ∀ z ∈ (prism Λ i lo hi).filter fun z => pp Λ i z = u ∧
      ¬ (lo t ≤ z t + δ ∧ z t + δ ≤ hi t),
      (z t, fun t' => if t' ∈ S then z t' else 0) ∈ A ×ˢ B := by
    intro z hz
    obtain ⟨hz1, -, hz3⟩ := mem_filter.1 hz
    obtain ⟨-, hb⟩ := (mem_prism Λ h).1 hz1
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 (hb t (mem_compl.2 ht)), hz3⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro t'
    by_cases h' : t' ∈ S
    · simp only [ite_eq_left h', mem_Icc]
      exact hb t' (mem_of_mem_erase h')
    · simp [ite_eq_right h']
  have hinj : Set.InjOn (fun z : Fin d → ℤ => (z t, fun t' => if t' ∈ S then z t' else 0))
      ↑((prism Λ i lo hi).filter fun z => pp Λ i z = u ∧ ¬ (lo t ≤ z t + δ ∧ z t + δ ≤ hi t)) := by
    intro z hz z' hz' he
    obtain ⟨-, hzu, -⟩ := mem_filter.1 (mem_coe.1 hz)
    obtain ⟨-, hzu', -⟩ := mem_filter.1 (mem_coe.1 hz')
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    funext s
    by_cases hs : s ∈ pivots Λ i
    · have a := congrFun hzu s
      have b := congrFun hzu' s
      simp only [pp, ite_eq_left hs] at a b
      rw [a, b]
    · by_cases hst : s = t
      · rw [hst]
        exact e1
      · have hsS : s ∈ S := mem_erase.2 ⟨hst, mem_compl.2 hs⟩
        have := congrFun e2 s
        simp only [ite_eq_left hsS] at this
        exact this
  have hAc : A.card ≤ 2 * δ.natAbs := by
    have hsub : A ⊆ Icc (hi t - δ.natAbs + 1) (hi t) ∪ Icc (lo t) (lo t + δ.natAbs - 1) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hx3, hx4⟩ := mem_Icc.1 hx1
      rw [mem_union, mem_Icc, mem_Icc]
      omega
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [Int.card_Icc, Int.card_Icc]
    omega
  have hBc : B.card ≤ L ^ ((pivots Λ i)ᶜ.card - 1) := by
    rw [hB, Fintype.card_piFinset]
    calc ∏ t', (if t' ∈ S then Icc (lo t') (hi t') else ({0} : Finset ℤ)).card
        ≤ ∏ t', (if t' ∈ S then L else 1) := by
          refine Finset.prod_le_prod fun t' _ => ?_
          by_cases h' : t' ∈ S
          · rw [ite_eq_left h', ite_eq_left h', Int.card_Icc]
            have := hL t' (mem_compl.1 (mem_of_mem_erase h'))
            omega
          · rw [ite_eq_right h', ite_eq_right h', card_singleton]
      _ = L ^ ((pivots Λ i)ᶜ.card - 1) := by
          rw [prod_ite_mem univ S fun _ => L, univ_inter, prod_const, hS,
            card_erase_of_mem (mem_compl.2 ht)]
  calc _ ≤ (A ×ˢ B).card := card_le_card_of_injOn _ hmap hinj
    _ = A.card * B.card := card_product A B
    _ ≤ 2 * δ.natAbs * L ^ ((pivots Λ i)ᶜ.card - 1) := Nat.mul_le_mul hAc hBc

theorem changeOn_rep_le (L : ℕ)
    (hL : ∀ t' ∉ pivots Λ i, hi t' - lo t' + 1 ≤ L) :
    changeOn (stepS Λ i) (fun j z => rep Λ i lo hi (z + Pi.single j 1)) (prism Λ i lo hi) ≤
      ∑ j : Fin d, ∑ _t ∈ (pivots Λ i)ᶜ, 2 * (ms Λ i + disp Λ i (Pi.single j 1)) *
        L ^ ((pivots Λ i)ᶜ.card - 1) := by
  classical
  unfold changeOn
  refine sum_le_sum fun j _ => ?_
  set f := (pivots Λ i)ᶜ.card with hf
  have hsub : ((prism Λ i lo hi).filter fun z => rep Λ i lo hi (z + Pi.single j 1) ≠ stepS Λ i j z)
      ⊆ (pivots Λ i)ᶜ.biUnion fun t => (prism Λ i lo hi).filter fun z =>
        ¬ (lo t ≤ stepS Λ i j z t ∧ stepS Λ i j z t ≤ hi t) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
    have hnot : ¬ InBox (pivots Λ i)ᶜ lo hi (stepS Λ i j z) := by
      intro hb
      apply hz2
      unfold rep
      rw [show redS Λ i (z + Pi.single j 1) = stepS Λ i j z from rfl, wrap_eq_self Λ hb]
    unfold InBox at hnot
    push Not at hnot
    obtain ⟨t, ht, hlt⟩ := hnot
    refine mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hz1, fun hc => ?_⟩⟩
    exact absurd (hlt hc.1) (not_lt.2 hc.2)
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun t ht => ?_))
  have ht' := mem_compl.1 ht
  set δ : (Fin d → ℤ) → ℤ := fun u =>
    (Pi.single j 1 : Fin d → ℤ) t - nuS Λ i (u + pp Λ i (Pi.single j 1)) t
    with hδ
  rw [card_eq_sum_card_fiberwise (f := pp Λ i) (t := cell Λ i) (fun z hz =>
    pp_mem_cell_of_canS h ((mem_prism Λ h).1 (mem_filter.1 hz).1).1)]
  calc ∑ u ∈ cell Λ i, (((prism Λ i lo hi).filter fun z =>
          ¬ (lo t ≤ stepS Λ i j z t ∧ stepS Λ i j z t ≤ hi t)).filter fun z => pp Λ i z = u).card
      ≤ ∑ u ∈ cell Λ i, 2 * (δ u).natAbs * L ^ (f - 1) := by
        refine sum_le_sum fun u _ => le_trans (le_of_eq ?_) (card_fiber_le h ht' u (δ u) L hL)
        congr 1
        rw [filter_filter]
        refine filter_congr fun z _ => ?_
        rw [stepS_apply h]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          rw [h2] at h1
          simpa [hδ, add_sub_assoc] using h1
        · rintro ⟨h2, h1⟩
          refine ⟨?_, h2⟩
          rw [h2]
          simpa [hδ, add_sub_assoc] using h1
    _ ≤ ∑ u ∈ cell Λ i, 2 * (1 + nrm (nuS Λ i (u + pp Λ i (Pi.single j 1)))) * L ^ (f - 1) := by
        refine sum_le_sum fun u _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
        have h1 : ((Pi.single j 1 : Fin d → ℤ) t).natAbs ≤ 1 :=
          (natAbs_le_nrm _ t).trans ((nrm_single_le j (1 : ℤ)).trans (by simp))
        have h2 := natAbs_le_nrm (nuS Λ i (u + pp Λ i (Pi.single j 1))) t
        simp only [hδ]
        omega
    _ = 2 * (ms Λ i + disp Λ i (Pi.single j 1)) * L ^ (f - 1) := by
        rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
        rfl

theorem commApprox_prism (hout : ∀ m < i, Out Λ (chainSpan Λ m)) (L : ℕ)
    (hL : ∀ t ∉ pivots Λ i, hi t - lo t + 1 ≤ L) :
    CommApprox (stepS Λ i) (prism Λ i lo hi)
      (2 * d * (d - i) * (1 + dispBound d d) * ms Λ i * L ^ (d - i - 1)) := by
  classical
  have hg : HasPivots (cv Λ) i := hasPivots_cv Λ hout
  by_cases hlh : ∀ t ∉ pivots Λ i, lo t ≤ hi t
  · refine ⟨_, isCommutingOn_rep h hlh, (changeOn_rep_le h L hL).trans ?_⟩
    rw [card_free Λ hg]
    have hs : ∀ j : Fin d, disp Λ i (Pi.single j 1) ≤ dispBound d d * ms Λ i := fun j =>
      (disp_le Λ i hout _ ((nrm_single_le j 1).trans (by simp))).trans
        (Nat.mul_le_mul_right _ (dispBound_mono (le_d_of_out Λ hout)))
    calc ∑ j : Fin d, ∑ _t ∈ (pivots Λ i)ᶜ, 2 * (ms Λ i + disp Λ i (Pi.single j 1)) *
          L ^ (d - i - 1)
        ≤ ∑ _j : Fin d, ∑ _t ∈ (pivots Λ i)ᶜ,
            2 * (ms Λ i + dispBound d d * ms Λ i) * L ^ (d - i - 1) :=
          sum_le_sum fun j _ => sum_le_sum fun _ _ =>
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (hs j) _))
      _ = 2 * d * (d - i) * (1 + dispBound d d) * ms Λ i * L ^ (d - i - 1) := by
          rw [sum_const, sum_const, card_free Λ hg, card_univ, Fintype.card_fin, smul_eq_mul,
            smul_eq_mul]
          ring
  · push Not at hlh
    obtain ⟨t, ht, hlt⟩ := hlh
    refine commApprox_of_eq_empty (eq_empty_of_forall_notMem fun z hz => ?_) _
    obtain ⟨-, hb⟩ := (mem_prism Λ h).1 hz
    obtain ⟨a, b⟩ := hb t (mem_compl.2 ht)
    omega

end Rep

end B0041
