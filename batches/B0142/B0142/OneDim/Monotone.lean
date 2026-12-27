module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.Monotone

@[expose] public section

namespace B0142

open Set Filter Topology

theorem le_of_forall_right_lt {J : ℝ → ℝ} {a b : ℝ} (hJ : ContinuousOn J (Icc a b))
    (hloc : ∀ h ∈ Ioo a b, ∃ δ > 0, ∀ k ∈ Ioo h (h + δ), J h < J k) {h k : ℝ} (hah : a < h)
    (hhk : h < k) (hkb : k ≤ b) : J h ≤ J k := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (J k + J h) / 2 := ⟨_, rfl⟩
  have hsub : Icc h k ⊆ Icc a b := Icc_subset_Icc hah.le hkb
  have hS : IsClosed (Icc h k ∩ J ⁻¹' Ici y) :=
    (hJ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : (Icc h k ∩ J ⁻¹' Ici y).Nonempty :=
    ⟨h, ⟨left_mem_Icc.2 hhk.le, mem_Ici.2 (by linarith)⟩⟩
  have hbdd : BddAbove (Icc h k ∩ J ⁻¹' Ici y) := ⟨k, fun t ht ↦ ht.1.2⟩
  have ht := hS.csSup_mem hne hbdd
  set t := sSup (Icc h k ∩ J ⁻¹' Ici y)
  have hty : y ≤ J t := ht.2
  have htk : t < k := lt_of_le_of_ne ht.1.2 fun e ↦ by
    rw [e] at hty
    linarith
  obtain ⟨δ, hδ, hδk⟩ := hloc t ⟨hah.trans_le ht.1.1, htk.trans_le hkb⟩
  set k' := min (t + δ / 2) k
  have hk't : t < k' := lt_min (by linarith) htk
  have hk'δ : k' < t + δ := (min_le_left _ _).trans_lt (by linarith)
  have hJk' := hδk k' ⟨hk't, hk'δ⟩
  have hmem : k' ∈ Icc h k ∩ J ⁻¹' Ici y :=
    ⟨⟨ht.1.1.trans hk't.le, min_le_right _ _⟩, mem_Ici.2 (by linarith)⟩
  have := le_csSup hbdd hmem
  linarith

theorem strictMonoOn_of_forall_right_lt {J : ℝ → ℝ} {a b : ℝ} (hJ : ContinuousOn J (Icc a b))
    (hloc : ∀ h ∈ Ioo a b, ∃ δ > 0, ∀ k ∈ Ioo h (h + δ), J h < J k) :
    StrictMonoOn J (Icc a b) := by
  have inner : ∀ h k, a < h → h < k → k ≤ b → J h < J k := by
    intro h k hah hhk hkb
    obtain ⟨δ, hδ, hδk⟩ := hloc h ⟨hah, hhk.trans_le hkb⟩
    obtain ⟨k', hk'⟩ : ∃ k' : ℝ, k' = min (h + δ / 2) k := ⟨_, rfl⟩
    have hk'h : h < k' := by
      rw [hk']
      exact lt_min (by linarith) hhk
    have hk'k : k' ≤ k := by
      rw [hk']
      exact min_le_right _ _
    have h1 := hδk k' ⟨hk'h, by
      rw [hk']
      exact (min_le_left _ _).trans_lt (by linarith)⟩
    rcases hk'k.lt_or_eq with hlt | heq
    · exact h1.trans_le (le_of_forall_right_lt hJ hloc (hah.trans hk'h) hlt hkb)
    · rwa [heq] at h1
  intro x hx y hy hxy
  rcases hx.1.lt_or_eq with hax | rfl
  · exact inner x y hax hxy hy.2
  · obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + y) / 2 := ⟨_, rfl⟩
    have hxm : a < m := by linarith
    have hmy : m < y := by linarith
    have h2 := inner m y hxm hmy hy.2
    have hc : ContinuousWithinAt J (Ioo a m) a :=
      (hJ a hx).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith [hy.2])))
    have h3 : J a ≤ J m := by
      have := left_nhdsWithin_Ioo_neBot hxm
      refine le_of_tendsto hc (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
      exact le_of_forall_right_lt hJ hloc ht.1 ht.2 (by linarith [hy.2])
    exact h3.trans_lt h2

theorem strictAntiOn_of_forall_left_lt {J : ℝ → ℝ} {a b : ℝ} (hJ : ContinuousOn J (Icc a b))
    (hloc : ∀ h ∈ Ioo a b, ∃ δ > 0, ∀ k ∈ Ioo (h - δ) h, J h < J k) :
    StrictAntiOn J (Icc a b) := by
  have hJ' : ContinuousOn (fun x ↦ J (-x)) (Icc (-b) (-a)) :=
    hJ.comp continuous_neg.continuousOn fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hm := strictMonoOn_of_forall_right_lt hJ' fun h hh ↦ by
    obtain ⟨δ, hδ, hk⟩ := hloc (-h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
    refine ⟨δ, hδ, fun k hk' ↦ hk (-k) ⟨by linarith [hk'.2], by linarith [hk'.1]⟩⟩
  intro x hx y hy hxy
  have := hm ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_lt_neg hxy)
  simpa using this

end B0142
