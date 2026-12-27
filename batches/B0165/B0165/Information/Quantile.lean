module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0165

open Finset Classical

noncomputable section

def intervalIndex (C : Finset ℝ) (t : ℝ) : ℕ :=
  (C.filter (· < t)).card + (C.filter (· ≤ t)).card

theorem intervalIndex_mono (C : Finset ℝ) {s t : ℝ} (h : s ≤ t) :
    intervalIndex C s ≤ intervalIndex C t := by
  unfold intervalIndex
  have h1 : C.filter (· < s) ⊆ C.filter (· < t) := fun r hr => by
    simp only [mem_filter] at hr ⊢
    exact ⟨hr.1, lt_of_lt_of_le hr.2 h⟩
  have h2 : C.filter (· ≤ s) ⊆ C.filter (· ≤ t) := fun r hr => by
    simp only [mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.trans h⟩
  exact add_le_add (card_le_card h1) (card_le_card h2)

theorem intervalIndex_of_mem (C : Finset ℝ) {t : ℝ} (ht : t ∈ C) :
    intervalIndex C t = 2 * (C.filter (· < t)).card + 1 := by
  unfold intervalIndex
  have e : C.filter (· ≤ t) = insert t (C.filter (· < t)) := by
    ext r
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨hr, h⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inr ⟨hr, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hr, h⟩)
      · exact ⟨ht, le_rfl⟩
      · exact ⟨hr, h.le⟩
  rw [e, card_insert_of_notMem (by simp)]
  ring

theorem intervalIndex_eq_of_forall (C : Finset ℝ) {s t : ℝ} (hst : s ≤ t)
    (h : ∀ r ∈ C, r < s ∨ t < r) :
    intervalIndex C s = 2 * (C.filter (· < s)).card ∧
      intervalIndex C t = 2 * (C.filter (· < s)).card := by
  have e1 : C.filter (· ≤ s) = C.filter (· < s) := by
    ext r
    simp only [mem_filter]
    constructor
    · rintro ⟨hr, h'⟩
      refine ⟨hr, ?_⟩
      rcases h r hr with h'' | h''
      · exact h''
      · linarith
    · rintro ⟨hr, h'⟩
      exact ⟨hr, h'.le⟩
  have e2 : C.filter (· < t) = C.filter (· < s) := by
    ext r
    simp only [mem_filter]
    constructor
    · rintro ⟨hr, h'⟩
      refine ⟨hr, ?_⟩
      rcases h r hr with h'' | h''
      · exact h''
      · linarith
    · rintro ⟨hr, h'⟩
      exact ⟨hr, by linarith⟩
  have e3 : C.filter (· ≤ t) = C.filter (· < s) := by
    ext r
    simp only [mem_filter]
    constructor
    · rintro ⟨hr, h'⟩
      refine ⟨hr, ?_⟩
      rcases h r hr with h'' | h''
      · exact h''
      · linarith
    · rintro ⟨hr, h'⟩
      exact ⟨hr, by linarith⟩
  unfold intervalIndex
  rw [e1, e2, e3]
  constructor <;> ring

theorem exists_quantile_cuts {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i ≤ 1) (U : ι → ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ C : Finset ℝ, C.card ≤ N ∧
      ∀ n : ℕ, ∑ i ∈ univ.filter (fun i => intervalIndex C (U i) = 2 * n), w i ≤ 1 / N := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ t, F t = ∑ i ∈ univ.filter (fun i => U i ≤ t), w i :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ, ∀ t, F' t = ∑ i ∈ univ.filter (fun i => U i < t), w i :=
    ⟨_, fun _ => rfl⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have Fle : ∀ t, F t ≤ 1 := fun t => by
    rw [hF]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hw i).trans hw1
  have F'nn : ∀ t, 0 ≤ F' t := fun t => by
    rw [hF']
    exact sum_nonneg fun i _ => hw i
  have FF' : ∀ s t, s < t → F s ≤ F' t := fun s t hst => by
    rw [hF, hF']
    exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact lt_of_le_of_lt hi hst) fun i _ _ => hw i
  set C := (univ.image U).filter (fun v => ⌊(N : ℝ) * F' v⌋₊ < ⌊(N : ℝ) * F v⌋₊) with hC
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ (Icc 1 N).card := by
          refine card_le_card_of_injOn (fun v => ⌊(N : ℝ) * F v⌋₊) ?_ ?_
          · intro v hv
            rw [mem_coe, hC, mem_filter] at hv
            rw [mem_coe, mem_Icc]
            beta_reduce
            have := hv.2
            refine ⟨by omega, Nat.floor_le_of_le ?_⟩
            exact mul_le_of_le_one_right hNr.le (Fle v)
          · intro v₁ hv₁ v₂ hv₂ heq
            rw [mem_coe, hC, mem_filter] at hv₁ hv₂
            simp only at heq
            have := hv₁.2
            have := hv₂.2
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have := Nat.floor_le_floor (mul_le_mul_of_nonneg_left (FF' v₁ v₂ h) hNr.le)
              omega
            · have := Nat.floor_le_floor (mul_le_mul_of_nonneg_left (FF' v₂ v₁ h) hNr.le)
              omega
      _ = N := by simp
  · intro n
    by_contra hcon
    rw [not_le] at hcon
    set Cn := univ.filter (fun i => intervalIndex C (U i) = 2 * n) with hCn
    have hne : Cn.Nonempty := by
      rcases Cn.eq_empty_or_nonempty with h | h
      · rw [h, sum_empty] at hcon
        exact absurd hcon (not_lt.2 (by positivity))
      · exact h
    set V := Cn.image U with hV
    have hVne : V.Nonempty := hne.image U
    set a := V.min' hVne with ha
    set b := V.max' hVne with hb
    obtain ⟨ia, hia, hia0⟩ := mem_image.1 (min'_mem V hVne)
    obtain ⟨ib, hib, hib0⟩ := mem_image.1 (max'_mem V hVne)
    have hia' : U ia = a := hia0
    have hib' : U ib = b := hib0
    have hab : ∀ i ∈ Cn, a ≤ U i ∧ U i ≤ b := fun i hi =>
      ⟨min'_le V _ (mem_image_of_mem U hi), le_max' V _ (mem_image_of_mem U hi)⟩
    have hab' : a ≤ b := ((hab ia hia).1).trans (hab ia hia).2
    have hd : Disjoint Cn (univ.filter (fun i => U i < a)) :=
      disjoint_left.2 fun i hi hi' => by
        simp only [mem_filter, mem_univ, true_and] at hi'
        linarith [(hab i hi).1]
    have hsub : Cn ∪ univ.filter (fun i => U i < a) ⊆ univ.filter (fun i => U i ≤ b) := by
      intro i hi
      rcases mem_union.1 hi with hi | hi
      · exact mem_filter.2 ⟨mem_univ _, (hab i hi).2⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        linarith
    have hmass : ∑ i ∈ Cn, w i + F' a ≤ F b := by
      rw [hF', hF, ← sum_union hd]
      exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i
    have hfloor : ⌊(N : ℝ) * F' a⌋₊ < ⌊(N : ℝ) * F b⌋₊ := by
      have h1 : (N : ℝ) * F' a + 1 < N * F b := by
        have := mul_lt_mul_of_pos_left hcon hNr
        rw [mul_one_div_cancel hNr.ne'] at this
        have := mul_le_mul_of_nonneg_left hmass hNr.le
        linarith
      have h2 : (⌊(N : ℝ) * F' a⌋₊ : ℝ) ≤ N * F' a :=
        Nat.floor_le (mul_nonneg hNr.le (F'nn a))
      have h3 : ⌊(N : ℝ) * F' a⌋₊ + 1 ≤ ⌊(N : ℝ) * F b⌋₊ := Nat.le_floor (by push_cast; linarith)
      omega
    set P := (univ.image U).filter
      (fun v => a ≤ v ∧ v ≤ b ∧ ⌊(N : ℝ) * F' a⌋₊ < ⌊(N : ℝ) * F v⌋₊) with hP
    have hbP : b ∈ P := mem_filter.2 ⟨mem_image.2 ⟨ib, mem_univ _, hib'⟩, hab', le_rfl, hfloor⟩
    set v := P.min' ⟨b, hbP⟩ with hv
    have hvP : v ∈ P := min'_mem _ _
    rw [hP, mem_filter] at hvP
    obtain ⟨hvU, hav, hvb, hvf⟩ := hvP
    have hvC : v ∈ C := by
      rw [hC, mem_filter]
      refine ⟨hvU, ?_⟩
      by_contra hnot
      rw [not_lt] at hnot
      have key : ⌊(N : ℝ) * F' v⌋₊ ≤ ⌊(N : ℝ) * F' a⌋₊ := by
        rcases hav.lt_or_eq with hlt | heq
        · set Q := (univ.image U).filter (fun t => a ≤ t ∧ t < v) with hQ
          have haQ : a ∈ Q := mem_filter.2 ⟨mem_image.2 ⟨ia, mem_univ _, hia'⟩, le_rfl, hlt⟩
          set v' := Q.max' ⟨a, haQ⟩ with hv'
          have hv'Q : v' ∈ Q := max'_mem _ _
          have hv'Q' := hv'Q
          rw [hQ, mem_filter] at hv'Q'
          obtain ⟨hv'U, hav', hv'v⟩ := hv'Q'
          have hFv : F' v = F v' := by
            rw [hF', hF]
            congr 1
            ext i
            simp only [mem_filter, mem_univ, true_and]
            constructor
            · intro hi
              by_cases hia2 : a ≤ U i
              · exact le_max' Q (U i) (mem_filter.2 ⟨mem_image_of_mem U (mem_univ i), hia2, hi⟩)
              · rw [not_le] at hia2
                linarith
            · intro hi
              linarith
          have hnotP : v' ∉ P := fun h => by
            have : v ≤ v' := min'_le P v' h
            linarith
          have hn : ¬ (⌊(N : ℝ) * F' a⌋₊ < ⌊(N : ℝ) * F v'⌋₊) := fun h =>
            hnotP (mem_filter.2 ⟨hv'U, hav', by linarith, h⟩)
          rw [hFv]
          omega
        · rw [← heq]
      omega
    have i1 : intervalIndex C a = 2 * n := by
      rw [← hia']
      exact (mem_filter.1 hia).2
    have i2 : intervalIndex C b = 2 * n := by
      rw [← hib']
      exact (mem_filter.1 hib).2
    have i3 := intervalIndex_of_mem C hvC
    have m1 := intervalIndex_mono C hav
    have m2 := intervalIndex_mono C hvb
    omega

end

end B0165
