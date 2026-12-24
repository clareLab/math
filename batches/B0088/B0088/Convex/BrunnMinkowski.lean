module

public import B0049.LogConcave.OneDim
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace B0088

open MeasureTheory Set B0049
open scoped Pointwise ENNReal

def sliceSet {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (t : ℝ) : Set (Fin m → ℝ) :=
  {y | Fin.cons t y ∈ S}

theorem volume_eq_lintegral_slice {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ t, volume (sliceSet S t) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply hS']
  congr 1
  ext t
  congr 1
  ext y
  simp [sliceSet, e]

theorem measurable_volume_slice {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : MeasurableSet S) :
    Measurable fun t => volume (sliceSet S t) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS
  have h := measurable_measure_prodMk_left (ν := (volume : Measure (Fin m → ℝ))) hS'
  convert h using 2 with t
  congr 1
  ext y
  simp [sliceSet, e]

theorem cons_affine {m : ℕ} (a b s t : ℝ) (y y' : Fin m → ℝ) :
    (Fin.cons (a * s + b * t) (a • y + b • y') : Fin (m + 1) → ℝ) =
      a • (Fin.cons s y : Fin (m + 1) → ℝ) + b • (Fin.cons t y' : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem isCompact_sliceSet {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : IsCompact S) (t : ℝ) :
    IsCompact (sliceSet S t) := by
  have hcont : Continuous fun y : Fin m → ℝ => (Fin.cons t y : Fin (m + 1) → ℝ) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j
  refine Metric.isCompact_of_isClosed_isBounded (hS.isClosed.preimage hcont) ?_
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R, fun y hy => ?_⟩
  have h := hR hy
  rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr fun j => ?_
  have := norm_le_pi_norm (Fin.cons t y : Fin (m + 1) → ℝ) j.succ
  simp only [Fin.cons_succ] at this
  exact this.trans h

theorem convex_sliceSet {m : ℕ} {S : Set (Fin (m + 1) → ℝ)} (hS : Convex ℝ S) (t : ℝ) :
    Convex ℝ (sliceSet S t) := by
  intro y hy y' hy' a b ha hb hab
  show Fin.cons t (a • y + b • y') ∈ S
  have e : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
  rw [e, cons_affine]
  exact hS hy hy' ha hb hab

theorem smul_add_slice_subset {m : ℕ} {A B : Set (Fin (m + 1) → ℝ)} (l s t : ℝ) :
    l • sliceSet A s + (1 - l) • sliceSet B t ⊆
      sliceSet (l • A + (1 - l) • B) (l * s + (1 - l) * t) := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩
  show Fin.cons (l * s + (1 - l) * t) (l • y + (1 - l) • y') ∈ l • A + (1 - l) • B
  rw [cons_affine]
  exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, hy', rfl⟩, rfl⟩

theorem convex_slice_subset {m : ℕ} {A : Set (Fin (m + 1) → ℝ)} (hA : Convex ℝ A) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (s t : ℝ) :
    l • sliceSet A s + (1 - l) • sliceSet A t ⊆ sliceSet A (l * s + (1 - l) * t) := by
  refine (smul_add_slice_subset l s t).trans ?_
  intro y hy
  have hAA : l • A + (1 - l) • A = A := by
    rw [← hA.add_smul hl0 (by linarith)]
    simp
  have h2 : (Fin.cons (l * s + (1 - l) * t) y : Fin (m + 1) → ℝ) ∈ l • A + (1 - l) • A := hy
  rw [hAA] at h2
  exact h2

theorem brunnMinkowski : ∀ (m : ℕ) (A B : Set (Fin m → ℝ)), IsCompact A → IsCompact B →
    Convex ℝ A → Convex ℝ B → ∀ l : ℝ, 0 < l → l < 1 →
    volume A ^ l * volume B ^ (1 - l) ≤ volume (l • A + (1 - l) • B)
  | 0, A, B, _, _, _, _, l, hl0, hl1 => by
    have hvol : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
      rw [volume_pi]
      exact Measure.pi_of_empty _
    rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
    · subst hA
      simp [ENNReal.zero_rpow_of_pos hl0]
    rcases B.eq_empty_or_nonempty with hB | ⟨b, hb⟩
    · subst hB
      simp [ENNReal.zero_rpow_of_pos (sub_pos.mpr hl1)]
    have hmem : ∀ S : Set (Fin 0 → ℝ), S.Nonempty → (fun i => i.elim0 : Fin 0 → ℝ) ∈ S := by
      rintro S ⟨x, hx⟩
      have : x = fun i => i.elim0 := funext fun i => i.elim0
      rwa [← this]
    have hC : (l • A + (1 - l) • B).Nonempty := ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩⟩
    rw [hvol, Measure.dirac_apply_of_mem (hmem A ⟨a, ha⟩),
      Measure.dirac_apply_of_mem (hmem B ⟨b, hb⟩), Measure.dirac_apply_of_mem (hmem _ hC)]
    simp
  | m + 1, A, B, hAk, hBk, hAc, hBc, l, hl0, hl1 => by
    have IH := brunnMinkowski m
    set C := l • A + (1 - l) • B
    have hCk : IsCompact C := (hAk.smul l).add (hBk.smul (1 - l))
    have hsk : ∀ (S : Set (Fin (m + 1) → ℝ)), IsCompact S → ∀ t,
        volume (sliceSet S t) < ∞ := fun S hS t => (isCompact_sliceSet hS t).measure_lt_top
    have hbdd : ∀ (S : Set (Fin (m + 1) → ℝ)), IsCompact S →
        BddAbove (range fun t => (volume (sliceSet S t)).toReal) := by
      intro S hS
      obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall 0
      refine ⟨(volume (Metric.closedBall (0 : Fin m → ℝ) R)).toReal, ?_⟩
      rintro _ ⟨t, rfl⟩
      refine ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono fun y hy => ?_)
      have h := hR hy
      rw [Metric.mem_closedBall, dist_zero_right] at h ⊢
      refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr fun j => ?_
      have := norm_le_pi_norm (Fin.cons t y : Fin (m + 1) → ℝ) j.succ
      simp only [Fin.cons_succ] at this
      exact this.trans h
    have hslice : ∀ (S T : Set (Fin (m + 1) → ℝ)), IsCompact S → IsCompact T → Convex ℝ S →
        Convex ℝ T → ∀ (U : Set (Fin (m + 1) → ℝ)), IsCompact U →
        (∀ s t, l • sliceSet S s + (1 - l) • sliceSet T t ⊆ sliceSet U (l * s + (1 - l) * t)) →
        ∀ s t, (volume (sliceSet S s)).toReal ^ l * (volume (sliceSet T t)).toReal ^ (1 - l) ≤
          (volume (sliceSet U (l * s + (1 - l) * t))).toReal := by
      intro S T hS hT hSc hTc U hU hsub s t
      have h1 := IH _ _ (isCompact_sliceSet hS s) (isCompact_sliceSet hT t)
        (convex_sliceSet hSc s) (convex_sliceSet hTc t) l hl0 hl1
      have h2 := h1.trans (measure_mono (hsub s t))
      rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (hsk U hU _).ne h2
    have hlc : ∀ (S : Set (Fin (m + 1) → ℝ)), IsCompact S → Convex ℝ S →
        LogConcaveOn univ fun t => (volume (sliceSet S t)).toReal := by
      intro S hS hSc
      refine ⟨fun t _ => ENNReal.toReal_nonneg, fun s _ t _ l' hl0' hl1' => ?_⟩
      have h1 := IH _ _ (isCompact_sliceSet hS s) (isCompact_sliceSet hS t)
        (convex_sliceSet hSc s) (convex_sliceSet hSc t) l' hl0' hl1'
      have h2 := h1.trans (measure_mono (convex_slice_subset hSc hl0'.le hl1'.le s t))
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (hsk S hS _).ne h2
    have hPL := prekopaLeindler_one hl0 hl1 (hlc A hAk hAc) (hlc B hBk hBc) (hbdd A hAk)
      (hbdd B hBk) (h := fun t => (volume (sliceSet C t)).toReal) (fun t => ENNReal.toReal_nonneg)
      (measurable_volume_slice hCk.isClosed.measurableSet).ennreal_toReal
      (hslice A B hAk hBk hAc hBc C hCk fun s t => smul_add_slice_subset l s t)
    have hint : ∀ (S : Set (Fin (m + 1) → ℝ)), IsCompact S →
        ∫⁻ t, ENNReal.ofReal (volume (sliceSet S t)).toReal = volume S := by
      intro S hS
      rw [volume_eq_lintegral_slice hS.isClosed.measurableSet]
      congr 1
      ext t
      exact ENNReal.ofReal_toReal (hsk S hS t).ne
    rw [hint A hAk, hint B hBk, hint C hCk] at hPL
    exact hPL

end B0088
