module

public import B0082.Graph.TreePoints
public import B0082.Distortion.Ball
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace B0082

open Real SimpleGraph
open scoped NNReal

def circularSector (ℓ : ℝ) : Set ℂ :=
  {ζ | ‖ζ‖ ≤ 1 ∧ 0 ≤ ζ.im ∧ ζ.im * Real.cos ℓ - ζ.re * Real.sin ℓ ≤ 0}

theorem arg_mem_of_mem_circularSector {ℓ : ℝ} (hℓ0 : 0 < ℓ) {ζ : ℂ}
    (hζ : ζ ∈ circularSector ℓ) : 0 ≤ Complex.arg ζ ∧ Complex.arg ζ ≤ ℓ := by
  obtain ⟨-, him, hlin⟩ := hζ
  refine ⟨Complex.arg_nonneg_iff.mpr him, ?_⟩
  by_contra hlt
  push Not at hlt
  have hz0 : ζ ≠ 0 := by
    rintro rfl
    rw [Complex.arg_zero] at hlt
    linarith
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hz0
  have hs : ‖ζ‖ * Real.sin (Complex.arg ζ - ℓ) = ζ.im * Real.cos ℓ - ζ.re * Real.sin ℓ := by
    rw [Real.sin_sub, ← Complex.norm_mul_cos_arg, ← Complex.norm_mul_sin_arg]
    ring
  have hpos := Real.sin_pos_of_pos_of_lt_pi (x := Complex.arg ζ - ℓ) (by linarith)
    (by linarith [Complex.arg_le_pi ζ])
  nlinarith

theorem polar_mem_circularSector {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π) {r s : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : polar r (ℓ * s) ∈ circularSector ℓ := by
  refine ⟨by rw [norm_polar hr0]; exact hr1, ?_, ?_⟩
  · exact mul_nonneg hr0 (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
  · show r * Real.sin (ℓ * s) * Real.cos ℓ - r * Real.cos (ℓ * s) * Real.sin ℓ ≤ 0
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := ℓ - ℓ * s) (by nlinarith) (by nlinarith)
    rw [Real.sin_sub] at h
    nlinarith [mul_nonneg hr0 h]

theorem arg_polar_mul {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓπ : ℓ < π) {r s : ℝ} (hr : 0 < r) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : Complex.arg (polar r (ℓ * s)) = ℓ * s := by
  rw [polar_eq_mul]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by nlinarith, by nlinarith⟩

variable {V : Type} {G : SimpleGraph V} {w : V → V → ℝ}

theorem metricGraphDist_same_dart [Fintype V]
    (hw : IsEdgeWeight G w) (hG : G.Connected)
    (hgeo : ∀ d : G.Dart, w d.fst d.snd ≤ weightedDist G w d.fst d.snd) (d : G.Dart)
    (s t : unitInterval) :
    metricGraphDist G w (d, s) (d, t) = w d.fst d.snd * |(s : ℝ) - t| := by
  refine le_antisymm (metricGraphDist_le_same_dart d s t) ?_
  have ha := dartLength_pos hw d
  have hs0 := unitInterval.nonneg s
  have hs1 := unitInterval.le_one s
  have ht0 := unitInterval.nonneg t
  have ht1 := unitInterval.le_one t
  have hab : |(s : ℝ) - t| ≤ s + t ∧ |(s : ℝ) - t| ≤ (1 - s) + (1 - t) ∧ |(s : ℝ) - t| ≤ 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  refine le_metricGraphDist w (fun b c => ?_) (fun _ => le_rfl) (fun h => absurd h.symm
    (Dart.symm_ne d))
  have hD := weightedDist_nonneg hw hG
  have hDsymm : w d.fst d.snd ≤ weightedDist G w d.snd d.fst := by
    rw [weightedDist_comm hw hG]
    exact hgeo d
  cases b <;> cases c <;>
    simp only [routeLength, endpointDist, endpoint, Bool.cond_false, Bool.cond_true] <;>
    nlinarith [hD d.fst d.fst, hD d.snd d.snd, hgeo d, hDsymm,
      mul_le_mul_of_nonneg_left hab.1 ha.le,
      mul_le_mul_of_nonneg_left hab.2.1 ha.le, mul_le_mul_of_nonneg_left hab.2.2 ha.le]

noncomputable def sectorPoint (d : G.Dart) (ζ : ℂ) :
    {y : ℝ≥0 × (G.Dart × unitInterval) // y.1 ≤ 1} :=
  ⟨(⟨min ‖ζ‖ 1, le_min (norm_nonneg _) zero_le_one⟩,
    (d, Set.projIcc 0 1 zero_le_one (Complex.arg ζ / w d.fst d.snd))),
    by rw [← NNReal.coe_le_coe]; exact min_le_right _ _⟩

theorem sectorPoint_dist [Fintype V] (hw : IsEdgeWeight G w)
    (hG : G.Connected) (hgeo : ∀ d : G.Dart, w d.fst d.snd ≤ weightedDist G w d.fst d.snd)
    (d : G.Dart) (hπ : w d.fst d.snd < π) {ζ ζ' : ℂ} (hζ : ζ ∈ circularSector (w d.fst d.snd))
    (hζ' : ζ' ∈ circularSector (w d.fst d.snd)) :
    euclideanConeDist (metricGraphDist G w) (sectorPoint (w := w) d ζ).1
      (sectorPoint (w := w) d ζ').1 = ‖ζ - ζ'‖ := by
  have ha := dartLength_pos hw d
  obtain ⟨a0, a1⟩ := arg_mem_of_mem_circularSector ha hζ
  obtain ⟨b0, b1⟩ := arg_mem_of_mem_circularSector ha hζ'
  have p1 : ((Set.projIcc 0 1 zero_le_one (Complex.arg ζ / w d.fst d.snd) : unitInterval) : ℝ) =
      Complex.arg ζ / w d.fst d.snd :=
    congrArg Subtype.val (Set.projIcc_of_mem _ ⟨div_nonneg a0 ha.le, (div_le_one ha).mpr a1⟩)
  have p2 : ((Set.projIcc 0 1 zero_le_one (Complex.arg ζ' / w d.fst d.snd) : unitInterval) : ℝ) =
      Complex.arg ζ' / w d.fst d.snd :=
    congrArg Subtype.val (Set.projIcc_of_mem _ ⟨div_nonneg b0 ha.le, (div_le_one ha).mpr b1⟩)
  have hm1 : min ‖ζ‖ 1 = ‖ζ‖ := min_eq_left hζ.1
  have hm2 : min ‖ζ'‖ 1 = ‖ζ'‖ := min_eq_left hζ'.1
  show √((min ‖ζ‖ 1) ^ 2 + (min ‖ζ'‖ 1) ^ 2 - 2 * min ‖ζ‖ 1 * min ‖ζ'‖ 1 *
    Real.cos (min π (metricGraphDist G w (d, Set.projIcc 0 1 zero_le_one
      (Complex.arg ζ / w d.fst d.snd)) (d, Set.projIcc 0 1 zero_le_one
        (Complex.arg ζ' / w d.fst d.snd))))) = _
  rw [metricGraphDist_same_dart hw hG hgeo, p1, p2, hm1, hm2,
    show w d.fst d.snd * |Complex.arg ζ / w d.fst d.snd - Complex.arg ζ' / w d.fst d.snd| =
      |Complex.arg ζ - Complex.arg ζ'| by
      rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
      congr 1
      field_simp,
    min_eq_right (by rw [abs_le]; constructor <;> linarith), Real.cos_abs,
    ← norm_sub_sq_eq_arg, Real.sqrt_sq (norm_nonneg _)]

end B0082
