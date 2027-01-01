module

public import B0198.Arithmetic.BoundaryVolume
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

namespace B0198.Arithmetic

open Metric MeasureTheory Module Set
open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable def faceMap (p : ι × Bool) (x : {i // i ≠ p.1} → ℝ) (i : ι) : ℝ :=
  if h : i = p.1 then (if p.2 then 1 else 0) else x ⟨i, h⟩

omit [Fintype ι] in
theorem faceMap_exists {x : ι → ℝ} (hx : x ∈ Icc 0 1) (i : ι)
    (hi : x i = 0 ∨ x i = 1) :
    ∃ p : ι × Bool, ∃ y ∈ Icc 0 1, faceMap p y = x := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ℝ) else 0) = x i := by
    rcases hi with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  refine ⟨(i, b), fun j => x j.val, ⟨fun j => hx.1 _, fun j => hx.2 _⟩, ?_⟩
  funext j
  by_cases h : j = i
  · subst j
    simpa [faceMap] using hb
  · simp [faceMap, h]

theorem faceMap_smooth (p : ι × Bool) : ContDiff ℝ 1 (faceMap p) := by
  apply contDiff_pi.mpr
  intro i
  by_cases h : i = p.1
  · simp only [faceMap, dite_eq_left h]
    exact contDiff_const
  · simp only [faceMap, dite_eq_right h]
    fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem volume_bound_of_faces (hn : finrank ℝ E = Fintype.card ι)
    {f : (ι → ℝ) → E} (hf : ContDiff ℝ 1 f) {s : Set E}
    (hs : ∀ z ∈ s, ∃ x ∈ Icc (0 : ι → ℝ) 1, f x = z ∧ ∃ i, x i = 0 ∨ x i = 1) :
    LinearVolumeBound μ s := by
  let t (p : ι × Bool) := (f ∘ faceMap p) '' Icc 0 1
  have hc (p) : ContDiff ℝ 1 (f ∘ faceMap p) := hf.comp (faceMap_smooth p)
  apply LinearVolumeBound.cover (t := t) (fun p => isCompact_Icc.image (hc p).continuous)
  · intro p
    refine cube_image_bound μ ?_ (hc p)
    have h : Fintype.card {i // i ≠ p.1} = Fintype.card ι - 1 := by
      simp
    rw [hn, h, Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨p.1⟩)]
  · intro z hz
    obtain ⟨x, hx, rfl, i, hi⟩ := hs z hz
    obtain ⟨p, y, hy, rfl⟩ := faceMap_exists hx i hi
    exact mem_iUnion.mpr ⟨p, y, hy, rfl⟩

end B0198.Arithmetic
