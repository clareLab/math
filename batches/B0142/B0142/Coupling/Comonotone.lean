module

public import B0142.Coupling.PositivePart

@[expose] public section

namespace B0142

open MeasureTheory Set

theorem lintegral_abs_comonotone_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ] {A B : Ω → ℝ}
    (hA : Measurable A) (hB : Measurable B) {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfA : μ.map f = P.map A) (hgB : μ.map g = P.map B) :
    ∫⁻ ω, ENNReal.ofReal |A ω + B ω| ∂P ≤ ∫⁻ z, ENNReal.ofReal |f z + g z| ∂μ := by
  have hfA' : μ.map (fun z ↦ -f z) = P.map (fun ω ↦ -A ω) := by
    rw [map_neg_eq hf.measurable, hfA, ← map_neg_eq hA]
  have hgB' : μ.map (fun z ↦ -g z) = P.map (fun ω ↦ -B ω) := by
    rw [map_neg_eq hg.measurable, hgB, ← map_neg_eq hB]
  have h1 := le_lintegral_posPart_comonotone hA hB (Or.inl ⟨hf, hg⟩) hfA hgB 0
  have h2 := le_lintegral_posPart_comonotone hA.neg hB.neg
    (Or.inr ⟨fun a b h ↦ neg_le_neg (hf h), fun a b h ↦ neg_le_neg (hg h)⟩) hfA' hgB' 0
  have e1 : ∀ z, ENNReal.ofReal |f z + g z| =
      ENNReal.ofReal (f z + g z - 0) + ENNReal.ofReal (-f z + -g z - 0) := by
    intro z
    rw [ofReal_abs_eq_add]
    congr 2 <;> ring
  have e2 : ∀ ω, ENNReal.ofReal |A ω + B ω| =
      ENNReal.ofReal (A ω + B ω - 0) + ENNReal.ofReal (-A ω + -B ω - 0) := by
    intro ω
    rw [ofReal_abs_eq_add]
    congr 2 <;> ring
  simp_rw [e1, e2]
  rw [lintegral_add_left (f := fun ω ↦ ENNReal.ofReal (A ω + B ω - 0))
      ((hA.add hB).sub_const 0).ennreal_ofReal,
    lintegral_add_left (f := fun z ↦ ENNReal.ofReal (f z + g z - 0))
      ((hf.measurable.add hg.measurable).sub_const 0).ennreal_ofReal]
  exact add_le_add h1 h2

end B0142
