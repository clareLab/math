module

public import B0182.HostKra.FourierVertex
public import B0182.HostKra.MaximalVertex

@[expose] public section

namespace B0182

open MeasureTheory Filter

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [mX : MeasurableSpace X]
  [StandardBorelSpace X] [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover

theorem condExp_cubeMeasure_of_maximal_eq_fourierSigma {n d : ℕ} (v : Fin n → Bool)
    (hd : vertexWeight v = d + 1) {S : Set (Fin n → Bool)} (hs : IsLowerSet S) (hv : v ∉ S)
    (hl : Set.Iio v ⊆ S) {a : X → ℝ} (ha : Measurable a) (ha1 : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
    (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))[fun c => a (c v) | coordinateSigma S]
      =ᵐ[(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))]
        fun c => ((μ : Measure X)[a | fourierSigma Γ μ d]) (c v) := by
  set g := (μ : Measure X)[a | fourierSigma Γ μ d] with hgdef
  have hgm : Measurable g :=
    (stronglyMeasurable_condExp.measurable).mono (fourierSigma_le Γ μ d) le_rfl
  obtain ⟨b, hb, -, hbv⟩ := exists_condExp_cubeMeasure_compl μ E hE hcover (vertexWeight v) ha ha1
  have hmax := condExp_cubeMeasure_of_maximal μ E hE hcover v hs hv hl ha ha1 (hbv _)
  have h0 := hbv (fun _ => false)
  dsimp only at h0
  rw [hd] at h0
  have hV := condExp_comp_cubeMeasure_eq_fourierSigma μ E hE hcover d ha (C := 1) fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ha1 x).1]
    exact (ha1 x).2
  rw [← hgdef] at hV
  have hbg : ∀ᵐ x ∂(μ : Measure X), b x = g x := by
    rw [← map_eval_cubeMeasure Γ μ (d + 1) (fun _ => false)]
    exact (ae_map_iff (measurable_pi_apply _).aemeasurable (measurableSet_eq_fun hb hgm)).2
      (h0.symm.trans hV)
  have hbg' : ∀ᵐ c ∂(cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)), b (c v) = g (c v) := by
    rw [← map_eval_cubeMeasure Γ μ n v] at hbg
    exact ae_of_ae_map (measurable_pi_apply v).aemeasurable hbg
  filter_upwards [hmax, hbg'] with c h1 h2
  rw [h1, h2]

end B0182
