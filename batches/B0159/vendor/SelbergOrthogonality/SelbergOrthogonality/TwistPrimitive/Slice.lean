module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Selberg

variable {ι : Type*} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem infinitePi_map_restrict_finset (S : Finset ι) :
    (Measure.infinitePi (fun _ : ι => ν)).map (fun ω (i : ↥(S : Set ι)) => ω i) =
      Measure.pi (fun _ : ↥(S : Set ι) => ν) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := (Subtype.val : ↥(S : Set ι) → ι))
    Subtype.val_injective, Measure.infinitePi_eq_pi]

theorem infinitePi_le_of_slice [DecidableEq ι] (S : Finset ι) {E : Set (ι → ℝ)}
    (hE : MeasurableSet E) {β : ℝ≥0∞}
    (h : ∀ x : ι → ℝ, Measure.pi (fun _ : ↥(S : Set ι) => ν)
      {u | (fun i => if hi : i ∈ (S : Set ι) then u ⟨i, hi⟩ else x i) ∈ E} ≤ β) :
    Measure.infinitePi (fun _ : ι => ν) E ≤ β := by
  set P := Measure.infinitePi (fun _ : ι => ν)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· ∈ (S : Set ι))
  let f : (ι → ℝ) → (↥(S : Set ι) → ℝ) := fun ω i => ω i
  let g : (ι → ℝ) → (↥((S : Set ι)ᶜ) → ℝ) := fun ω i => ω i
  have hind : IndepFun f g P :=
    (iIndepFun_infinitePi (P := fun _ : ι => ν) (X := fun _ x => x)
      (fun _ => measurable_id)).indepFun_set _ _ disjoint_compl_right
      (fun _ => measurable_pi_apply _)
  have hf : Measurable f := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hg : Measurable g := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hmap : P.map e = (P.map f).prod (P.map g) :=
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have hE' : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
  have hPE : P E = P.map e (e.symm ⁻¹' E) := by
    rw [Measure.map_apply e.measurable hE', ← Set.preimage_comp]
    congr 1
    ext ω
    simp
  rw [hPE, hmap, Measure.prod_apply_symm hE', infinitePi_map_restrict_finset]
  calc ∫⁻ v, Measure.pi (fun _ : ↥(S : Set ι) => ν) ((fun u => (u, v)) ⁻¹' (e.symm ⁻¹' E)) ∂P.map g
      ≤ ∫⁻ _, β ∂P.map g := by
        apply lintegral_mono
        intro v
        refine le_trans (le_of_eq (congrArg _ ?_)) (h (fun i => if hi : i ∈ (S : Set ι) then 0
          else v ⟨i, hi⟩))
        ext u
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have he : e.symm (u, v) = (fun i => if hi : i ∈ (S : Set ι) then u ⟨i, hi⟩ else
            (fun i => if hi : i ∈ (S : Set ι) then (0 : ℝ) else v ⟨i, hi⟩) i) := by
          funext i
          by_cases hi : i ∈ (S : Set ι) <;> simp [e, hi]
        rw [he]
    _ = β := by simp

end Selberg
