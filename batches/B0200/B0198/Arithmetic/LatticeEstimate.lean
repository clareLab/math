module

public import B0198.Arithmetic.SignatureIsometry
public import B0198.Arithmetic.SectorBoundary

@[expose] public section

namespace B0198.Arithmetic

open MeasureTheory Bornology NumberField mixedEmbedding Units.dirichletUnitTheorem
open scoped Classical

variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def LatticeEstimate (f : E → F) (z : F) (p : ℕ) (C : ℝ) : Prop :=
  IsBounded (Function.support f) ∧ ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (ρ : ℝ), 0 < ρ → ρ ≤ 1 → (∀ x : E, ∃ w : L, ‖x - w.val‖ ≤ ρ) →
    ∀ a : E, ‖ZLattice.covolume L volume • latticeSum L f a - z‖ ≤ C * ρ ^ p

theorem LatticeEstimate.comp {f : G → F} {z : F} {p : ℕ} {C : ℝ}
    (h : LatticeEstimate f z p C) (e : E ≃ₗᵢ[ℝ] G) (he : MeasurePreserving e volume volume) :
    LatticeEstimate (f ∘ e) z p C := by
  refine ⟨e.isometry.antilipschitzWith.isBounded_preimage h.1, ?_⟩
  intro L _ _ ρ hp hr hc a
  let g := e.symm.toContinuousLinearEquiv
  let M := ZLattice.comap ℝ L g.toLinearMap
  let b := ZLattice.comap_equiv ℝ L g.toLinearEquiv
  have hb (x : L) : (b x).val = e x.val := rfl
  have hm (x : G) : ∃ w : M, ‖x - w.val‖ ≤ ρ := by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨w, hw⟩ := hc y
    refine ⟨b w, ?_⟩
    rw [hb, ← map_sub, e.norm_map]
    exact hw
  have hg : MeasurePreserving g volume volume := by
    have hh : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume := he
    exact hh.symm
  have hV : ZLattice.covolume M volume = ZLattice.covolume L volume :=
    ZLattice.covolume_comap L volume volume (e := g) hg
  have hs : latticeSum L (f ∘ e) a = latticeSum M f (e a) := by
    apply finsum_eq_of_bijective b b.bijective
    intro w
    change f (e (a + w.val)) = f (e a + (b w).val)
    rw [hb, map_add]
  rw [← hV, hs]
  exact h.2 M ρ hp hr hm (e a)

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

def SignedEstimate (B : logSpace K → ℝ) (W : ℝ → F) (z : F) (p : ℕ) (C : ℝ) : Prop :=
  IsBounded (Function.support B) ∧ Integrable B ∧ 0 < (∫ t, B t) ∧
    ∀ s, LatticeEstimate (signedWeight B W s) z p C

theorem SignedEstimate.transfer {B : logSpace L → ℝ} {W : ℝ → F} {z : F} {p : ℕ} {C : ℝ}
    (h : SignedEstimate B W z p C) (e : PlaceEquiv K L) :
    SignedEstimate (B ∘ e.logIsometry) W z p C := by
  obtain ⟨hb, hi, hp, hs⟩ := h
  have he := e.volume_logIsometry.integral_comp e.logIsometry.toHomeomorph.measurableEmbedding B
  refine ⟨e.logIsometry.isometry.antilipschitzWith.isBounded_preimage hb,
    e.volume_logIsometry.integrable_comp_of_integrable hi, he.symm ▸ hp, fun s => ?_⟩
  rw [funext (e.signedWeight_mixedIsometry B W s)]
  exact (hs _).comp e.mixedIsometry e.volume_mixedIsometry

end B0198.Arithmetic
