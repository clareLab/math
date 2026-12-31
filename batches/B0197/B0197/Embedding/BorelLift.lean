module

public import B0197.Embedding.Lift
public import B0197.Measure.MeasurableLift

@[expose] public section

namespace B0197

open Statements MeasureTheory Set

noncomputable section

variable {k : ℕ}

def LiftSpace (k : ℕ) : Type := LayerSpace k × StrongDual ℝ (HorizontalFields k)

instance : NormedAddCommGroup (LiftSpace k) :=
  inferInstanceAs (NormedAddCommGroup (LayerSpace k × StrongDual ℝ (HorizontalFields k)))

instance : NormedSpace ℝ (LiftSpace k) :=
  inferInstanceAs (NormedSpace ℝ (LayerSpace k × StrongDual ℝ (HorizontalFields k)))

def LiftSpace.layer (y : LiftSpace k) : LayerSpace k :=
  Prod.fst (y : LayerSpace k × StrongDual ℝ (HorizontalFields k))

def LiftSpace.functional (y : LiftSpace k) : StrongDual ℝ (HorizontalFields k) :=
  Prod.snd (y : LayerSpace k × StrongDual ℝ (HorizontalFields k))

def LiftSpace.mk (h : LayerSpace k) (Λ : StrongDual ℝ (HorizontalFields k)) : LiftSpace k :=
  ((h, Λ) : LayerSpace k × StrongDual ℝ (HorizontalFields k))

theorem LiftSpace.layer_add (y z : LiftSpace k) : (y + z).layer = y.layer + z.layer := rfl

theorem LiftSpace.functional_add (y z : LiftSpace k) :
    (y + z).functional = y.functional + z.functional := rfl

theorem LiftSpace.layer_smul (c : ℝ) (y : LiftSpace k) : (c • y).layer = c • y.layer := rfl

theorem LiftSpace.functional_smul (c : ℝ) (y : LiftSpace k) :
    (c • y).functional = c • y.functional := rfl

theorem LiftSpace.norm_layer_le (y : LiftSpace k) : ‖y.layer‖ ≤ ‖y‖ :=
  norm_fst_le (y : LayerSpace k × StrongDual ℝ (HorizontalFields k))

theorem LiftSpace.norm_functional_le (y : LiftSpace k) : ‖y.functional‖ ≤ ‖y‖ :=
  norm_snd_le (y : LayerSpace k × StrongDual ℝ (HorizontalFields k))

theorem LiftSpace.norm_mk (h : LayerSpace k) (Λ : StrongDual ℝ (HorizontalFields k)) :
    ‖LiftSpace.mk h Λ‖ = max ‖h‖ ‖Λ‖ :=
  Prod.norm_def ((h, Λ) : LayerSpace k × StrongDual ℝ (HorizontalFields k))

theorem abs_pairing_le (hk : 0 < k) (y : LiftSpace k) (a : testBall k) :
    |inner ℝ y.layer (layerSequence k a) + y.functional (gradientField hk a)| ≤ ‖y‖ := by
  have ha := (testBall_iff_norm hk a).1 a.2
  rw [norm_testEmbedding, ← norm_layerSequence] at ha
  have h1 : |inner ℝ y.layer (layerSequence k a)| ≤ ‖y‖ * ‖layerSequence k a‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right y.norm_layer_le (norm_nonneg _))
  have h2 : |y.functional (gradientField hk a)| ≤ ‖y‖ * ‖gradientField hk a‖ := by
    rw [← Real.norm_eq_abs]
    exact (y.functional.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right y.norm_functional_le (norm_nonneg _))
  have h3 : ‖y‖ * ‖layerSequence k a‖ + ‖y‖ * ‖gradientField hk a‖ ≤ ‖y‖ := by
    rw [← mul_add]
    exact mul_le_of_le_one_right (norm_nonneg y) ha
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)

def pairingValue (hk : 0 < k) (y : LiftSpace k) : lp (fun _ : testBall k => ℝ) ⊤ :=
  ⟨fun a => inner ℝ y.layer (layerSequence k a) + y.functional (gradientField hk a),
    memℓp_infty_iff.2 ⟨‖y‖, by
      rintro _ ⟨a, rfl⟩
      exact (Real.norm_eq_abs _).trans_le (abs_pairing_le hk y a)⟩⟩

theorem pairingValue_apply (hk : 0 < k) (y : LiftSpace k) (a : testBall k) :
    pairingValue hk y a = inner ℝ y.layer (layerSequence k a) + y.functional (gradientField hk a) :=
  rfl

def pairingLinear (hk : 0 < k) : LiftSpace k →ₗ[ℝ] lp (fun _ : testBall k => ℝ) ⊤ where
  toFun := pairingValue hk
  map_add' y z := lp.ext (funext fun a => by
    rw [lp.coeFn_add, Pi.add_apply, pairingValue_apply, pairingValue_apply, pairingValue_apply,
      LiftSpace.layer_add, LiftSpace.functional_add, inner_add_left,
      add_apply]
    ring)
  map_smul' c y := lp.ext (funext fun a => by
    rw [lp.coeFn_smul, Pi.smul_apply, pairingValue_apply, pairingValue_apply,
      LiftSpace.layer_smul, LiftSpace.functional_smul, real_inner_smul_left,
      smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
    ring)

def pairing (hk : 0 < k) : LiftSpace k →L[ℝ] lp (fun _ : testBall k => ℝ) ⊤ :=
  (pairingLinear hk).mkContinuous 1 fun y => by
    rw [one_mul]
    refine lp.norm_le_of_forall_le (norm_nonneg y) fun a => ?_
    exact (Real.norm_eq_abs _).trans_le (abs_pairing_le hk y a)

theorem pairing_apply (hk : 0 < k) (y : LiftSpace k) (a : testBall k) :
    pairing hk y a = inner ℝ y.layer (layerSequence k a) + y.functional (gradientField hk a) :=
  rfl

theorem exists_pairing_eq (hk : 0 < k) {x : lp (fun _ : testBall k => ℝ) ⊤}
    (hx : x ∈ evaluationSpan k hk) : ∃ y : LiftSpace k, pairing hk y = x ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨h, Λ, hh, hΛ, hrep⟩ := exists_functional_lift hk ⟨x, hx⟩
  refine ⟨LiftSpace.mk h Λ, lp.ext (funext fun a => ?_), ?_⟩
  · rw [pairing_apply]
    exact (hrep a).symm
  · rw [LiftSpace.norm_mk]
    exact max_le hh hΛ

theorem exists_stronglyMeasurable_pairing_lift (hk : 0 < k)
    (E : Submodule ℝ (lp (fun _ : testBall k => ℝ) ⊤)) [FiniteDimensional ℝ E]
    (hE : E ≤ evaluationSpan k hk) {α : Type*} [MeasurableSpace α]
    {φ : α → lp (fun _ : testBall k => ℝ) ⊤} (hφ : StronglyMeasurable φ) (hφE : ∀ a, φ a ∈ E) :
    ∃ ψ : α → LiftSpace k, StronglyMeasurable ψ ∧ (∀ a, pairing hk (ψ a) = φ a) ∧
      ∀ a, ‖ψ a‖ ≤ 3 * ‖φ a‖ :=
  exists_stronglyMeasurable_lift (pairing hk) E (fun _ hv => exists_pairing_eq hk (hE hv)) hφ hφE

end

end B0197
