module

public import B0182.Correspondence.Ergodicity
public import B0182.Correspondence.Net
public import B0182.Correspondence.Selection

@[expose] public section

namespace B0182

open Finset Metric
open scoped NNReal

section PatternNet

variable {m : ℕ} [NeZero m]

def unitPatterns (m t : ℕ) : Set ((Fin t → ZMod m) → ℂ) := {v | ∀ a, ‖v a‖ ≤ 1}

omit [NeZero m] in
theorem unitPatterns_eq_pi (m t : ℕ) :
    unitPatterns m t = Set.univ.pi fun _ => closedBall (0 : ℂ) 1 := by
  ext v
  simp [unitPatterns, Set.mem_pi]

omit [NeZero m] in
theorem isCompact_unitPatterns (t : ℕ) : IsCompact (unitPatterns m t) := by
  rw [unitPatterns_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1

noncomputable def patternRetraction (t : ℕ) (v : (Fin t → ZMod m) → ℂ) :
    (Fin t → ZMod m) → ℂ :=
  fun a => radialRetraction (v a)

theorem lipschitzWith_patternRetraction (t : ℕ) :
    LipschitzWith 1 (patternRetraction (m := m) t) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    rw [NNReal.coe_one, one_mul]
    refine (dist_pi_le_iff dist_nonneg).2 fun a => ?_
    refine (lipschitzWith_radialRetraction.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact dist_le_pi_dist v w a

omit [NeZero m] in
theorem patternRetraction_mem (t : ℕ) (v : (Fin t → ZMod m) → ℂ) :
    patternRetraction t v ∈ unitPatterns m t := fun _ => norm_radialRetraction_le _

omit [NeZero m] in
theorem patternRetraction_of_mem {t : ℕ} {v : (Fin t → ZMod m) → ℂ} (hv : v ∈ unitPatterns m t) :
    patternRetraction t v = v :=
  funext fun a => radialRetraction_of_norm_le (hv a)

theorem lipschitzWith_comp_patternRetraction {t : ℕ} {L : ℝ≥0}
    {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : LipschitzOnWith L F (unitPatterns m t)) :
    LipschitzWith L (F ∘ patternRetraction t) :=
  LipschitzWith.of_dist_le_mul fun v w => by
    refine (hF.dist_le_mul _ (patternRetraction_mem t v) _ (patternRetraction_mem t w)).trans ?_
    have := (lipschitzWith_patternRetraction (m := m) t).dist_le_mul v w
    rw [NNReal.coe_one, one_mul] at this
    exact mul_le_mul_of_nonneg_left this L.coe_nonneg

theorem exists_patternNet :
    ∃ net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ),
      (∀ t, ∀ F ∈ net t, Continuous F ∧ ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) ∧
      (∀ t, ∀ F ∈ net t, LipschitzWith (t : ℝ≥0) F) ∧
      (∀ t, 1 ≤ t → ∀ F : ((Fin t → ZMod m) → ℂ) → ℂ, LipschitzWith (t : ℝ≥0) F →
        (∀ v, ‖F v‖ ≤ 1) → ∃ F' ∈ net t, ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ 1 / t) := by
  classical
  have hε : ∀ t : ℕ, (0 : ℝ) < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose N hN hcov using fun t : ℕ =>
    exists_finset_lipschitz_net (unitPatterns m t) (isCompact_unitPatterns t) (t : ℝ≥0) (hε t)
  refine ⟨fun t => (N t).image fun F => F ∘ patternRetraction t, ?_, ?_, ?_⟩
  · intro t F hF
    obtain ⟨F0, hF0, rfl⟩ := mem_image.1 hF
    refine ⟨(lipschitzWith_comp_patternRetraction (hN t F0 hF0).1).continuous, fun v hv => ?_⟩
    change ‖F0 (patternRetraction t v)‖ ≤ 1
    rw [patternRetraction_of_mem hv]
    exact (hN t F0 hF0).2 v hv
  · intro t F hF
    obtain ⟨F0, hF0, rfl⟩ := mem_image.1 hF
    exact lipschitzWith_comp_patternRetraction (hN t F0 hF0).1
  · intro t ht F hF hF1
    obtain ⟨F0, hF0, hclose⟩ := hcov t F (hF.lipschitzOnWith) fun v _ => hF1 v
    refine ⟨F0 ∘ patternRetraction t, mem_image_of_mem _ hF0, fun v hv => ?_⟩
    change ‖F v - F0 (patternRetraction t v)‖ ≤ 1 / t
    rw [patternRetraction_of_mem hv, ← dist_eq_norm]
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    refine (hclose v hv).le.trans ?_
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

end PatternNet

section Restriction

variable {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ} [NeZero m]

def extendSeq {L : ℕ} (h : Fin L → G) (i : ℕ) : G := if hi : i < L then h ⟨i, hi⟩ else 0

omit [Fintype G] in
theorem extendSeq_of_lt {L : ℕ} (h : Fin L → G) {i : ℕ} (hi : i < L) :
    extendSeq h i = h ⟨i, hi⟩ := by
  simp [extendSeq, hi]

theorem samplingError_le_of_isSampling {a : ℕ → ℕ} {S : Finset ℕ}
    {net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ)} {f : G → ℂ} {L : ℕ}
    {h : Fin L → G} (hs : IsSampling a S net f h) {s : ℕ} (hsS : s ∈ S) {t n : ℕ} (ht : 1 ≤ t)
    (hn : a t ≤ n) (hle : t + n ≤ L) {F : ((Fin t → ZMod m) → ℂ) → ℂ} (hF : F ∈ net t) :
    ‖sampledCubeAverage s f F (fun i : Fin t => extendSeq h i)
        (fun i : Fin n => extendSeq h (t + i)) -
      patternCubeAverage s f F (fun i : Fin t => extendSeq h i)‖ ≤ 1 / t := by
  have key := hs t n ht hn hle s hsS F hF
  have e1 : (fun i : Fin t => extendSeq h i) = fun i => h (Fin.castLE hle (Fin.castAdd n i)) :=
    funext fun i => by
      rw [extendSeq_of_lt h (by omega)]
      rfl
  have e2 : (fun i : Fin n => extendSeq h (t + i)) =
      fun i => h (Fin.castLE hle (Fin.natAdd t i)) :=
    funext fun i => by
      rw [extendSeq_of_lt h (by omega)]
      rfl
  rw [e1, e2]
  exact key

end Restriction

end B0182
