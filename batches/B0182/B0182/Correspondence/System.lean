module

public import B0182.Correspondence.PatternNet
public import Mathlib.Topology.MetricSpace.Polish

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators NNReal Classical

attribute [local instance] shiftAction measurableConstVAdd_closedBall

variable {m : ℕ} [NeZero m]

theorem isSystem_of_map_eq (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1))
    [IsProbabilityMeasure ν] (hinv : ∀ l : ℕ →₀ ZMod m, Measure.map (l +ᵥ ·) ν = ν) :
    Statements.IsSystem (ℕ →₀ ZMod m) ν := by
  have : PolishSpace (closedBall (0 : ℂ) 1) := isClosed_closedBall.polishSpace
  exact ⟨inferInstance, inferInstance, measurableConstVAdd_closedBall,
    vaddInvariantMeasure_of_map_eq hinv⟩

theorem hasPhaseApprox_mono {G : Type*} [AddCommGroup G] [Fintype G] {k M : ℕ} {ε ε' : ℕ → ℝ}
    (hle : ∀ j, ε' j ≤ ε j) {f : G → ℂ} {h : Fin M → G} (hd : HasPhaseApprox m k M ε' f h) :
    HasPhaseApprox m k M ε f h := by
  obtain ⟨j, h1, h2, P, hP, F, hF, hc, hdj⟩ := hd
  exact ⟨j, h1, h2, P, hP, F, hF, hc, hdj.trans (hle j)⟩

noncomputable def empiricalProbability {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → closedBall (0 : ℂ) 1) (L : (ℕ →₀ ZMod m) →+ G) :
    ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1) :=
  ⟨empiricalMeasure f L, inferInstance⟩

theorem exists_limit_of_not_strongInverse {k : ℕ} {ι : Type} (G : ι → Type)
    [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] (hG : ∀ i (g : G i), m • g = 0)
    (hSI : ¬ Statements.StrongInverse m k G) :
    ∃ (η : ℝ) (ε : ℕ → ℝ) (net : (t : ℕ) → Finset (((Fin t → ZMod m) → ℂ) → ℂ))
      (a : ℕ → ℕ) (i : ℕ → ι) (f : ∀ j, G (i j) → closedBall (0 : ℂ) 1) (M : ℕ → ℕ)
      (h : ∀ j, Fin (M j) → G (i j))
      (ν : ProbabilityMeasure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)),
      0 < η ∧ (∀ j, 0 < ε j) ∧ Antitone ε ∧ (∀ j, ε j ≤ 1 / ((j : ℝ) + 1)) ∧ StrictMono M ∧
      (∀ t, ∀ F ∈ net t, Continuous F ∧ ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v‖ ≤ 1) ∧
      (∀ t, ∀ F ∈ net t, LipschitzWith (t : ℝ≥0) F) ∧
      (∀ t, 1 ≤ t → ∀ F : ((Fin t → ZMod m) → ℂ) → ℂ, LipschitzWith (t : ℝ≥0) F →
        (∀ v, ‖F v‖ ≤ 1) → ∃ F' ∈ net t, ∀ v, (∀ a, ‖v a‖ ≤ 1) → ‖F v - F' v‖ ≤ 1 / t) ∧
      (∀ j, η ≤ gowersNorm (k + 1) fun x => (f j x : ℂ)) ∧
      (∀ j, ¬ HasPhaseApprox m k (M j) ε (fun x => (f j x : ℂ)) (h j)) ∧
      (∀ j, IsSampling a {1, k + 1} net (fun x => (f j x : ℂ)) (h j)) ∧
      Tendsto (fun j => empiricalProbability (f j) (spanHom m (hG (i j)) (extendSeq (h j))))
        atTop (𝓝 ν) ∧
      (∀ l : ℕ →₀ ZMod m,
        Measure.map (l +ᵥ ·) (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) = ν) ∧
      Statements.IsSystem (ℕ →₀ ZMod m) (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) ∧
      Statements.IsErgodicAction (ℕ →₀ ZMod m)
        (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) ∧
      η ^ ((2 : ℝ) ^ (k + 1)) ≤ Statements.ghkPow (Γ := ℕ →₀ ZMod m)
        (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) (k + 1) evalZero := by
  obtain ⟨η, hη, ε0, hε0, hanti0, hfail0⟩ := exists_of_not_strongInverse G hSI
  set ε : ℕ → ℝ := fun j => min (ε0 j) (1 / ((j : ℝ) + 1))
  have hε : ∀ j, 0 < ε j := fun j => lt_min (hε0 j) (by positivity)
  have hanti : Antitone ε := fun a b hab => min_le_min (hanti0 hab)
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))
  have hε1 : ∀ j, ε j ≤ 1 / ((j : ℝ) + 1) := fun j => min_le_right _ _
  have hfail : ∀ M : ℕ, ∃ (i : ι) (f : G i → ℂ), (∀ x, ‖f x‖ ≤ 1) ∧
      η ≤ gowersNorm (k + 1) f ∧
      𝔼 h : Fin M → G i, (if HasPhaseApprox m k M ε f h then (1 : ℝ) else 0) < 1 / 2 := fun M => by
    obtain ⟨i, f, hf, hηf, hlt⟩ := hfail0 M
    refine ⟨i, f, hf, hηf, lt_of_le_of_lt (Finset.expect_le_expect fun h _ => ?_) hlt⟩
    by_cases h1 : HasPhaseApprox m k M ε f h
    · simp only [h1, hasPhaseApprox_mono (fun j => min_le_left _ _) h1, ↓reduceIte, le_refl]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  obtain ⟨net, hnetc, hnetl, hnet⟩ := exists_patternNet (m := m)
  obtain ⟨a, ha⟩ := exists_isSampling_threshold m {1, k + 1} net fun t F hF => (hnetc t F hF).2
  choose i0 f0 hf0 hη0 hdec0 using hfail
  have hchoice : ∀ M : ℕ, ∃ h : Fin M → G (i0 M),
      ¬ HasPhaseApprox m k M ε (f0 M) (fun t => h (Fin.castLE le_rfl t)) ∧
        IsSampling a {1, k + 1} net (f0 M) h := fun M =>
    exists_not_hasPhaseApprox_isSampling le_rfl a {1, k + 1} net (hdec0 M)
      (ha (G (i0 M)) (hG (i0 M)) (f0 M) (hf0 M) M)
  choose h0 hdec hsamp using hchoice
  let f1 : ∀ M, G (i0 M) → closedBall (0 : ℂ) 1 := fun M x =>
    ⟨f0 M x, mem_closedBall_zero_iff.2 (hf0 M x)⟩
  obtain ⟨ν, φ, hφ, hlim, hinv⟩ := exists_subseq_tendsto_invariant
    (fun M => empiricalProbability (f1 M) (spanHom m (hG (i0 M)) (extendSeq (h0 M))))
    fun M l => map_vadd_empiricalMeasure (f1 M) _ l
  let μs := fun j => empiricalProbability (f1 (φ j)) (spanHom m (hG (i0 (φ j)))
    (extendSeq (h0 (φ j))))
  have hsys := isSystem_of_map_eq (ν : Measure ((ℕ →₀ ZMod m) → closedBall (0 : ℂ) 1)) hinv
  refine ⟨η, ε, net, a, fun j => i0 (φ j), fun j => f1 (φ j), φ, fun j => h0 (φ j), ν, hη, hε,
    hanti, hε1, hφ, hnetc, hnetl, hnet, fun j => hη0 (φ j), fun j => hdec (φ j),
    fun j => hsamp (φ j), hlim, hinv, hsys, ?_, ?_⟩
  · refine isErgodicAction_of_sampling (fun j => hG (i0 (φ j))) (fun j => f1 (φ j))
      (fun j => extendSeq (h0 (φ j))) (μs := μs) (fun j => rfl) hlim hinv net hnetc hnet fun t ht =>
        ⟨a t, fun F hF => ?_⟩
    filter_upwards [eventually_ge_atTop (t + a t)] with j hj
    exact samplingError_le_of_isSampling (hsamp (φ j)) (Finset.mem_insert_self 1 _) ht le_rfl
      (hj.trans (hφ.id_le j)) hF
  · exact rpow_le_ghkPow_of_tendsto (fun j => f1 (φ j))
      (fun j => spanHom m (hG (i0 (φ j))) (extendSeq (h0 (φ j)))) (μs := μs) (fun j => rfl)
      hlim k
      hη.le fun j => hη0 (φ j)

end B0182
