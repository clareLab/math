module

public import B0122.Lattice.PhaseFamilies
public import B0122.Analysis.CubeRootOverlapUniform
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix
open scoped Matrix.Norms.L2Operator

theorem projective_sum_ge {η a b : ℝ} (hη : 0 < η) (ha : η ≤ a) (hb : η ≤ b) :
    2 * η / (1 + 2 * η) ≤ (a + b) / (1 + a + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem exists_phase_families (η : ℝ) (hη : 0 < η) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b))
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration (2 * N) Λ → ℂ,
      SamePhase (2 * N) (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) a b).re) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ici η ×ˢ Set.Ici η → ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
          renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2 ≠ 0 ∧
          ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
              (upperRightQuarter L) x.1 x.2) - f x‖ ≤ ε) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ a b : ℝ, 0 < a → 0 < b →
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) a b).re) := by
  set κ : ℝ := 2 * η / (1 + 2 * η) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ < 1 := by
    rw [hκdef, div_lt_one (by linarith)]
    linarith
  set r : ℝ := (2 : ℝ) ^ (-(κ / 10)) with hrdef
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨s, σ, hsσ⟩ := exists_marker_choice hη hN f hf1
  obtain ⟨L₁, hL₁⟩ := eventually_pow_mul_pow_le 1 hr0.le hr1 (by norm_num : (0 : ℝ) < 1 / 4096)
  set L₀ := max L₁ 1 with hL₀def
  have hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * r ^ L ≤ 1 / 4096 := fun L hL => by
    have := hL₁ L (le_trans (le_max_left _ _) hL)
    rwa [pow_one] at this
  have hL₀1 : 1 ≤ L₀ := le_max_right _ _
  have hgrid : ∀ L, ∀ g ∈ gridFamily η L, g ∈ Set.Ici η ×ˢ Set.Ici η := fun L g hg =>
    ⟨(mem_gridPoints_ge hg).1, (mem_gridPoints_ge hg).2⟩
  have hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1 := fun L g hg =>
    (hsσ g (hgrid L g hg)).1
  have hG0 : ∀ L, ∀ g ∈ gridFamily η L, 0 ≤ g.1 ∧ 0 ≤ g.2 := fun L g hg =>
    ⟨hη.le.trans (mem_gridPoints_ge hg).1, hη.le.trans (mem_gridPoints_ge hg).2⟩
  have hQ : ∀ L, L₀ ≤ L → branchTotal κ L (gridFamily η L) ≤ 1 / 4096 := fun L hL =>
    (branchTotal_le_pow hκ0.le (card_gridFamily_le η L)).trans (hL₀ L hL)
  have hθ := rotationAngle_bounds (η := η) hκ0.le hL₀
  have hA := isRotationFamily_phaseGenerator (N := N) (L₀ := L₀) (κ := κ) (σ := σ) hN1 hs
  have hRef := uniformlyA1Admissible_reference N
  have hpres := isA1Preserving_boxInteraction (phaseGenerator N L₀ κ η s σ)
    (rotationAngle L₀ κ η) hr0 hr1 hA hθ
  have hfinal : ∀ U : ∀ Λ : Finset Site,
      ℝ → Matrix (Configuration (2 * N) Λ) (Configuration (2 * N) Λ) ℂ,
      (∀ Λ, IsPropagator (restrictedGenerator (boxInteraction (phaseGenerator N L₀ κ η s σ))
        Λ Λ) (U Λ)) → ∀ Λ ∈ Set.range fun L : ℕ => box (L + 1),
      U Λ 1 *ᵥ boxFamily (fun L => referenceVector L N) Λ =
        boxFamily (phaseVector N L₀ κ η s σ) Λ := by
    rintro U hU Λ ⟨L, rfl⟩
    simp only [boxFamily_box]
    exact propagator_mulVec_referenceVector hN1 hs
      (fun L hL => (hQ L hL).trans (by norm_num)) (L + 1) (hU _)
  refine ⟨boxFamily fun L => referenceVector L N, boxFamily (phaseVector N L₀ κ η s σ),
    ?_, ?_, ?_, ?_⟩
  · choose U hU using exists_isPropagator_boxInteraction hA
    have h1 := (hpres _ _ hRef (fun Λ => Λ) (fun Λ => Finset.Subset.refl Λ) U hU 1
      ⟨zero_le_one, le_rfl⟩).1
    have hΨ := uniformlyA1Admissible_congr
      (ψ := fun Λ => U Λ 1 *ᵥ boxFamily (fun L => referenceVector L N) Λ) (hfinal U hU) h1
    refine ⟨hRef, hΨ, boxInteraction (phaseGenerator N L₀ κ η s σ),
      isQuasiLocal_of_isRotationFamily hA (fun L => (hθ L).1)
        (rotationAngle_decay hr0 hr1 fun L => ⟨(hθ L).1, (hθ L).2.1⟩),
      hpres, fun Λ => ⟨U Λ, hU Λ⟩, fun U' hU' Λ hΛ => ?_⟩
    rw [hfinal U' hU' Λ hΛ]
  · intro L hL a b _ _
    rw [boxFamily_box]
    exact renyiOverlap_referenceVector hN1 hL a b
  · intro K hK hKsub ε hε
    obtain ⟨L₂, hL₂⟩ := phase_branchSum_marker hη hκ0 hκ1
      (fun x h1 h2 => projective_sum_ge hη h1 h2) (gridFamily η)
      (fun L g hg => mem_gridPoints_ge hg) (fun L => card_gridPoints_scale_le η L)
      (gridPoints_dense hη) N s σ hs f hf hf1 (fun L g hg => (hsσ g (hgrid L g hg)).2)
      K hK hKsub ε hε
    refine ⟨max L₂ L₀, fun L hL x hx => ?_⟩
    have hLL₀ : L₀ ≤ L := le_trans (le_max_right _ _) hL
    have hL1 : 1 ≤ L := le_trans hL₀1 hLL₀
    have hx1 := hKsub hx
    rw [boxFamily_box, phaseVector, ite_eq_left hLL₀, renyiOverlap_superposedVector hN1 hL1
      (card_gridFamily_le η L) ((hQ L hLL₀).trans (by norm_num)) hκ0.le hκ1.le (hG0 L) (hs L)
      (hη.trans_le hx1.1) (hη.trans_le hx1.2), Prod.mk.eta]
    exact hL₂ L (le_trans (le_max_left _ _) hL) x hx
  · intro L hL a b ha hb
    rw [boxFamily_box, phaseVector]
    split_ifs with hLL₀
    · exact renyiOverlap_superposedVector_edge hN1 hL (card_gridFamily_le η L)
        (lt_of_le_of_lt (hQ L hLL₀) (by norm_num)) hκ0.le hκ1.le (hG0 L) (hs L) ha hb
    · exact renyiOverlap_referenceVector_edge hN1 hL a b

theorem qubitsPerSite_eq (η : ℝ) : qubitsPerSite η = 2 * (⌊Real.pi / Real.sqrt (3 / 4 *
    (swapRatio η ^ 2) ^ 2 / (1 - swapRatio η ^ 2 + (swapRatio η ^ 2) ^ 2))⌋₊ + 1) :=
  rfl

theorem qubitsPerSite_one : qubitsPerSite 1 = 28 := by
  rw [qubitsPerSite_eq, swapRatio_one]
  have hθ : Real.sqrt (3 / 4 * ((1 / 2 : ℝ) ^ 2) ^ 2 / (1 - (1 / 2) ^ 2 + ((1 / 2) ^ 2) ^ 2)) =
      Real.sqrt (3 / 52) := by norm_num
  have hs : 0 < Real.sqrt (3 / 52) := Real.sqrt_pos.mpr (by norm_num)
  have hs1 : Real.sqrt (3 / 52) ≤ 3.14 / 13 := by
    have h := Real.sqrt_le_sqrt (show (3 / 52 : ℝ) ≤ (3.14 / 13) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hs2 : (3.15 : ℝ) / 14 < Real.sqrt (3 / 52) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hfl : ⌊Real.pi / Real.sqrt (3 / 52)⌋₊ = 13 := by
    rw [Nat.floor_eq_iff (div_nonneg Real.pi_pos.le hs.le), le_div_iff₀ hs, div_lt_iff₀ hs]
    have h1 := Real.pi_gt_d2
    have h2 := Real.pi_lt_d2
    push_cast
    constructor <;> nlinarith
  rw [hθ, hfl]

theorem uniformA1PhaseApproximation : Statements.UniformA1PhaseApproximation := by
  refine ⟨qubitsPerSite_one, fun η hη => ?_⟩
  set r₀ := swapRatio η ^ 2 with hr₀
  set θ₀ := Real.sqrt (3 / 4 * r₀ ^ 2 / (1 - r₀ + r₀ ^ 2)) with hθ₀def
  have hθ₀ : 0 < θ₀ := by
    have h1 : 0 < r₀ := pow_pos (swapRatio_pos hη) 2
    have h2 : 0 < 1 - r₀ + r₀ ^ 2 := by nlinarith
    exact Real.sqrt_pos.mpr (by positivity)
  set N := ⌊Real.pi / θ₀⌋₊ + 1 with hNdef
  have hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * Complex.arg (cubeRootOverlap a b) := by
    intro a b ha hb
    have h1 := arg_cubeRootOverlap_ge hη ha hb
    have h2 : Real.pi / θ₀ < N := by
      rw [hNdef]
      push_cast
      exact Nat.lt_floor_add_one _
    have h3 : Real.pi < N * θ₀ := by rwa [div_lt_iff₀ hθ₀] at h2
    have h4 : (N : ℝ) * θ₀ ≤ N * Complex.arg (cubeRootOverlap a b) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  exact fun f hf hf1 => exists_phase_families η hη N (Nat.le_add_left 1 _) hN f hf hf1

theorem exists_continuous_circle_extension (g : ℕ × ℕ → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    ∃ f : ℝ × ℝ → ℂ, Continuous f ∧ (∀ x, ‖f x‖ = 1) ∧
      ∀ a b : ℕ, f ((a : ℝ), (b : ℝ)) = g (a, b) := by
  have he : Topology.IsClosedEmbedding (fun p : ℕ × ℕ => ((p.1 : ℝ), (p.2 : ℝ))) :=
    Nat.isClosedEmbedding_coe_real.prodMap Nat.isClosedEmbedding_coe_real
  obtain ⟨F, -, hF⟩ := ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
    ⟨fun p : ℕ × ℕ => Complex.arg (g p), continuous_of_discreteTopology⟩ (t := Set.univ)
    (fun _ => Set.mem_univ _) Set.univ_nonempty he
  refine ⟨fun x => Complex.exp ((F x : ℂ) * Complex.I),
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp F.continuous).mul
      continuous_const), fun x => Complex.norm_exp_ofReal_mul_I _, fun a b => ?_⟩
  have h := congrFun hF (a, b)
  simp only [Function.comp_apply, ContinuousMap.coe_mk] at h
  simp only
  rw [h]
  have := Complex.norm_mul_exp_arg_mul_I (g (a, b))
  rwa [hg (a, b), Complex.ofReal_one, one_mul] at this

theorem pi_lt_fourteen_mul_arg {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.pi < ((14 : ℕ) : ℝ) * Complex.arg (cubeRootOverlap a b) := by
  have h1 := arg_cubeRootOverlap_ge one_pos ha hb
  rw [swapRatio_one] at h1
  have h2 : (3.15 : ℝ) / 14 <
      Real.sqrt (3 / 4 * ((1 / 2) ^ 2) ^ 2 / (1 - (1 / 2) ^ 2 + ((1 / 2) ^ 2) ^ 2)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3 := Real.pi_lt_d2
  push_cast
  linarith

theorem integerReplicaPhases (g : ℕ × ℕ → ℂ) (hg : ∀ x, ‖g x‖ = 1) :
    ∃ Ref Ψ : ∀ Λ : Finset Site, Configuration 28 Λ → ℂ,
      SamePhase 28 (Set.range fun L : ℕ => box (L + 1)) Ref Ψ ∧
      (∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        Filter.Tendsto (fun L : ℕ =>
          phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β)) Filter.atTop (nhds (g (α, β)))) ∧
      (∀ L : ℕ, 1 ≤ L → ∀ α β : ℕ, 1 ≤ α → 1 ≤ β →
        (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ref (box L)) (leftHalf L) (lowerRightQuarter L)
            (upperRightQuarter L) α β).re ∧
        (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).im = 0 ∧
        0 < (renyiOverlap (Ψ (box L)) (insert (leftEdgeNeighbour L) (leftHalf L))
            (lowerRightQuarter L) (upperRightQuarter L) α β).re) := by
  obtain ⟨f, hfc, hf1, hfg⟩ := exists_continuous_circle_extension g hg
  obtain ⟨Ref, Ψ, hsame, hRef, hconv, hedge⟩ := exists_phase_families 1 one_pos 14 (by norm_num)
    (fun a b ha hb => pi_lt_fourteen_mul_arg ha hb) f hfc.continuousOn (fun x _ => hf1 x)
  refine ⟨Ref, Ψ, hsame, fun α β hα1 hβ1 => ?_, fun L hL α β hα hβ => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hsub : ({((α : ℝ), (β : ℝ))} : Set (ℝ × ℝ)) ⊆ Set.Ici 1 ×ˢ Set.Ici 1 := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨Nat.one_le_cast.mpr hα1, Nat.one_le_cast.mpr hβ1⟩
    obtain ⟨L₀, hL₀⟩ := hconv {((α : ℝ), (β : ℝ))} isCompact_singleton hsub (ε / 2)
      (half_pos hε)
    refine ⟨L₀, fun L hL => ?_⟩
    have h : ‖phase (renyiOverlap (Ψ (box L)) (leftHalf L) (lowerRightQuarter L)
        (upperRightQuarter L) α β) - f ((α : ℝ), (β : ℝ))‖ ≤ ε / 2 :=
      (hL₀ L hL _ (Set.mem_singleton _)).2
    rw [dist_eq_norm, ← hfg α β]
    linarith
  · have hα' : (0 : ℝ) < α := by exact_mod_cast hα
    have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
    have h1 := hRef L hL α β hα' hβ'
    have h2 := hedge L hL α β hα' hβ'
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

end B0122
