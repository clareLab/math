module

public import B0122.Analysis.BranchConvergence
public import B0122.Analysis.CubeRootOverlapBounds
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace B0122

open B0077
open Complex

theorem markedOverlap_ne_zero {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (σ : Bool) : markedOverlap a b s σ ≠ 0 := fun h => by
  have := markedOverlap_re_pos ha hb hs0 hs1 σ
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

theorem continuous_two_six_rpow_neg :
    Continuous (fun t : ℝ => (2 : ℝ) ^ (-t)) ∧ Continuous (fun t : ℝ => (6 : ℝ) ^ (-t)) :=
  ⟨continuous_const.rpow continuous_neg (fun _ => Or.inl (by norm_num)),
    continuous_const.rpow continuous_neg (fun _ => Or.inl (by norm_num))⟩

theorem continuous_identityCoeff : Continuous identityCoeff := by
  show Continuous fun t : ℝ => ((2 : ℝ) ^ (-t) + (6 : ℝ) ^ (-t)) / 2
  exact (continuous_two_six_rpow_neg.1.add continuous_two_six_rpow_neg.2).div_const 2

theorem continuous_swapCoeff : Continuous swapCoeff := by
  show Continuous fun t : ℝ => ((2 : ℝ) ^ (-t) - (6 : ℝ) ^ (-t)) / 2
  exact (continuous_two_six_rpow_neg.1.sub continuous_two_six_rpow_neg.2).div_const 2

theorem continuous_cubeRootOverlap : Continuous fun p : ℝ × ℝ => cubeRootOverlap p.1 p.2 := by
  have hc := continuous_identityCoeff
  have hd := continuous_swapCoeff
  show Continuous fun p : ℝ × ℝ => ((identityCoeff p.1 * identityCoeff p.2 : ℝ) : ℂ) +
    primitiveCubeRoot * ((swapCoeff p.1 * swapCoeff p.2 : ℝ) : ℂ)
  exact (continuous_ofReal.comp ((hc.comp continuous_fst).mul (hc.comp continuous_snd))).add
    (continuous_const.mul
      (continuous_ofReal.comp ((hd.comp continuous_fst).mul (hd.comp continuous_snd))))

theorem continuousOn_markedOverlap {η B : ℝ} (hη : 0 < η) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => markedOverlap p.2.1 p.2.2 p.1 true)
      (Set.Icc 0 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B)) := by
  have he : Continuous fun p : ℝ × ℝ × ℝ => 1 + p.2.1 + p.2.2 :=
    (continuous_const.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)
  have hpos : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B),
      0 < 1 + p.2.1 + p.2.2 := by
    intro p hp
    have := hp.2.1.1
    have := hp.2.2.1
    linarith
  have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => (1 - p.1) ^ (1 + p.2.1 + p.2.2))
      (Set.Icc 0 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B)) :=
    (continuous_const.sub continuous_fst).continuousOn.rpow he.continuousOn
      (fun p hp => Or.inr (hpos p hp))
  have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ (1 + p.2.1 + p.2.2))
      (Set.Icc 0 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B)) :=
    continuous_fst.continuousOn.rpow he.continuousOn (fun p hp => Or.inr (hpos p hp))
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => cubeRootOverlap p.2.1 p.2.2 :=
    continuous_cubeRootOverlap.comp continuous_snd
  simp only [markedOverlap, ite_true]
  exact (continuous_ofReal.comp_continuousOn h1).add
    ((continuous_ofReal.comp_continuousOn h2).mul h3.continuousOn)

theorem continuousOn_phase_markedOverlap {η B : ℝ} (hη : 0 < η) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => phase (markedOverlap p.2.1 p.2.2 p.1 true))
      (Set.Icc 0 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B)) := by
  have hc := continuousOn_markedOverlap (B := B) hη
  have hne : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B),
      markedOverlap p.2.1 p.2.2 p.1 true ≠ 0 := fun p hp =>
    markedOverlap_ne_zero (hη.trans_le hp.2.1.1) (hη.trans_le hp.2.2.1) hp.1.1 hp.1.2 true
  unfold phase
  exact hc.div (continuous_ofReal.comp_continuousOn hc.norm)
    (fun p hp => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p hp)))

theorem phase_conj (z : ℂ) : phase ((starRingEnd ℂ) z) = (starRingEnd ℂ) (phase z) := by
  unfold phase
  rw [map_div₀, Complex.conj_ofReal, Complex.norm_conj]

theorem norm_phase_markedOverlap_pow_sub (a b a' b' s : ℝ) (N : ℕ) (σ : Bool) :
    ‖phase (markedOverlap a b s σ ^ N) - phase (markedOverlap a' b' s σ ^ N)‖ =
      ‖phase (markedOverlap a b s true) ^ N - phase (markedOverlap a' b' s true) ^ N‖ := by
  cases σ
  · rw [markedOverlap_false, markedOverlap_false, ← map_pow, ← map_pow, phase_conj, phase_conj,
      ← map_sub, Complex.norm_conj, phase_pow, phase_pow]
  · rw [phase_pow, phase_pow]

theorem exists_phase_markedOverlap_pow_close {η B : ℝ} (hη : 0 < η) (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ σ : Bool, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∀ x' ∈ Set.Icc η B ×ˢ Set.Icc η B, |x.1 - x'.1| ≤ ρ → |x.2 - x'.2| ≤ ρ →
        ‖phase (markedOverlap x.1 x.2 s σ ^ N) - phase (markedOverlap x'.1 x'.2 s σ ^ N)‖ ≤
          ε := by
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc η B ×ˢ Set.Icc η B)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hu := hK.uniformContinuousOn_of_continuous (continuousOn_phase_markedOverlap (B := B) hη)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / (N + 1)) (by positivity)
  refine ⟨δ / 2, by positivity, fun s hs σ x hx x' hx' h1 h2 => ?_⟩
  have hdist : dist (s, x) (s, x') < δ := by
    rw [Prod.dist_eq, dist_self, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact lt_of_le_of_lt (max_le (by positivity) (max_le h1 h2)) (by linarith)
  have hp := hδu (s, x) ⟨hs, hx⟩ (s, x') ⟨hs, hx'⟩ hdist
  rw [dist_eq_norm] at hp
  have ha : 0 < x.1 := hη.trans_le hx.1.1
  have hb : 0 < x.2 := hη.trans_le hx.2.1
  have ha' : 0 < x'.1 := hη.trans_le hx'.1.1
  have hb' : 0 < x'.2 := hη.trans_le hx'.2.1
  rw [norm_phase_markedOverlap_pow_sub]
  have hn1 := norm_phase_of_ne_zero (markedOverlap_ne_zero ha hb hs.1 hs.2 true)
  have hn2 := norm_phase_of_ne_zero (markedOverlap_ne_zero ha' hb' hs.1 hs.2 true)
  refine (norm_pow_sub_pow_le hn1.le hn2.le N).trans ?_
  have hN : (0 : ℝ) < N + 1 := by positivity
  calc (N : ℝ) * ‖phase (markedOverlap x.1 x.2 s true) - phase (markedOverlap x'.1 x'.2 s true)‖
      ≤ N * (ε / (N + 1)) := mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg N)
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hN]
        linarith

theorem norm_markedOverlap_pow_le {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (σ : Bool) (N : ℕ) : ‖markedOverlap a b s σ ^ N‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_markedOverlap_le ha hb hs0 hs1 σ)

theorem norm_markedOverlap_pow_ge {a b s B : ℝ} (ha : 0 < a) (hb : 0 < b) (haB : a ≤ B)
    (hbB : b ≤ B) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (σ : Bool) (N : ℕ) :
    (identityCoeff B ^ 2 / 2 * (1 / 2 : ℝ) ^ (1 + 2 * B)) ^ N ≤ ‖markedOverlap a b s σ ^ N‖ := by
  rw [norm_pow]
  have h0 : 0 ≤ identityCoeff B ^ 2 / 2 * (1 / 2 : ℝ) ^ (1 + 2 * B) :=
    mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (Real.rpow_nonneg (by norm_num) _)
  exact pow_le_pow_left₀ h0
    ((re_markedOverlap_ge ha hb haB hbB hs0 hs1 σ).trans (Complex.re_le_norm _)) N

theorem exists_marker_choice {η : ℝ} (hη : 0 < η) {N : ℕ}
    (hN : ∀ a b : ℝ, η ≤ a → η ≤ b → Real.pi < N * arg (cubeRootOverlap a b))
    (f : ℝ × ℝ → ℂ) (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1) :
    ∃ s : ℝ × ℝ → ℝ, ∃ σ : ℝ × ℝ → Bool, ∀ g ∈ Set.Ici η ×ˢ Set.Ici η,
      s g ∈ Set.Icc (0 : ℝ) 1 ∧ phase (markedOverlap g.1 g.2 (s g) (σ g) ^ N) = f g := by
  have h : ∀ g : ℝ × ℝ, ∃ p : ℝ × Bool, g ∈ Set.Ici η ×ˢ Set.Ici η →
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ phase (markedOverlap g.1 g.2 p.1 p.2 ^ N) = f g := by
    intro g
    by_cases hg : g ∈ Set.Ici η ×ˢ Set.Ici η
    · obtain ⟨s, hs, σ, hsσ⟩ := exists_marker_phase (hη.trans_le hg.1) (hη.trans_le hg.2)
        (hN g.1 g.2 hg.1 hg.2) (f g) (hf1 g hg)
      refine ⟨(s, σ), fun _ => ⟨hs, ?_⟩⟩
      rw [phase, norm_pow]
      exact hsσ
    · exact ⟨(0, true), fun h => absurd h hg⟩
  choose p hp using h
  exact ⟨fun g => (p g).1, fun g => (p g).2, fun g hg => hp g hg⟩

theorem phase_branchSum_marker {η κ : ℝ} (hη : 0 < η) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hκ : ∀ x : ℝ × ℝ, η ≤ x.1 → η ≤ x.2 → κ ≤ (x.1 + x.2) / (1 + x.1 + x.2))
    (G : ℕ → Finset (ℝ × ℝ)) (hGη : ∀ L, ∀ g ∈ G L, η ≤ g.1 ∧ η ≤ g.2)
    (hGcard : ∀ L, ((G L).card : ℝ) ≤ L)
    (hGdense : ∀ B ε₀ : ℝ, 0 < ε₀ → ∃ L₁ : ℕ, ∀ L ≥ L₁, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∃ g ∈ G L, |x.1 - g.1| ≤ ε₀ ∧ |x.2 - g.2| ≤ ε₀)
    (N : ℕ) (s : ℝ × ℝ → ℝ) (σ : ℝ × ℝ → Bool)
    (hs : ∀ L, ∀ g ∈ G L, s g ∈ Set.Icc (0 : ℝ) 1)
    (f : ℝ × ℝ → ℂ) (hf : ContinuousOn f (Set.Ici η ×ˢ Set.Ici η))
    (hf1 : ∀ x ∈ Set.Ici η ×ˢ Set.Ici η, ‖f x‖ = 1)
    (hsf : ∀ L, ∀ g ∈ G L, phase (markedOverlap g.1 g.2 (s g) (σ g) ^ N) = f g)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKsub : K ⊆ Set.Ici η ×ˢ Set.Ici η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x ∈ K,
      branchSum κ L (G L) (fun g x => markedOverlap x.1 x.2 (s g) (σ g) ^ N) x ≠ 0 ∧
      ‖phase (branchSum κ L (G L) (fun g x => markedOverlap x.1 x.2 (s g) (σ g) ^ N) x) -
        f x‖ ≤ ε := by
  have hW1 : ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Ici η ×ˢ Set.Ici η,
      ‖markedOverlap x.1 x.2 (s g) (σ g) ^ N‖ ≤ 1 := fun L g hg x hx =>
    norm_markedOverlap_pow_le (hη.le.trans hx.1) (hη.le.trans hx.2) (hs L g hg).1
      (hs L g hg).2 _ N
  have hW2 : ∀ B, ∃ μ > 0, ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      μ ≤ ‖markedOverlap x.1 x.2 (s g) (σ g) ^ N‖ := fun B =>
    ⟨(identityCoeff B ^ 2 / 2 * (1 / 2 : ℝ) ^ (1 + 2 * B)) ^ N,
      pow_pos (mul_pos (div_pos (pow_pos (identityCoeff_pos B) 2) two_pos)
        (Real.rpow_pos_of_pos (by norm_num) _)) N,
      fun L g hg x hx => norm_markedOverlap_pow_ge (hη.trans_le hx.1.1) (hη.trans_le hx.2.1)
        hx.1.2 hx.2.2 (hs L g hg).1 (hs L g hg).2 _ N⟩
  have hW3 : ∀ B ε', 0 < ε' → ∃ ρ > 0, ∀ L, ∀ g ∈ G L, ∀ x ∈ Set.Icc η B ×ˢ Set.Icc η B,
      ∀ x' ∈ Set.Icc η B ×ˢ Set.Icc η B, |x.1 - x'.1| ≤ ρ → |x.2 - x'.2| ≤ ρ →
        ‖phase (markedOverlap x.1 x.2 (s g) (σ g) ^ N) -
          phase (markedOverlap x'.1 x'.2 (s g) (σ g) ^ N)‖ ≤ ε' := by
    intro B ε' hε'
    obtain ⟨ρ, hρ, hρc⟩ := exists_phase_markedOverlap_pow_close (B := B) hη N hε'
    exact ⟨ρ, hρ, fun L g hg x hx x' hx' h1 h2 => hρc (s g) (hs L g hg) (σ g) x hx x' hx' h1 h2⟩
  obtain ⟨L₀, hL₀⟩ := phase_branchSum_near hη hκ0 hκ1 hκ G hGη hGcard hGdense
    (fun _ g x => markedOverlap x.1 x.2 (s g) (σ g) ^ N) hW1 hW2 hW3 f hf hf1 hsf K hK hKsub
    (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  exact ⟨L₀, fun L hL x hx => ⟨(hL₀ L hL x hx).1, (hL₀ L hL x hx).2.trans (min_le_left _ _)⟩⟩

end B0122
