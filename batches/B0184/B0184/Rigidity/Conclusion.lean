module

public import B0184.Rigidity.Theorem

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem connected_rigidity (hP : IsLaw P) (hc : ConnectedSupport P)
    (hEq : E P + Tinf P = M P) : T P = 0 := by
  obtain ⟨V, hV, K, κ, h⟩ := exists_fullChannel hP hc
  obtain ⟨z₀, hz₀⟩ := exists_pos_of_isLaw hP
  obtain ⟨w₀, -⟩ := exists_pos_of_isLaw (h.channel z₀)
  have hcw := isLaw_channelWeight hP h.channel
  obtain ⟨L, hLdef⟩ : ∃ L, L = labelVector K (rowChannel P K) (columnChannel P K) := ⟨_, rfl⟩
  have hs₀ : 0 < min 1 (κ / 2) := lt_min one_pos (half_pos h.pos)
  have hconst : ∀ z z', 0 < P z → 0 < P z' → L z = L z' := by
    intro z₁ z₂ h₁ h₂
    by_contra hL
    have hmem : ∀ p : (A × B) × (A × B),
        p ∈ univ.filter (fun p : (A × B) × (A × B) => 0 < P p.1 ∧ 0 < P p.2 ∧ L p.1 ≠ L p.2) ↔
          0 < P p.1 ∧ 0 < P p.2 ∧ L p.1 ≠ L p.2 := fun p => by
      simp only [mem_filter, mem_univ, true_and]
    obtain ⟨p, hp, hmin⟩ := exists_min_image
      (univ.filter fun p : (A × B) × (A × B) => 0 < P p.1 ∧ 0 < P p.2 ∧ L p.1 ≠ L p.2)
      (fun p => ∑ w, |L p.1 w - L p.2 w|) ⟨(z₁, z₂), (hmem (z₁, z₂)).mpr ⟨h₁, h₂, hL⟩⟩
    obtain ⟨sep, hsepdef⟩ : ∃ sep, sep = ∑ w, |L p.1 w - L p.2 w| := ⟨_, rfl⟩
    have hsep : ∀ z z', 0 < P z → 0 < P z' → L z ≠ L z' → sep ≤ ∑ w, |L z w - L z' w| := by
      intro z z' hz hz' hzz
      rw [hsepdef]
      exact hmin (z, z') ((hmem (z, z')).mpr ⟨hz, hz', hzz⟩)
    have hsep0 : 0 < sep := by
      obtain ⟨-, -, hpL⟩ := (hmem p).mp hp
      obtain ⟨w, hw⟩ := Function.ne_iff.mp hpL
      rw [hsepdef]
      exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hw))
        (single_le_sum (f := fun w => |L p.1 w - L p.2 w|) (fun w _ => abs_nonneg _)
          (mem_univ w))
    subst hLdef
    have hb : ∀ s, 0 < s → s ≤ min 1 (κ / 2) →
        condEntropy (channelWeight P K)
          (fun p => label (labelVector K (rowChannel P K) (columnChannel P K)) z₀ p.1)
          (fun p => p.2) ≤
        2 * entropyModulus (Fintype.card (A × B)) (2 / sep * errorRate P κ s) +
          s ^ 2 * residualConstant P := by
      intro s hs hsle
      obtain ⟨m, r, hg⟩ := exists_block hP h hEq (pow_pos hs 4)
      exact label_estimate r hP h (z₀, w₀) hs (hsle.trans (min_le_left _ _))
        (hsle.trans (min_le_right _ _)) hg z₀ hsep0 hsep
    have hcont : Continuous fun s => 2 * entropyModulus (Fintype.card (A × B))
        (2 / sep * errorRate P κ s) + s ^ 2 * residualConstant P := by
      have h0 : Continuous fun s => 2 / sep * errorRate P κ s :=
        continuous_const.mul (continuous_errorRate P κ)
      have h1 := (continuous_entropyModulus (Fintype.card (A × B))).comp h0
      exact (continuous_const.mul h1).add ((continuous_pow 2).mul continuous_const)
    have hzero := nonpos_of_forall_small hcont.continuousAt
      (by simp [errorRate_zero, entropyModulus_zero]) hs₀ hb
    have heq := le_antisymm hzero (condEntropy_nonneg hcw _ _)
    have hpos1 : 0 < channelWeight P K (z₁, w₀) :=
      mul_pos h₁ (lt_of_lt_of_le h.pos (h.lower z₁ w₀ h₁))
    have hpos2 : 0 < channelWeight P K (z₂, w₀) :=
      mul_pos h₂ (lt_of_lt_of_le h.pos (h.lower z₂ w₀ h₂))
    have hlab := isFnOf_of_condEntropy_eq_zero hcw _ (fun p => p.2) heq hpos1 hpos2 rfl
    exact hL ((label_eq_iff _ z₀ z₁ z₂).mp hlab)
  subst hLdef
  have hbI : ∀ s, 0 < s → s ≤ min 1 (κ / 2) →
      mutualInfo (channelWeight P K) (fun p => p.2) (fun p => p.1) ≤
        2 * entropyModulus (Fintype.card V) (errorRate P κ s) +
          2 * (s ^ 2 * residualConstant P) := by
    intro s hs hsle
    obtain ⟨m, r, hg⟩ := exists_block hP h hEq (pow_pos hs 4)
    exact info_estimate r hP h (z₀, w₀) hs (hsle.trans (min_le_left _ _))
      (hsle.trans (min_le_right _ _)) hg fun z hz => hconst z z₀ hz hz₀
  have hcontI : Continuous fun s => 2 * entropyModulus (Fintype.card V) (errorRate P κ s) +
      2 * (s ^ 2 * residualConstant P) := by
    have h1 := (continuous_entropyModulus (Fintype.card V)).comp (continuous_errorRate P κ)
    exact (continuous_const.mul h1).add
      (continuous_const.mul ((continuous_pow 2).mul continuous_const))
  have hI0 := le_antisymm (nonpos_of_forall_small hcontI.continuousAt
    (by simp [errorRate_zero, entropyModulus_zero]) hs₀ hbI) (mutualInfo_nonneg hcw _ _)
  have hI' : mutualInfo (channelWeight P K) (fun p => p.2) (fun p => (p.1.1, p.1.2)) = 0 := hI0
  have hE := costEOf_of_indep hcw (fun p => p.1.1) (fun p => p.1.2) (fun p => p.2) hI'
  rw [h.optimal] at hE
  have hM : mutualInfo (channelWeight P K) (fun p => p.1.1) (fun p => p.1.2) = M P := by
    unfold mutualInfo M mutualInfo
    rw [ChannelData.entropy_eq_of_source hP h.channel Prod.fst,
      ChannelData.entropy_eq_of_source hP h.channel Prod.snd,
      ChannelData.entropy_eq_of_source hP h.channel (fun z => (z.1, z.2))]
  have hT0 : Tinf P = 0 := by linarith
  exact (Tinf_eq_zero_iff hP).mp hT0

end B0184
