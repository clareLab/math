module

public import B0059.Basic.ColumnMonomial
public import B0059.Basic.Resource
public import B0059.ControlledPhase.Chars
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

def aliceRound1 (r : ZMod 4) : ColumnMonomial (Fin 4 × ZMod 4) (Fin 4 × ZMod 4) :=
  ⟨fun ξ => (ξ.1, 0), fun ξ => if ξ.2 - toZ4 ξ.1 = r then 1 else 0⟩

def bobRound2 (r s : ZMod 4) : ColumnMonomial (Target × ZMod 4) (Target × ZMod 4) :=
  ⟨fun ξ => (ξ.1, 0), fun ξ => phase ξ.1 (ofZ4 (ξ.2 - r)) * fourierAmp s (ξ.2 - r)⟩

def aliceRound3 (s : ZMod 4) : ColumnMonomial (Fin 4 × ZMod 4) (Fin 4 × ZMod 4) :=
  ⟨id, fun ξ => ZMod.stdAddChar (s * toZ4 ξ.1)⟩

theorem aliceRound1_complete : ∑ r, (aliceRound1 r).matᴴ * (aliceRound1 r).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (aliceRound1 0).tgt (fun _ => rfl) ?_
  rintro ⟨j, t⟩ ⟨j', t'⟩ h
  have hj : j = j' := congrArg Prod.fst h
  subst hj
  simp only [aliceRound1]
  rw [Finset.sum_eq_single (t - toZ4 j)]
  · by_cases ht : t = t'
    · subst ht
      simp
    · have ht' : ¬(t' - toZ4 j = t - toZ4 j) := fun h' => ht (sub_left_injective h').symm
      rw [ite_eq_right ht', mul_zero, ite_eq_right]
      intro h'
      exact ht (congrArg Prod.snd h')
  · intro b _ hb
    rw [ite_eq_right (Ne.symm hb), star_zero, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

theorem bobRound2_complete (r : ZMod 4) : ∑ s, (bobRound2 r s).matᴴ * (bobRound2 r s).mat = 1 := by
  refine ColumnMonomial.complete_of_tgt _ (bobRound2 r 0).tgt (fun _ => rfl) ?_
  rintro ⟨w, t⟩ ⟨w', t'⟩ h
  have hw : w = w' := congrArg Prod.fst h
  subst hw
  simp only [bobRound2]
  have e : ∀ s, star (phase w (ofZ4 (t - r)) * fourierAmp s (t - r)) *
      (phase w (ofZ4 (t' - r)) * fourierAmp s (t' - r)) =
        star (phase w (ofZ4 (t - r))) * phase w (ofZ4 (t' - r)) *
          (star (fourierAmp s (t - r)) * fourierAmp s (t' - r)) := by
    intro s
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, fourier_complete]
  by_cases ht : t = t'
  · subst ht
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, star_phase_mul_self]
  · rw [ite_eq_right (fun h' => ht (sub_left_injective h')), mul_zero, ite_eq_right]
    intro h'
    exact ht (congrArg Prod.snd h')

theorem aliceRound3_unitary (s : ZMod 4) : (aliceRound3 s).matᴴ * (aliceRound3 s).mat = 1 :=
  ColumnMonomial.unitary_of _ Function.injective_id fun _ => norm_stdAddChar _

theorem phase_outcome (ρ : ZMod 4 × ZMod 4) (j : Fin 4) (w : Target) (ξA : Fin 4 × ZMod 4)
    (ξB : Target × ZMod 4) :
    (Real.sqrt (Fintype.card (ZMod 4)) : ℂ)⁻¹ *
        ∑ u : ZMod 4, ((aliceRound3 ρ.2).comp (aliceRound1 ρ.1)).mat ξA (j, u) *
          (bobRound2 ρ.1 ρ.2).mat ξB (w, u) =
      (1 / 4 : ℂ) * controlledPhase (ξA.1, ξB.1) (j, w) *
        (if ξA.2 = 0 ∧ ξB.2 = 0 then 1 else 0) := by
  have hs : (Real.sqrt (Fintype.card (ZMod 4)) : ℂ)⁻¹ = 1 / 2 := by
    rw [ZMod.card, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hA : ∀ u, ((aliceRound3 ρ.2).comp (aliceRound1 ρ.1)).mat ξA (j, u) =
      if (j, (0 : ZMod 4)) = ξA then
        ZMod.stdAddChar (ρ.2 * toZ4 j) * (if u - toZ4 j = ρ.1 then 1 else 0) else 0 :=
    fun _ => rfl
  have hB : ∀ u, (bobRound2 ρ.1 ρ.2).mat ξB (w, u) =
      if (w, (0 : ZMod 4)) = ξB then phase w (ofZ4 (u - ρ.1)) * fourierAmp ρ.2 (u - ρ.1)
        else 0 :=
    fun _ => rfl
  simp only [hA, hB]
  rw [hs, Finset.sum_eq_single (ρ.1 + toZ4 j)]
  · rw [ite_eq_left (show ρ.1 + toZ4 j - toZ4 j = ρ.1 by ring), mul_one,
      show ρ.1 + toZ4 j - ρ.1 = toZ4 j by ring]
    by_cases h : ξA = (j, 0) ∧ ξB = (w, 0)
    · obtain ⟨rfl, rfl⟩ := h
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one,
        controlledPhase_apply, ite_eq_left rfl]
      show (1 / 2 : ℂ) * (ZMod.stdAddChar (ρ.2 * toZ4 j) * (phase w j * fourierAmp ρ.2 (toZ4 j))) =
        1 / 4 * phase w j
      have h3 := stdAddChar_neg_mul (ρ.2 * toZ4 j)
      rw [fourierAmp]
      push_cast
      linear_combination (1 / 4 * phase w j) * h3
    · have hL : (if (j, (0 : ZMod 4)) = ξA then ZMod.stdAddChar (ρ.2 * toZ4 j) else 0) *
          (if (w, (0 : ZMod 4)) = ξB then phase w (ofZ4 (toZ4 j)) * fourierAmp ρ.2 (toZ4 j)
            else 0) = 0 := by
        by_cases h1 : (j, (0 : ZMod 4)) = ξA
        · rw [ite_eq_right (show ¬((w, (0 : ZMod 4)) = ξB) from
            fun h2 => h ⟨h1.symm, h2.symm⟩), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      have hR : controlledPhase (ξA.1, ξB.1) (j, w) *
          (if ξA.2 = 0 ∧ ξB.2 = 0 then 1 else 0) = 0 := by
        by_cases h3 : ξA.2 = 0 ∧ ξB.2 = 0
        · rw [ite_eq_left h3, mul_one, controlledPhase_apply, ite_eq_right]
          intro h4
          injection h4 with h5 h6
          exact h ⟨Prod.ext h5 h3.1, Prod.ext h6 h3.2⟩
        · rw [ite_eq_right h3, mul_zero]
      rw [hL, mul_zero, mul_assoc, hR, mul_zero]
  · intro u _ hu
    rw [ite_eq_right (show ¬(u - toZ4 j = ρ.1) from fun h' => hu (by rw [← h']; ring)),
      mul_zero, ite_self, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem phase_upper : ∃ (m : ℕ) (c : Fin m → ℝ) (Λ : Fin m → Op (Fin 4 × Target)),
    (∀ t, IsLOCCChannel (Λ t)) ∧
    (∀ X, controlledPhase * X * controlledPhaseᴴ = ∑ t, (c t : ℂ) • Λ t X) ∧
    ∑ t, |c t| = 7 := by
  obtain ⟨Λ, hΛ, hK⟩ := isLOCC_threeRound (fun r => (aliceRound1 r).mat)
    (fun r s => (bobRound2 r s).mat) (fun s => (aliceRound3 s).mat) aliceRound1_complete
    bobRound2_complete aliceRound3_unitary
  have hK' : ∀ X, Λ X = ∑ ρ : ZMod 4 × ZMod 4,
      Ad (((aliceRound3 ρ.2).comp (aliceRound1 ρ.1)).mat ⊗ₖ (bobRound2 ρ.1 ρ.2).mat) X := by
    intro X
    rw [hK]
    simp only [ColumnMonomial.mat_comp]
  have hc : ∑ _ρ : ZMod 4 × ZMod 4, ‖(1 / 4 : ℂ)‖ ^ 2 = 1 := by
    have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
      rw [norm_div, norm_one, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [h4, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    norm_num
  obtain ⟨m, c, Λ', hΛ', hdec, hsum⟩ := resource_decomposition Λ hΛ
    (fun ρ : ZMod 4 × ZMod 4 => ((aliceRound3 ρ.2).comp (aliceRound1 ρ.1)).mat)
    (fun ρ => (bobRound2 ρ.1 ρ.2).mat)
    hK' id id Function.injective_id Function.injective_id 0 0 controlledPhase
    (fun _ => 1 / 4) hc (fun ρ x y ξA ξB => phase_outcome ρ x y ξA ξB)
  refine ⟨m, c, Λ', hΛ', hdec, ?_⟩
  rw [hsum, ZMod.card]
  norm_num

end

end B0059
