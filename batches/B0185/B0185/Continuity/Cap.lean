module

public import B0184.Continuity.Quantization
public import B0184.Finite.Chain
public import B0184.Alphabet.Extension
public import B0185.Statements.Main

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical

variable {Ω A B U : Type} [Fintype Ω] [Fintype A] {μ : Ω → ℝ}

variable [Fintype B] {P : Table A B} {τ : ℝ}

theorem cost_quantized (hμ : IsLaw μ) (X : Ω → A) (Y : Ω → B) (C D : Ω → ℕ)
    (ht : 0 < τ) :
    costTOf μ X Y (quantized μ (fun i => (X i, Y i)) C τ)
      (quantized μ (fun i => (X i, Y i)) D τ) ≤
      costTOf μ X Y C D + 2 * entropyModulus (Fintype.card (A × B)) τ := by
  let Z := fun i => (X i, Y i)
  have he : ∀ F : Ω → ℕ, condMutualInfo μ X Y (quantized μ Z F τ) ≤
      condMutualInfo μ X Y F + entropyModulus (Fintype.card (A × B)) τ := by
    intro F
    have hh := condInfo_loss_le hμ X Y (quantized_isFnOf Z F τ)
    exact hh.trans (add_le_add_right (sub_le_iff_le_add'.mpr (quantized_loss hμ Z F ht)) _)
  have hh := mutualInfo_process hμ (quantized_isFnOf Z C τ) (quantized_isFnOf Z D τ)
  unfold Z at he hh
  unfold costTOf
  linarith [he C, he D]

theorem finite_cap (hP : IsLaw P) (ht : 0 < τ) {c : ℝ} (hc : 2 < c) :
    ∃ r : Extension P,
      r.cardC ≤ (1 + ⌈(cellCount P : ℝ) / τ⌉₊) ^ cellCount P ∧
      r.cardD ≤ (1 + ⌈(cellCount P : ℝ) / τ⌉₊) ^ cellCount P ∧
      r.costT ≤ T P + c * entropyModulus (cellCount P) τ := by
  have hh := entropyModulus_nonneg (cellCount P) ht.le
  let N := (1 + ⌈(cellCount P : ℝ) / τ⌉₊) ^ cellCount P
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by unfold N; positivity)
  by_cases hd : cellCount P ≤ 1
  · have hs : Subsingleton (A × B) := Fintype.card_le_one_iff_subsingleton.mp hd
    let r := Extension.base P hP
    have he : r.costT = 0 := by
      unfold r
      rw [Extension.base, Extension.ofRecords_costT]
      simp [costTOf, mutualInfo, condMutualInfo, entropy_subsingleton hP]
    have hc := Alphabet.card_record P (fun _ => ())
    rw [Fintype.card_unit] at hc
    exact ⟨r, hc.trans hn, hc.trans hn, by
      rw [he]
      exact add_nonneg (T_nonneg P) (mul_nonneg (by linarith) hh)⟩
  have hp : 0 < entropyModulus (cellCount P) τ := by
    have h := threshold_mem (not_le.mp hd)
    have h2 : (2 : ℝ) ≤ cellCount P := by exact_mod_cast (by omega : 2 ≤ cellCount P)
    rw [entropyModulus, ite_eq_right hd]
    exact add_pos_of_pos_of_nonneg
      (Real.binEntropy_pos (lt_min ht h.1) ((min_le_right _ _).trans_lt h.2))
      (mul_nonneg (lt_min ht h.1).le (Real.log_nonneg (by linarith)))
  have := nonempty_extension hP
  obtain ⟨r, hr⟩ := exists_costT_lt (P := P) (mul_pos (sub_pos.mpr hc) hp)
  let C := quantized r.μ (fun i => (r.X i, r.Y i)) r.C τ
  let D := quantized r.μ (fun i => (r.X i, r.Y i)) r.D τ
  let s := Extension.ofRecords P _ r.isLaw r.X r.Y C D r.marginal
  have hc : Fintype.card (A × B → Fin (levels (Fintype.card (A × B)) τ)) = N := by
    rw [Fintype.card_fun, Fintype.card_fin]
    rfl
  refine ⟨s, (Alphabet.card_record r.μ C).trans hc.le,
    (Alphabet.card_record r.μ D).trans hc.le, ?_⟩
  unfold s
  rw [Extension.ofRecords_costT]
  have hu := cost_quantized r.isLaw r.X r.Y r.C r.D ht
  change costTOf r.μ r.X r.Y C D ≤ r.costT + 2 * entropyModulus (cellCount P) τ at hu
  linarith

end B0185
