module

public import B0184.Extraction.Round

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Extraction

theorem sum_uniform_mul {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (n : ℕ) (g : Fin n × Ω → ℝ) :
    ∑ p, μ p.2 / n * g p = (∑ j, ∑ i, μ i * g (j, i)) / n := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem isLaw_uniform_mul {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) {n : ℕ}
    (hn : 0 < n) : IsLaw (fun p : Fin n × Ω => μ p.2 / n) := by
  refine ⟨fun p => div_nonneg (hμ.1 _) (Nat.cast_nonneg _), ?_⟩
  have h := sum_uniform_mul μ n (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  show ∑ p : Fin n × Ω, μ p.2 / n = 1
  rw [h, hμ.2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_pos.mpr hn).ne'

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B} {n : ℕ}
variable (r : Extension (power P n))

theorem round_exists (hP : IsLaw P) {η τ : ℝ} (hη : 0 < η) (hτ : 0 < τ) (R : r.Ω → ℕ) :
    ∃ R₂ : r.Ω → ℕ,
      (∀ u : ℝ, entropy r.μ R ≤ u → r.costT ≤ u →
        entropy r.μ R₂ ≤ roundFactor (Fintype.card (A × B)) η τ * u) ∧
      (n : ℝ) * T P ≤ n * (2 * η + 4 * entropyModulus (Fintype.card (A × B)) τ) +
        (entropyLoss r R - entropyLoss r R₂) +
        6 * ∑ j, ∑ i, r.μ i * entropyModulus (Fintype.card (A × B))
          (tv (posterior r.μ (coord r j) R₂ i) P) := by
  obtain ⟨S, hS, hSc⟩ := reveal r hη R
  obtain ⟨T, hT, hTc⟩ := bins r τ hη (setRecord R (coord r) S)
  refine ⟨setRecord (setRecord R (coord r) S) (binC r τ (setRecord R (coord r) S)) T,
    fun u hu hb => ?_, round_cost r τ hP hτ R _ _ (setRecord_isFnOf R (coord r) S)
      (setRecord_isFnOf _ _ T) hS hT⟩
  have hR₂ := entropy_setRecord r.isLaw (setRecord R (coord r) S)
    (binC r τ (setRecord R (coord r) S)) T
  have hc : Fintype.card (A × B → Fin (levels (Fintype.card (A × B)) τ)) =
      (1 + ⌈(Fintype.card (A × B) : ℝ) / τ⌉₊) ^ Fintype.card (A × B) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    rfl
  rw [hc] at hR₂
  exact round_bound r τ hη R _ _ hu hb (hSc.trans (blockInformation_start r R))
    (entropy_setRecord r.isLaw R (coord r) S) (hTc.trans (bins_start r τ _)) hR₂

end Extraction

open Extraction in
theorem single_copy_estimate : Statements.SingleCopyEstimate := by
  intro A B _ _ P hP n hn r η τ hη hτ s hs
  unfold cellCount
  choose step hstep using fun R : r.Ω → ℕ => round_exists r hP hη hτ R
  have hb := r.costT_nonneg
  have hL0 : 0 ≤ log (Fintype.card (A × B) : ℝ) := Real.log_natCast_nonneg _
  have hK1 : 1 ≤ roundFactor (Fintype.card (A × B)) η τ := by
    unfold roundFactor
    have h1 : 0 ≤ 3 * log (Fintype.card (A × B) : ℝ) / η :=
      div_nonneg (mul_nonneg (by norm_num) hL0) hη.le
    have h2 : 0 ≤ log (((1 + ⌈(Fintype.card (A × B) : ℝ) / τ⌉₊) ^
        Fintype.card (A × B) : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have h3 : 0 ≤ (1 + (1 + 3 * log (Fintype.card (A × B) : ℝ) / η)) *
        log (((1 + ⌈(Fintype.card (A × B) : ℝ) / τ⌉₊) ^ Fintype.card (A × B) : ℕ) : ℝ) / η :=
      div_nonneg (mul_nonneg (by linarith) h2) hη.le
    linarith
  let seq : ℕ → r.Ω → ℕ := fun k => step^[k] (fun _ => 0)
  have hseq : ∀ k, seq (k + 1) = step (seq k) := fun k =>
    Function.iterate_succ_apply' step k _
  have hbud : ∀ k, entropy r.μ (seq k) ≤
      roundFactor (Fintype.card (A × B)) η τ ^ k * r.costT := by
    intro k
    induction k with
    | zero =>
      have h0 : entropy r.μ (seq 0) = 0 := entropy_const r.isLaw 0
      rw [h0, pow_zero, one_mul]
      exact hb
    | succ k ih =>
      rw [hseq, pow_succ]
      have h := (hstep (seq k)).1 _ ih (le_mul_of_one_le_left hb (one_le_pow₀ hK1))
      calc _ ≤ _ := h
        _ = _ := by ring
  have hs0 : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  obtain ⟨k, hk, hδ⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hs.ne')
    (f := fun k => entropyLoss r (seq k) - entropyLoss r (seq (k + 1)))
    (g := fun _ => 2 * n * log (Fintype.card (A × B) : ℝ) / s) (by
      show ∑ i ∈ range s, (entropyLoss r (seq i) - entropyLoss r (seq (i + 1))) ≤
        ∑ i ∈ range s, 2 * n * log (Fintype.card (A × B) : ℝ) / s
      rw [sum_range_sub' (fun k => entropyLoss r (seq k)), sum_const, card_range, nsmul_eq_mul,
        ← mul_div_assoc, mul_div_cancel_left₀ _ hs0]
      linarith [entropyLoss_le r (seq 0), entropyLoss_nonneg r (seq s)])
  have hk' : k + 1 ≤ s := mem_range.mp hk
  have hR := (hstep (seq k)).2
  rw [← hseq k] at hR
  have hH : entropy r.μ (seq (k + 1)) ≤
      roundFactor (Fintype.card (A × B)) η τ ^ s * r.costT :=
    (hbud (k + 1)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hk') hb)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw := isLaw_uniform_mul r.isLaw hn
  have hsq : ∀ j, 2 * ∑ i, r.μ i * tv (posterior r.μ (coord r j) (seq (k + 1)) i) P ^ 2 ≤
      mutualInfo r.μ (coord r j) (seq (k + 1)) := by
    intro j
    have h := posterior_tv r.isLaw (coord r j) (seq (k + 1))
    rw [coord_law r hP j] at h
    exact h
  have hx2 : ∑ p : Fin n × r.Ω, r.μ p.2 / n *
      tv (posterior r.μ (coord r p.1) (seq (k + 1)) p.2) P ^ 2 ≤
      roundFactor (Fintype.card (A × B)) η τ ^ s * r.costT / (2 * n) := by
    rw [sum_uniform_mul r.μ n, div_le_div_iff₀ hn0 (by positivity)]
    have h1 := sum_le_sum (s := univ) fun j _ => hsq j
    have h2 := sum_info r hP (seq (k + 1))
    rw [← mul_sum] at h1
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans (h2.trans hH)) hn0.le]
  have hx1 : ∑ p : Fin n × r.Ω, r.μ p.2 / n *
      tv (posterior r.μ (coord r p.1) (seq (k + 1)) p.2) P ≤
      √(roundFactor (Fintype.card (A × B)) η τ ^ s * r.costT / (2 * n)) :=
    (le_abs_self _).trans (Real.abs_le_sqrt ((weighted_square hw _).trans hx2))
  have hf := entropyModulus_average hw (Fintype.card (A × B)) (fun p => tv_nonneg _ _) hx1
  rw [sum_uniform_mul r.μ n] at hf
  have hf2 : (∑ j, ∑ i, r.μ i * entropyModulus (Fintype.card (A × B))
      (tv (posterior r.μ (coord r j) (seq (k + 1)) i) P)) ≤
      n * entropyModulus (Fintype.card (A × B))
        (√(roundFactor (Fintype.card (A × B)) η τ ^ s * r.costT / (2 * n))) := by
    rw [div_le_iff₀ hn0] at hf
    linarith
  have key : (n : ℝ) * T P ≤ n * (2 * η + 4 * entropyModulus (Fintype.card (A × B)) τ +
      2 * log (Fintype.card (A × B) : ℝ) / s + 6 * entropyModulus (Fintype.card (A × B))
        (√(roundFactor (Fintype.card (A × B)) η τ ^ s * r.costT / (2 * n)))) := by
    have e : (2 * n * log (Fintype.card (A × B) : ℝ) / s : ℝ) =
        n * (2 * log (Fintype.card (A × B) : ℝ) / s) := by ring
    nlinarith
  exact le_of_mul_le_mul_left key hn0

end B0184
