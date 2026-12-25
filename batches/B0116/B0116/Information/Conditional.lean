module

public import B0116.Information.Empirical
public import B0116.Information.Gap

@[expose] public section

namespace B0116

open Real Finset

noncomputable section

section Conditional

variable {A B : Type*} [Fintype A] [Fintype B]

def condEntropy (ν : A × B → ℝ) : ℝ := ∑ a, entropyGap univ fun b => ν (a, b)

def secondMarginal (ν : A × B → ℝ) (b : B) : ℝ := ∑ a, ν (a, b)

theorem condEntropy_eq (ν : A × B → ℝ) :
    condEntropy ν = ∑ r, negMulLog (ν r) - ∑ a, negMulLog (∑ b, ν (a, b)) := by
  unfold condEntropy entropyGap
  rw [sum_sub_distrib, Fintype.sum_prod_type]

theorem condEntropy_nonneg {ν : A × B → ℝ} (hν : ∀ r, 0 ≤ ν r) : 0 ≤ condEntropy ν :=
  sum_nonneg fun a _ => entropyGap_nonneg fun b _ => hν (a, b)

theorem condEntropy_le_entropy {ν : A × B → ℝ} (hν : ∀ r, 0 ≤ ν r) (h1 : ∑ r, ν r ≤ 1) :
    condEntropy ν ≤ ∑ b, negMulLog (secondMarginal ν b) := by
  have hsup : ∀ s : Finset A, ∑ a ∈ s, entropyGap univ (fun b => ν (a, b)) ≤
      entropyGap univ fun b => ∑ a ∈ s, ν (a, b) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [entropyGap]
    | cons a s ha ih =>
      rw [sum_cons]
      have h := entropyGap_add_ge (T := univ) (u := fun b => ν (a, b))
        (v := fun b => ∑ a ∈ s, ν (a, b)) (fun b _ => hν (a, b))
        fun b _ => sum_nonneg fun a _ => hν (a, b)
      have e : (fun b => ν (a, b) + ∑ a ∈ s, ν (a, b)) = fun b => ∑ x ∈ cons a s ha, ν (x, b) := by
        funext b
        rw [sum_cons]
      rw [e] at h
      linarith
  have h := hsup univ
  unfold condEntropy
  refine h.trans ?_
  unfold entropyGap secondMarginal
  have ht0 : 0 ≤ ∑ b, ∑ a, ν (a, b) := sum_nonneg fun b _ => sum_nonneg fun a _ => hν (a, b)
  have ht1 : ∑ b, ∑ a, ν (a, b) ≤ 1 := by
    rw [sum_comm, ← Fintype.sum_prod_type']
    exact h1
  linarith [negMulLog_nonneg ht0 ht1]

def NonnegFunctions (α : Type*) : Set (α → ℝ) := {ν | ∀ r, 0 ≤ ν r}

theorem convex_nonnegFunctions (α : Type*) : Convex ℝ (NonnegFunctions α) := by
  intro x hx y hy a b ha hb _ r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx r)) (mul_nonneg hb (hy r))

theorem concaveOn_condEntropy : ConcaveOn ℝ (NonnegFunctions (A × B)) condEntropy := by
  refine ⟨convex_nonnegFunctions _, fun x hx y hy a b ha hb _ => ?_⟩
  simp only [smul_eq_mul]
  unfold condEntropy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  exact entropyGap_combo_ge (T := univ) (fun r _ => hx (c, r)) (fun r _ => hy (c, r)) ha hb

theorem sum_mul_condEntropy_le {ι : Type*} (t : Finset ι) (w : ι → ℝ) (e : ι → A × B → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (he : ∀ i ∈ t, ∀ r, 0 ≤ e i r) :
    ∑ i ∈ t, w i * condEntropy (e i) ≤ condEntropy fun r => ∑ i ∈ t, w i * e i r := by
  have h := concaveOn_condEntropy.le_map_sum hw hw1 he
  simp only [smul_eq_mul] at h
  convert h using 2
  funext r
  simp [Finset.sum_apply]

theorem condEntropy_eq_zero_of_graph {ν : A × B → ℝ} (f : A → B)
    (hν : ∀ a b, b ≠ f a → ν (a, b) = 0) :
    condEntropy ν = 0 := by
  unfold condEntropy entropyGap
  refine sum_eq_zero fun a _ => ?_
  classical
  rw [sum_eq_single (f a) (fun b _ hb => by simp only [hν a b hb, negMulLog_zero]) (by simp),
    sum_eq_single (f a) (fun b _ hb => hν a b hb) (by simp), sub_self]

end Conditional

section Words

variable {R : Type*} [Fintype R] [DecidableEq R] {N : ℕ}

def empiricalLaw (z : Fin N → R) (r : R) : ℝ := freq (· = r) z

omit [Fintype R] in
theorem empiricalLaw_nonneg (z : Fin N → R) (r : R) : 0 ≤ empiricalLaw z r := freq_nonneg _ z

theorem sum_empiricalLaw_filter (z : Fin N → R) (P : R → Prop) [DecidablePred P] :
    ∑ r ∈ univ.filter P, empiricalLaw z r = freq P z := by
  simp only [empiricalLaw, freq_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div]
  congr 1
  rw [sum_ite_eq]
  simp

theorem sum_empiricalLaw (z : Fin N → R) (hN : 0 < N) : ∑ r, empiricalLaw z r = 1 := by
  have h := sum_empiricalLaw_filter z fun _ => True
  rw [filter_true_of_mem fun _ _ => trivial] at h
  rw [h, freq]
  simp only [filter_true_of_mem fun _ _ => trivial, card_univ, Fintype.card_fin]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem sum_weight_empiricalLaw (w : R → ℝ) (hw : ∑ a, w a = 1) (hN : 0 < N) (r : R) :
    ∑ z : Fin N → R, (∏ i, w (z i)) * empiricalLaw z r = w r := by
  simp only [empiricalLaw]
  rw [sum_weight_freq w hw hN]
  simp

omit [Fintype R] in
theorem empiricalLaw_eq_zero_of_weight {w : R → ℝ} {z : Fin N → R} (hz : ∏ i, w (z i) ≠ 0)
    {r : R} (hr : w r = 0) : empiricalLaw z r = 0 := by
  simp only [empiricalLaw, freq_eq_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi : z i ≠ r := fun h => hz (prod_eq_zero (mem_univ i) (by rw [h, hr]))
  rw [ite_eq_right hi, zero_div]

end Words

end

end B0116
