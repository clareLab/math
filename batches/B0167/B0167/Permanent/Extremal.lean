module

public import B0167.Permanent.Path
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

namespace B0167

open Finset Real Filter Topology

noncomputable section

variable {n : ℕ}

def extremalTerm (A X : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  permanentLaw A σ * ∏ i, X i (σ i) ^ (1 / C)

theorem extremalValue_eq_sum (A X : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) :
    extremalValue A X C = ∑ σ, extremalTerm A X C σ := rfl

theorem isRowFeasible_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) :
    IsRowFeasible A (fun _ _ => 1) := by
  refine ⟨fun _ _ => zero_le_one, fun i => ?_⟩
  simp only [mul_one]
  rw [sum_rowMarginal]
  exact (isLaw_permanentLaw hA).2

theorem extremalValue_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) (C : ℝ) :
    extremalValue A (fun _ _ => 1) C = 1 := by
  unfold extremalValue
  simp only [one_rpow, Finset.prod_const_one, mul_one]
  exact (isLaw_permanentLaw hA).2

theorem extremalTerm_nonneg {A X : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    (hX : ∀ i j, 0 ≤ X i j) (C : ℝ) (σ : Equiv.Perm (Fin n)) : 0 ≤ extremalTerm A X C σ :=
  mul_nonneg (permanentLaw_pos hA σ).le
    (Finset.prod_nonneg fun i _ => rpow_nonneg (hX i (σ i)) _)

theorem exists_isMax_extremalValue {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {C : ℝ} (hC : 0 < C) : ∃ X : Fin n → Fin n → ℝ, IsRowFeasible A X ∧
      ∀ Y : Fin n → Fin n → ℝ, IsRowFeasible A Y → extremalValue A Y C ≤ extremalValue A X C := by
  set m := rowMarginal (permanentLaw A) with hm
  have hmpos : ∀ i j, 0 < m i j := rowMarginal_permanentLaw_pos hA
  have hcl : IsClosed {X : Fin n → Fin n → ℝ | IsRowFeasible A X} := by
    have e : {X : Fin n → Fin n → ℝ | IsRowFeasible A X} =
        {X | 0 ≤ X} ∩ {X | (fun i => ∑ j, m i j * X i j) = fun _ => (1 : ℝ)} := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, IsRowFeasible, Pi.le_def, Pi.zero_apply,
        funext_iff, hm]
    rw [e]
    exact (isClosed_le continuous_const continuous_id).inter (isClosed_eq
      (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (continuous_apply i))) continuous_const)
  have hsub : {X : Fin n → Fin n → ℝ | IsRowFeasible A X} ⊆
      Set.pi Set.univ fun i => Set.pi Set.univ fun j => Set.Icc 0 (1 / m i j) := by
    intro X hX
    rw [Set.mem_univ_pi]
    intro i
    rw [Set.mem_univ_pi]
    intro j
    refine ⟨hX.1 i j, ?_⟩
    rw [le_div_iff₀ (hmpos i j)]
    have h := Finset.single_le_sum (f := fun l => m i l * X i l)
      (fun l _ => mul_nonneg (hmpos i l).le (hX.1 i l)) (mem_univ j)
    have h2 := hX.2 i
    simp only [hm] at h h2 ⊢
    linarith
  have hcpt : IsCompact {X : Fin n → Fin n → ℝ | IsRowFeasible A X} :=
    (isCompact_univ_pi fun i => isCompact_univ_pi fun j => isCompact_Icc).of_isClosed_subset
      hcl hsub
  have hcont : Continuous fun X : Fin n → Fin n → ℝ => extremalValue A X C := by
    unfold extremalValue
    exact continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => (Real.continuous_rpow_const (one_div_pos.2 hC).le).comp
        ((continuous_apply (σ i)).comp (continuous_apply i)))
  obtain ⟨X, hX, hmax⟩ := hcpt.exists_isMaxOn ⟨fun _ _ => 1, isRowFeasible_one hA⟩
    hcont.continuousOn
  exact ⟨X, hX, fun Y hY => isMaxOn_iff.1 hmax Y hY⟩

theorem pos_of_isMax {A X : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hA : ∀ i j, 0 < A i j)
    (hC : 4 < C) (hX : IsRowFeasible A X)
    (hmax : ∀ Y : Fin n → Fin n → ℝ, IsRowFeasible A Y →
      extremalValue A Y C ≤ extremalValue A X C) (i₀ j₀ : Fin n) : 0 < X i₀ j₀ := by
  have hCpos : 0 < C := by linarith
  have hp : 0 < 1 / C := one_div_pos.2 hCpos
  rcases (hX.1 i₀ j₀).eq_or_lt with h0 | h0
  swap
  · exact h0
  exfalso
  set F := extremalValue A X C with hF
  have hF1 : 1 ≤ F := by
    have := hmax _ (isRowFeasible_one hA)
    rwa [extremalValue_one hA] at this
  obtain ⟨σ, hσpos⟩ : ∃ σ, 0 < extremalTerm A X C σ := by
    by_contra hne
    push Not at hne
    have : F ≤ 0 := by
      rw [hF, extremalValue_eq_sum]
      exact Finset.sum_nonpos fun σ _ => hne σ
    linarith
  have hfac : ∀ k, 0 < X k (σ k) := by
    intro k
    rcases (hX.1 k (σ k)).eq_or_lt with hk | hk
    · exfalso
      have : extremalTerm A X C σ = 0 := by
        unfold extremalTerm
        rw [Finset.prod_eq_zero (mem_univ k) (by rw [← hk, zero_rpow hp.ne']), mul_zero]
      linarith
    · exact hk
  have hσ : σ i₀ ≠ j₀ := fun h => by
    have := hfac i₀
    rw [h, ← h0] at this
    exact lt_irrefl 0 this
  set i' := σ⁻¹ j₀ with hi'def
  have hσi' : σ i' = j₀ := perm_apply_inv_self σ j₀
  have hi' : i₀ ≠ i' := fun h => hσ (by rw [h, hσi'])
  set σ' := σ * Equiv.swap i₀ i' with hσ'def
  have hσ'i₀ : σ' i₀ = j₀ := by
    rw [hσ'def, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hσi']
  have hσ'i' : σ' i' = σ i₀ := by
    rw [hσ'def, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hσ'k : ∀ k, k ≠ i₀ → k ≠ i' → σ' k = σ k := fun k h1 h2 => by
    rw [hσ'def, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hterm0 : extremalTerm A X C σ' = 0 := by
    unfold extremalTerm
    rw [Finset.prod_eq_zero (mem_univ i₀) (by rw [hσ'i₀, ← h0, zero_rpow hp.ne']), mul_zero]
  set P' := ∏ k ∈ (univ.erase i₀).erase i', X k (σ k) ^ (1 / C) with hP'
  have hP'pos : 0 < P' := Finset.prod_pos fun k _ => rpow_pos_of_pos (hfac k) _
  set c := permanentLaw A σ' * P' with hc
  have hcpos : 0 < c := mul_pos (permanentLaw_pos hA σ') hP'pos
  set N : ℝ := (n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg n
  set s := min (1 / (2 * (N + 1))) (c / (4 * (N + 1) * (F + 1))) with hs
  have hN1 : 0 < N + 1 := by linarith
  have hs0 : 0 < s := lt_min (div_pos one_pos (by linarith))
    (div_pos hcpos (mul_pos (mul_pos four_pos hN1) (by linarith)))
  have hs1 : s ≤ 1 / (2 * (N + 1)) := min_le_left _ _
  have hs2 : s ≤ c / (4 * (N + 1) * (F + 1)) := min_le_right _ _
  have hsle : s ≤ 1 / 2 := hs1.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith)
  have hNs : N * s ≤ 1 / 2 := by
    have : (N + 1) * s ≤ 1 / 2 := by
      rw [le_div_iff₀ (by linarith)] at hs1
      linarith
    linarith
  have hNsF : N * s * F ≤ c / 4 := by
    have h1 : (N + 1) * s * (F + 1) ≤ c / 4 := by
      rw [le_div_iff₀ (mul_pos (mul_pos four_pos hN1) (by linarith))] at hs2
      linarith
    have p1 := mul_nonneg hN0 hs0.le
    have p2 := mul_nonneg hs0.le (by linarith : (0 : ℝ) ≤ F)
    linarith
  set t := s ^ 2 with ht
  have ht0 : 0 < t := by rw [ht]; exact pow_pos hs0 2
  have ht1 : t ≤ 1 / 4 := by
    calc t = s ^ 2 := ht
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hs0.le hsle 2
      _ = 1 / 4 := by norm_num
  set Xt : Fin n → Fin n → ℝ := fun a b => (1 - t) * X a b + t with hXt
  have hXtfeas : IsRowFeasible A Xt := by
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · have := hX.1 a b
      simp only [hXt]
      exact add_nonneg (mul_nonneg (by linarith) this) ht0.le
    · simp only [hXt, mul_add, Finset.sum_add_distrib]
      have e1 : ∑ b, rowMarginal (permanentLaw A) a b * ((1 - t) * X a b) =
          (1 - t) * ∑ b, rowMarginal (permanentLaw A) a b * X a b := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [e1, hX.2 a, ← Finset.sum_mul, sum_rowMarginal, (isLaw_permanentLaw hA).2]
      ring
  set a := (1 - t) ^ (1 / C) with ha
  have ha1 : a ≤ 1 := rpow_le_one (by linarith) (by linarith) hp.le
  have ha0 : 0 ≤ a := rpow_nonneg (by linarith) _
  have hat : 1 - t ≤ a := by
    have := rpow_le_rpow_of_exponent_ge (x := 1 - t) (by linarith) (by linarith)
      (show 1 / C ≤ 1 by rw [div_le_one hCpos]; linarith)
    rwa [rpow_one] at this
  have hfacle : ∀ k b, a * X k b ^ (1 / C) ≤ Xt k b ^ (1 / C) := by
    intro k b
    rw [ha, ← mul_rpow (by linarith) (hX.1 k b)]
    exact rpow_le_rpow (mul_nonneg (by linarith) (hX.1 k b)) (by simp only [hXt]; linarith)
      hp.le
  have htle : ∀ k b, a * t ^ (1 / C) ≤ Xt k b ^ (1 / C) := by
    intro k b
    calc a * t ^ (1 / C) ≤ 1 * t ^ (1 / C) :=
          mul_le_mul_of_nonneg_right ha1 (rpow_nonneg ht0.le _)
      _ = t ^ (1 / C) := one_mul _
      _ ≤ Xt k b ^ (1 / C) := rpow_le_rpow ht0.le
          (by simp only [hXt]; linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (hX.1 k b)])
          hp.le
  have hA_term : ∀ τ, a ^ n * extremalTerm A X C τ ≤ extremalTerm A Xt C τ := by
    intro τ
    unfold extremalTerm
    have h : a ^ n * ∏ i, X i (τ i) ^ (1 / C) ≤ ∏ i, Xt i (τ i) ^ (1 / C) := by
      calc a ^ n * ∏ i, X i (τ i) ^ (1 / C) = ∏ i, (a * X i (τ i) ^ (1 / C)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i, Xt i (τ i) ^ (1 / C) := Finset.prod_le_prod₀
            (fun i _ => mul_nonneg ha0 (rpow_nonneg (hX.1 i (τ i)) _)) fun i _ => hfacle i (τ i)
    have hμ := (permanentLaw_pos hA τ).le
    calc a ^ n * (permanentLaw A τ * ∏ i, X i (τ i) ^ (1 / C))
        = permanentLaw A τ * (a ^ n * ∏ i, X i (τ i) ^ (1 / C)) := by ring
      _ ≤ permanentLaw A τ * ∏ i, Xt i (τ i) ^ (1 / C) := mul_le_mul_of_nonneg_left h hμ
  have hB_term : a ^ n * (c * (t ^ (1 / C) * t ^ (1 / C))) ≤ extremalTerm A Xt C σ' := by
    unfold extremalTerm
    set h : Fin n → ℝ := fun k => if k = i₀ ∨ k = i' then t ^ (1 / C) else X k (σ k) ^ (1 / C)
      with hh
    have hprod : a ^ n * ∏ k, h k ≤ ∏ k, Xt k (σ' k) ^ (1 / C) := by
      calc a ^ n * ∏ k, h k = ∏ k, (a * h k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ k, Xt k (σ' k) ^ (1 / C) := Finset.prod_le_prod₀
            (fun k _ => mul_nonneg ha0 (by
              simp only [hh]
              split_ifs
              · exact rpow_nonneg ht0.le _
              · exact rpow_nonneg (hX.1 k (σ k)) _)) fun k _ => by
            simp only [hh]
            split_ifs with hk
            · exact htle k (σ' k)
            · push Not at hk
              rw [hσ'k k hk.1 hk.2]
              exact hfacle k (σ k)
    have hheq : ∏ k, h k = t ^ (1 / C) * t ^ (1 / C) * P' := by
      rw [prod_eq_mul_mul_prod_erase h hi', hP']
      simp only [hh, true_or, or_true, ite_true]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk1 : k ≠ i' := (mem_erase.1 hk).1
      have hk2 : k ≠ i₀ := (mem_erase.1 (mem_erase.1 hk).2).1
      rw [ite_eq_right (by push Not; exact ⟨hk2, hk1⟩)]
    rw [hheq] at hprod
    have hμ := (permanentLaw_pos hA σ').le
    calc a ^ n * (c * (t ^ (1 / C) * t ^ (1 / C)))
        = permanentLaw A σ' * (a ^ n * (t ^ (1 / C) * t ^ (1 / C) * P')) := by
          rw [hc]
          ring
      _ ≤ permanentLaw A σ' * ∏ k, Xt k (σ' k) ^ (1 / C) :=
          mul_le_mul_of_nonneg_left hprod hμ
  have hFt : a ^ n * (F + c * (t ^ (1 / C) * t ^ (1 / C))) ≤ extremalValue A Xt C := by
    rw [extremalValue_eq_sum A Xt C, hF, extremalValue_eq_sum A X C, mul_add, Finset.mul_sum]
    have : a ^ n * (c * (t ^ (1 / C) * t ^ (1 / C))) =
        ∑ τ, if τ = σ' then a ^ n * (c * (t ^ (1 / C) * t ^ (1 / C))) else 0 := by
      rw [Finset.sum_ite_eq']
      simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    by_cases hτ : τ = σ'
    · rw [ite_eq_left hτ, hτ, hterm0, mul_zero, zero_add]
      exact hB_term
    · rw [ite_eq_right hτ, add_zero]
      exact hA_term τ
  have hts : s ≤ t ^ (1 / C) * t ^ (1 / C) := by
    rw [← rpow_add ht0, ht, ← rpow_two, ← rpow_mul hs0.le]
    have := rpow_le_rpow_of_exponent_ge (x := s) hs0 (by linarith)
      (show 2 * (1 / C + 1 / C) ≤ 1 by
        rw [show 2 * (1 / C + 1 / C) = 4 / C by ring, div_le_one hCpos]
        linarith)
    rwa [rpow_one] at this
  have han : 1 - N * t ≤ a ^ n := by
    have h1 := one_add_mul_le_pow (a := -t) (by linarith) n
    have h2 : (1 - t) ^ n ≤ a ^ n := pow_le_pow_left₀ (by linarith) hat n
    rw [hN]
    have : (1 : ℝ) + (n : ℝ) * -t = 1 - (n : ℝ) * t := by ring
    rw [this, show (1 : ℝ) + -t = 1 - t by ring] at h1
    linarith
  have hgt : F < extremalValue A Xt C := by
    have hNt : N * t ≤ 1 / 2 := by
      calc N * t = (N * s) * s := by rw [ht]; ring
        _ ≤ (N * s) * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hN0 hs0.le)
        _ ≤ 1 / 2 := by linarith
    have hpos1 : 0 ≤ 1 - N * t := by linarith
    have hsum0 : 0 ≤ F + c * (t ^ (1 / C) * t ^ (1 / C)) := by
      have : 0 ≤ t ^ (1 / C) * t ^ (1 / C) :=
        mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg ht0.le _)
      exact add_nonneg (by linarith) (mul_nonneg hcpos.le this)
    have hstep : (1 - N * t) * (F + c * s) ≤ a ^ n * (F + c * (t ^ (1 / C) * t ^ (1 / C))) := by
      have h1 : (1 - N * t) * (F + c * s) ≤ (1 - N * t) * (F + c * (t ^ (1 / C) * t ^ (1 / C))) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hts hcpos.le]) hpos1
      have h2 : (1 - N * t) * (F + c * (t ^ (1 / C) * t ^ (1 / C))) ≤
          a ^ n * (F + c * (t ^ (1 / C) * t ^ (1 / C))) :=
        mul_le_mul_of_nonneg_right han hsum0
      linarith
    have k1 : s * (N * s * F) ≤ s * (c / 4) := mul_le_mul_of_nonneg_left hNsF hs0.le
    have k2 : N * s * (s ^ 2 * c) ≤ 1 / 2 * (s ^ 2 * c) :=
      mul_le_mul_of_nonneg_right hNs (mul_nonneg (sq_nonneg s) hcpos.le)
    have k3 : s ^ 2 * c ≤ s * c := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hs0.le (by linarith)) hcpos.le
    have k4 : 0 < c * s := mul_pos hcpos hs0
    have hfinal : F < (1 - N * t) * (F + c * s) := by
      have expand : (1 - N * t) * (F + c * s) =
          F + c * s - s * (N * s * F) - N * s * (s ^ 2 * c) := by rw [ht]; ring
      rw [expand]
      linarith
    linarith
  have := hmax Xt hXtfeas
  linarith

theorem hasDerivAt_sum_mul_rpow {ι : Type} [Fintype ι] (c x v : ι → ℝ) (p : ℝ)
    (hx : ∀ σ, 0 < x σ) :
    HasDerivAt (fun ε => ∑ σ, c σ * (x σ + v σ * ε) ^ p)
      (∑ σ, c σ * (v σ * 1 * p * (x σ + v σ * 0) ^ (p - 1))) 0 :=
  HasDerivAt.fun_sum fun σ _ =>
    ((((hasDerivAt_id' (0 : ℝ)).const_mul (v σ)).const_add (x σ)).rpow_const
      (Or.inl (by rw [mul_zero, add_zero]; exact (hx σ).ne'))).const_mul (c σ)

theorem sum_rowMarginal_extremalTerm_div_eq_zero {A X : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (_hA : ∀ i j, 0 < A i j) (hC : 0 < C) (hX : IsRowFeasible A X) (hpos : ∀ a b, 0 < X a b)
    (hmax : ∀ Y : Fin n → Fin n → ℝ, IsRowFeasible A Y →
      extremalValue A Y C ≤ extremalValue A X C)
    (i : Fin n) (v : Fin n → ℝ) (hv : ∑ b, rowMarginal (permanentLaw A) i b * v b = 0) :
    ∑ b, rowMarginal (extremalTerm A X C) i b * (v b / X i b) = 0 := by
  set Y : ℝ → Fin n → Fin n → ℝ := fun ε a b => X a b + (if a = i then v b else 0) * ε with hY
  set c : Equiv.Perm (Fin n) → ℝ :=
    fun σ => permanentLaw A σ * ∏ k ∈ univ.erase i, X k (σ k) ^ (1 / C) with hc
  set G : ℝ → ℝ := fun ε => ∑ σ, c σ * (X i (σ i) + v (σ i) * ε) ^ (1 / C) with hG
  have hGY : ∀ ε, G ε = extremalValue A (Y ε) C := by
    intro ε
    simp only [hG, hc, extremalValue]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    have hrest : ∏ k ∈ univ.erase i, Y ε k (σ k) ^ (1 / C) =
        ∏ k ∈ univ.erase i, X k (σ k) ^ (1 / C) :=
      Finset.prod_congr rfl fun k hk => by
        simp only [hY, ite_eq_right (mem_erase.1 hk).1, zero_mul, add_zero]
    rw [hrest]
    simp only [hY, ite_true]
    ring
  have hG0 : G 0 = extremalValue A X C := by
    rw [hGY]
    congr 1
    funext a b
    simp only [hY, mul_zero, add_zero]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ b, 0 < X i b + v b * ε := by
    refine Filter.eventually_all.2 fun b => ?_
    have hcont : ContinuousAt (fun ε : ℝ => X i b + v b * ε) 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    exact continuousAt_const.eventually_lt hcont (by simpa using hpos i b)
  have hloc : IsLocalMax G 0 := by
    refine hev.mono fun ε hε => ?_
    rw [hGY, hG0]
    refine hmax (Y ε) ⟨fun a b => ?_, fun a => ?_⟩
    · simp only [hY]
      split_ifs with ha
      · rw [ha]
        exact (hε b).le
      · rw [zero_mul, add_zero]
        exact hX.1 a b
    · simp only [hY, mul_add, Finset.sum_add_distrib]
      rw [hX.2 a]
      by_cases ha : a = i
      · subst ha
        simp only [ite_true]
        have : ∑ b, rowMarginal (permanentLaw A) a b * (v b * ε) =
            (∑ b, rowMarginal (permanentLaw A) a b * v b) * ε := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [this, hv, zero_mul, add_zero]
      · simp only [ite_eq_right ha, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have hder := hasDerivAt_sum_mul_rpow c (fun σ => X i (σ i)) (fun σ => v (σ i)) (1 / C)
    (fun σ => hpos i (σ i))
  have hzero := hloc.hasDerivAt_eq_zero hder
  have hterm : ∀ σ, c σ * (v (σ i) * 1 * (1 / C) * (X i (σ i) + v (σ i) * 0) ^ (1 / C - 1)) =
      (1 / C) * (extremalTerm A X C σ * (v (σ i) / X i (σ i))) := by
    intro σ
    rw [mul_zero, add_zero, rpow_sub (hpos i (σ i)), rpow_one]
    simp only [hc, extremalTerm]
    rw [← Finset.mul_prod_erase univ (fun k => X k (σ k) ^ (1 / C)) (mem_univ i)]
    field_simp
  rw [Finset.sum_congr rfl fun σ _ => hterm σ, ← Finset.mul_sum] at hzero
  have h2 : ∑ σ, extremalTerm A X C σ * (v (σ i) / X i (σ i)) = 0 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h (one_div_ne_zero hC.ne')
    · exact h
  rw [sum_mul_comp_eq_sum_rowMarginal (extremalTerm A X C) i (fun b => v b / X i b)] at h2
  exact h2

end

end B0167
