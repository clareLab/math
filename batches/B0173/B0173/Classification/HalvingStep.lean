module

public import B0173.Matrix.RelativeHalving
public import B0173.Classification.PositiveDefiniteThreshold

@[expose] public section

namespace B0173

open Finset Matrix
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}

theorem hamiltonian_eq_sum_pairs (M : TwoQubitMatrix) (v : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian M v = ∑ e : Fin n × Fin n,
      if e.1 ≠ e.2 then ((v e.1 e.2 : ℝ) : ℂ) • pairOperator M e.1 e.2 else 0 := by
  rw [hamiltonian]
  exact (Fintype.sum_prod_type' (fun i j =>
    if i ≠ j then ((v i j : ℝ) : ℂ) • pairOperator M i j else 0)).symm

theorem hamiltonian_add (M : TwoQubitMatrix) (v v' : Matrix (Fin n) (Fin n) ℝ) :
    hamiltonian M (v + v') = hamiltonian M v + hamiltonian M v' := by
  unfold hamiltonian
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [Matrix.add_apply, Complex.ofReal_add, add_smul]
  · rw [add_zero]

theorem hamiltonian_eq_sum_of_support (M : TwoQubitMatrix) {v : Matrix (Fin n) (Fin n) ℝ}
    {G : Finset (Fin n × Fin n)} (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (hv : ∀ e : Fin n × Fin n, e ∉ G → v e.1 e.2 = 0) :
    hamiltonian M v = ∑ e ∈ G, ((v e.1 e.2 : ℝ) : ℂ) • pairOperator M e.1 e.2 := by
  rw [hamiltonian_eq_sum_pairs]
  have h : ∀ e : Fin n × Fin n,
      (if e.1 ≠ e.2 then ((v e.1 e.2 : ℝ) : ℂ) • pairOperator M e.1 e.2 else 0) =
        if e ∈ G then ((v e.1 e.2 : ℝ) : ℂ) • pairOperator M e.1 e.2 else 0 := by
    intro e
    by_cases he : e ∈ G
    · rw [ite_eq_left (hG e he), ite_eq_left he]
    · rw [ite_eq_right he, hv e he, Complex.ofReal_zero, zero_smul, ite_self]
  rw [sum_congr rfl fun e _ => h e, sum_ite_mem, univ_inter]

theorem totalWeight_eq_sum_pairs (w : Matrix (Fin n) (Fin n) ℝ) :
    totalWeight w = ∑ e : Fin n × Fin n, if e.1 ≠ e.2 then w e.1 e.2 else 0 :=
  (Fintype.sum_prod_type' (fun i j => if i ≠ j then w i j else 0)).symm

theorem signValue_ge (b : Bool) : -1 ≤ signValue b := by
  cases b <;> norm_num [signValue]

theorem two_pow_mul_pow_lt {n : ℕ} (hn : 1 ≤ n) {ξ η : ℝ} (hξ : 0 ≤ ξ)
    (h : 2 * (2 * n - 1) * ξ < η ^ 2) :
    (2 : ℝ) ^ n * ((2 * ((n - 1 : ℕ) : ℝ) + 1) * ξ) ^ (n - 1 + 1) < η ^ (2 * (n - 1) + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, ← mul_pow]
  push_cast at h
  have h' : 2 * ((2 * (k : ℝ) + 1) * ξ) < η ^ 2 := by linarith
  exact pow_lt_pow_left₀ h' (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hξ))
    (Nat.succ_ne_zero k)

theorem exists_halving_step {M : TwoQubitMatrix} (hM : M.PosDef) (hn : 1 ≤ n)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : ∀ i j, 0 ≤ w i j) (hm : 0 < supportCount w) {η : ℝ}
    (hη : 0 < η)
    (hηm : 16 * n * maxEigenvalue M ≤ η ^ 2 * minEigenvalue M * supportCount w) :
    ∃ w' : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 ≤ w' i j) ∧
      (∀ i j, i ≠ j → w i j = 0 → w' i j = 0) ∧ 8 * supportCount w' ≤ 5 * supportCount w ∧
      (hamiltonian M w' - ((1 - η : ℝ) : ℂ) • hamiltonian M w).PosSemidef ∧
      (((1 + η : ℝ) : ℂ) • hamiltonian M w - hamiltonian M w').PosSemidef := by
  have hα : 0 < minEigenvalue M := minEigenvalue_pos hM
  have hβ : 0 < maxEigenvalue M := hα.trans_le (minEigenvalue_le_maxEigenvalue hM.1)
  have hmR : (0 : ℝ) < supportCount w := by exact_mod_cast hm
  obtain ⟨e₀, he₀⟩ := card_pos.1 hm
  have he₀' := (mem_filter.1 he₀).2
  have hWpos : 0 < totalWeight w := by
    rw [totalWeight_eq_sum_pairs]
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun e : Fin n × Fin n =>
      if e.1 ≠ e.2 then w e.1 e.2 else 0) (fun e _ => by
        split_ifs
        · exact hw _ _
        · exact le_rfl) (mem_univ e₀))
    show 0 < (if e₀.1 ≠ e₀.2 then w e₀.1 e₀.2 else 0)
    rw [ite_eq_left he₀'.1]
    exact lt_of_le_of_ne (hw _ _) (Ne.symm he₀'.2)
  set θ := 4 * totalWeight w / supportCount w with hθ
  set supp := univ.filter fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ w e.1 e.2 ≠ 0 with hsupp
  set G := supp.filter fun e => w e.1 e.2 ≤ θ with hGdef
  set Frz := supp.filter fun e => ¬ w e.1 e.2 ≤ θ with hFrz
  have hcard : G.card + Frz.card = supportCount w :=
    card_filter_add_card_filter_not (s := supp) _
  have hFrz4 : 4 * Frz.card ≤ supportCount w := by
    have h1 : Frz.card • θ ≤ ∑ e ∈ Frz, w e.1 e.2 :=
      card_nsmul_le_sum _ _ _ fun e he => (not_le.1 (mem_filter.1 he).2).le
    have h2 : ∑ e ∈ Frz, w e.1 e.2 ≤ totalWeight w := by
      rw [totalWeight_eq_sum_pairs]
      calc ∑ e ∈ Frz, w e.1 e.2 = ∑ e ∈ Frz, (if e.1 ≠ e.2 then w e.1 e.2 else 0) :=
            sum_congr rfl fun e he => by
              rw [ite_eq_left (mem_filter.1 (mem_filter.1 he).1).2.1]
        _ ≤ ∑ e : Fin n × Fin n, (if e.1 ≠ e.2 then w e.1 e.2 else 0) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => by
              split_ifs
              · exact hw _ _
              · exact le_rfl
    rw [nsmul_eq_mul] at h1
    have h3 : (Frz.card : ℝ) * (4 * totalWeight w) ≤ totalWeight w * supportCount w := by
      have h4 := h1.trans h2
      rw [hθ, mul_div_assoc', div_le_iff₀ hmR] at h4
      exact h4
    have h5 : ((4 * Frz.card : ℕ) : ℝ) * totalWeight w ≤ (supportCount w : ℝ) * totalWeight w := by
      push_cast
      linarith
    exact_mod_cast le_of_mul_le_mul_right h5 hWpos
  have hGoff : ∀ e ∈ G, e.1 ≠ e.2 := fun e he => (mem_filter.1 (mem_filter.1 he).1).2.1
  set X : G → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun e =>
    ((w e.1.1 e.1.2 : ℝ) : ℂ) • pairOperator M e.1.1 e.1.2 with hXdef
  have hX : ∀ e, (X e).PosSemidef := fun e =>
    (posSemidef_pairOperator hM.posSemidef _ _).smul (Complex.zero_le_real.2 (hw _ _))
  have hHerm : (hamiltonian M w).IsHermitian := (posSemidef_hamiltonian hM.posSemidef hw).1
  have hHc : (hamiltonian M w -
      ((minEigenvalue M * totalWeight w : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)).PosSemidef :=
    posSemidef_hamiltonian_sub_smul_one (posSemidef_sub_minEigenvalue hM.1) hw
  set wG : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i, j) ∈ G then w i j else 0 with hwG
  set wR : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i, j) ∈ G then 0 else w i j with hwR
  have hsplit : w = wG + wR := by
    ext i j
    change w i j = (if (i, j) ∈ G then w i j else 0) + (if (i, j) ∈ G then 0 else w i j)
    split_ifs <;> simp
  have hHG : hamiltonian M wG = ∑ e : G, X e := by
    rw [hamiltonian_eq_sum_of_support M hGoff fun e he => by
      have he' : (e.1, e.2) ∉ G := he
      simp only [wG]
      rw [ite_eq_right he'], ← sum_coe_sort (s := G)]
    refine sum_congr rfl fun e _ => ?_
    have he' : ((e : Fin n × Fin n).1, (e : Fin n × Fin n).2) ∈ G := e.2
    simp only [X, wG]
    rw [ite_eq_left he']
  have hsum : (hamiltonian M w - ∑ e : G, X e).PosSemidef := by
    rw [← hHG]
    have h : hamiltonian M w = hamiltonian M wG + hamiltonian M wR := by
      rw [← hamiltonian_add, ← hsplit]
    rw [h, add_sub_cancel_left]
    refine posSemidef_hamiltonian hM.posSemidef fun i j => ?_
    simp only [wR]
    split_ifs
    · exact le_rfl
    · exact hw i j
  set ξ := 4 * maxEigenvalue M / (minEigenvalue M * supportCount w) with hξdef
  have hα' : minEigenvalue M ≠ 0 := hα.ne'
  have hm' : (supportCount w : ℝ) ≠ 0 := hmR.ne'
  have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) (mul_nonneg hα.le hmR.le)
  have hξα : ξ * (minEigenvalue M * totalWeight w) = maxEigenvalue M * θ := by
    rw [hξdef, hθ, div_mul_eq_mul_div, mul_div_assoc', div_eq_div_iff (mul_ne_zero hα' hm') hm']
    ring
  have hXξ : ∀ e : G, ((ξ : ℂ) • hamiltonian M w - X e).PosSemidef := by
    intro e
    have hij := hGoff e.1 e.2
    have hwe : w e.1.1 e.1.2 ≤ θ := (mem_filter.1 e.2).2
    have hcoef : 0 ≤ ξ * (minEigenvalue M * totalWeight w) - w e.1.1 e.1.2 * maxEigenvalue M := by
      rw [hξα]
      have := mul_le_mul_of_nonneg_right hwe hβ.le
      linarith
    have h1 := hHc.smul (Complex.zero_le_real.2 hξ0)
    have h2 : (((ξ * (minEigenvalue M * totalWeight w) - w e.1.1 e.1.2 * maxEigenvalue M : ℝ) :
        ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)).PosSemidef :=
      PosSemidef.one.smul (Complex.zero_le_real.2 hcoef)
    have h3 := (posSemidef_smul_one_sub_pairOperator (posSemidef_maxEigenvalue_sub hM.1)
      hij).smul (Complex.zero_le_real.2 (hw e.1.1 e.1.2))
    have e' : (ξ : ℂ) • hamiltonian M w - X e =
        (ξ : ℂ) • (hamiltonian M w -
          ((minEigenvalue M * totalWeight w : ℝ) : ℂ) • (1 : Matrix _ _ ℂ)) +
        ((ξ * (minEigenvalue M * totalWeight w) - w e.1.1 e.1.2 * maxEigenvalue M : ℝ) : ℂ) •
          (1 : Matrix _ _ ℂ) +
        ((w e.1.1 e.1.2 : ℝ) : ℂ) • ((maxEigenvalue M : ℂ) • (1 : Matrix _ _ ℂ) -
          pairOperator M e.1.1 e.1.2) := by
      simp only [X]
      push_cast
      module
    rw [e']
    exact (h1.add h2).add h3
  have hcardm : (Fintype.card (Fin n → Fin 2) : ℝ) = 2 ^ n := by simp
  have hq : (Fintype.card (Fin n → Fin 2) : ℝ) *
      ((2 * ((n - 1 : ℕ) : ℝ) + 1) * ξ) ^ (n - 1 + 1) < η ^ (2 * (n - 1) + 2) := by
    rw [hcardm]
    refine two_pow_mul_pow_lt hn hξ0 ?_
    have hαm : 0 < minEigenvalue M * supportCount w := mul_pos hα hmR
    have hξm : ξ * (minEigenvalue M * supportCount w) = 4 * maxEigenvalue M := by
      rw [hξdef, div_mul_cancel₀ _ (mul_ne_zero hα' hm')]
    have key : 2 * (2 * (n : ℝ) - 1) * ξ * (minEigenvalue M * supportCount w) <
        η ^ 2 * (minEigenvalue M * supportCount w) := by
      rw [mul_assoc _ ξ, hξm]
      nlinarith
    exact lt_of_mul_lt_mul_right key hαm.le
  obtain ⟨σ, h1, h2, hσ⟩ := exists_signedSum_le_smul_of_card hX hHerm
    (mul_pos hα hWpos) hHc hsum hξ0 hη hXξ (n - 1) hq
  set τ : Fin n × Fin n → ℝ := fun e => if h : e ∈ G then signValue (σ ⟨e, h⟩) else 0 with hτ
  have hτG : ∀ x : G, τ x = signValue (σ x) := fun x => dite_eq_left x.2
  have hτout : ∀ e, e ∉ G → τ e = 0 := fun e he => dite_eq_right he
  have hτge : ∀ e, -1 ≤ τ e := by
    intro e
    by_cases he : e ∈ G
    · rw [hτG ⟨e, he⟩]
      exact signValue_ge _
    · rw [hτout e he]
      norm_num
  set v : Matrix (Fin n) (Fin n) ℝ := fun i j => τ (i, j) * w i j with hv
  set w' : Matrix (Fin n) (Fin n) ℝ := fun i j => (1 + τ (i, j)) * w i j with hw'
  have hw'eq : w' = w + v := by
    ext i j
    change (1 + τ (i, j)) * w i j = w i j + τ (i, j) * w i j
    ring
  have hHv : hamiltonian M v = signedSum X σ := by
    rw [hamiltonian_eq_sum_of_support M hGoff fun e he => by
      simp only [v]
      rw [hτout (e.1, e.2) he, zero_mul], ← sum_coe_sort (s := G)]
    unfold signedSum
    refine sum_congr rfl fun x _ => ?_
    simp only [v, X]
    rw [show τ ((x : Fin n × Fin n).1,
        (x : Fin n × Fin n).2) = signValue (σ x) from dite_eq_left x.2,
      Complex.ofReal_mul, mul_smul]
  have hH' : hamiltonian M w' = hamiltonian M w + signedSum X σ := by
    rw [hw'eq, hamiltonian_add, hHv]
  refine ⟨w', fun i j => by
    simp only [w']
    exact mul_nonneg (by linarith [hτge (i, j)]) (hw i j), fun i j _ h => by
    simp only [w']
    rw [h, mul_zero], ?_, ?_, ?_⟩
  · have hsub : univ.filter (fun e : Fin n × Fin n => e.1 ≠ e.2 ∧ w' e.1 e.2 ≠ 0) ⊆
        Frz ∪ G.filter fun e => τ e = 1 := by
      intro e he
      obtain ⟨hne, hw'ne⟩ := (mem_filter.1 he).2
      have hwe : w' e.1 e.2 = (1 + τ e) * w e.1 e.2 := rfl
      have hwne : w e.1 e.2 ≠ 0 := fun h => hw'ne (by rw [hwe, h, mul_zero])
      have hes : e ∈ supp := mem_filter.2 ⟨mem_univ _, hne, hwne⟩
      by_cases hG : e ∈ G
      · refine mem_union_right _ (mem_filter.2 ⟨hG, ?_⟩)
        rw [hτG ⟨e, hG⟩]
        cases hb : σ ⟨e, hG⟩
        · exfalso
          apply hw'ne
          rw [hwe, hτG ⟨e, hG⟩, hb, signValue_false]
          ring
        · rfl
      · exact mem_union_left _ (mem_filter.2 ⟨hes, fun hle => hG (mem_filter.2 ⟨hes, hle⟩)⟩)
    have hc1 : supportCount w' ≤ Frz.card + (G.filter fun e => τ e = 1).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : (G.filter fun e => τ e = 1).card = (univ.filter fun x : G => σ x = true).card := by
      rw [card_filter, card_filter, ← sum_coe_sort (s := G)]
      refine sum_congr rfl fun x _ => ?_
      rw [hτG x]
      cases σ x <;> norm_num [signValue]
    have hc3 : Fintype.card G = G.card := Fintype.card_coe G
    omega
  · rw [hH']
    have e' : hamiltonian M w + signedSum X σ - ((1 - η : ℝ) : ℂ) • hamiltonian M w =
        signedSum X σ + (η : ℂ) • hamiltonian M w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      abel
    rw [e']
    exact h1
  · rw [hH']
    have e' : ((1 + η : ℝ) : ℂ) • hamiltonian M w - (hamiltonian M w + signedSum X σ) =
        (η : ℂ) • hamiltonian M w - signedSum X σ := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
      abel
    rw [e']
    exact h2

end

end B0173
