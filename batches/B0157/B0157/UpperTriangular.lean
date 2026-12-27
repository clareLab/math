module

public import B0157.BernoulliAverage
public import B0034.Basic.Rank
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace B0157

open Finset Matrix B0034.Statements B0061.Statements B0061 B0157.Statements

section Support

variable {k : ℕ}

def binarySupport (x : Fin (2 ^ k)) : Finset (Fin k) :=
  univ.filter fun l => finFunctionFinEquiv.symm x l = 1

theorem binarySupport_injective : Function.Injective (binarySupport (k := k)) := by
  intro x y h
  apply finFunctionFinEquiv.symm.injective
  funext l
  have hl : l ∈ binarySupport x ↔ l ∈ binarySupport y := by rw [h]
  simp only [binarySupport, mem_filter, mem_univ, true_and] at hl
  have key : ∀ u v : Fin 2, (u = 1 ↔ v = 1) → u = v := by decide
  exact key _ _ hl

theorem binarySupport_finFunctionFinEquiv (S : Finset (Fin k)) :
    binarySupport (finFunctionFinEquiv fun l => if l ∈ S then (1 : Fin 2) else 0) = S := by
  ext l
  simp only [binarySupport, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
  split_ifs with h <;> simp [h]

theorem card_binarySupport_eq (j : ℕ) :
    (univ.filter fun x : Fin (2 ^ k) => (binarySupport x).card = j).card = k.choose j := by
  have hc : (powersetCard j (univ : Finset (Fin k))).card = k.choose j := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← hc]
  refine Finset.card_bij' (fun x _ => binarySupport x)
    (fun S _ => finFunctionFinEquiv fun l => if l ∈ S then (1 : Fin 2) else 0)
    (fun x hx => ?_) (fun S hS => ?_) (fun x _ => ?_) (fun S _ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hx
    exact mem_powersetCard.mpr ⟨subset_univ _, hx⟩
  · simp only [mem_filter, mem_univ, true_and]
    rw [binarySupport_finFunctionFinEquiv]
    exact (mem_powersetCard.mp hS).2
  · apply binarySupport_injective
    rw [binarySupport_finFunctionFinEquiv]
  · exact binarySupport_finFunctionFinEquiv S

variable {K : Type*} [Field K]

theorem upperTriangular_apply (u v : Fin 2) :
    ![![(1 : K), 1], ![0, 1]] u v = if (u = 1 → v = 1) then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> simp

theorem kronPow_upperTriangular_apply (x y : Fin (2 ^ k)) :
    kronPow !![(1 : K), 1; 0, 1] k x y =
      if binarySupport x ⊆ binarySupport y then 1 else 0 := by
  simp only [kronPow, of_apply, upperTriangular_apply]
  rw [Fintype.prod_boole]
  by_cases h : binarySupport x ⊆ binarySupport y
  · rw [ite_eq_left h, ite_eq_left]
    intro l hl
    have : l ∈ binarySupport y := h (show l ∈ binarySupport x by simpa [binarySupport] using hl)
    simpa [binarySupport] using this
  · rw [ite_eq_right h, ite_eq_right]
    intro hall
    exact h fun l hl => by simpa [binarySupport] using hall l (by simpa [binarySupport] using hl)

end Support

section Rank

variable {K : Type*} [Field K] {n : ℕ}

theorem card_filter_coe (I : Finset (Fin n)) (q : Fin n → Prop) [DecidablePred q] :
    (univ.filter fun x : I => q x).card = (I.filter q).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

theorem subRank_le_of_zero_block (B : Matrix (Fin n) (Fin n) K) (I J U : Finset (Fin n))
    (hU : ∀ x ∈ U, ∀ y ∉ U, B x y = 0) : subRank B I J ≤ (I \ U).card + (J ∩ U).card := by
  unfold subRank
  refine (B0034.rank_le_rows (B.submatrix ((↑) : I → Fin n) ((↑) : J → Fin n))
    (univ.filter fun x : I => (x : Fin n) ∉ U)).trans (add_le_add ?_ ?_)
  · refine (Matrix.rank_le_card_height _).trans_eq ?_
    rw [Fintype.card_coe, card_filter_coe I (fun z => z ∉ U), Finset.sdiff_eq_filter]
  · refine (B0034.rank_le_of_zero_cols _ (univ.filter fun y : J => (y : Fin n) ∈ U)
      fun y hy x => ?_).trans_eq ?_
    · have hx := Finset.mem_compl.mp x.2
      simp only [mem_filter, mem_univ, true_and, not_not] at hx
      simp only [mem_filter, mem_univ, true_and] at hy
      exact hU _ hx _ hy
    · rw [card_filter_coe J (fun z => z ∈ U), Finset.filter_mem_eq_inter]

end Rank

section Count

variable {K : Type*} [Field K] {k : ℕ}

theorem indicator_sdiff_add_inter (μ : ℕ) (I J : Finset (Fin (2 ^ k))) (x : Fin (2 ^ k)) :
    let U := univ.filter (fun z : Fin (2 ^ k) => μ < (binarySupport z).card) ∪
      (univ.filter (fun z : Fin (2 ^ k) => (binarySupport z).card = μ) ∩ (I \ J))
    (if x ∈ I \ U then (1 : ℝ) else 0) + (if x ∈ J ∩ U then 1 else 0) =
      (if x ∈ I then 1 else 0) *
          (1 - (if μ < (binarySupport x).card then 1 else 0) -
            (if (binarySupport x).card = μ then 1 else 0)) +
        (if (binarySupport x).card = μ then 1 else 0) *
          ((if x ∈ I then 1 else 0) * (if x ∈ J then 1 else 0)) +
        (if μ < (binarySupport x).card then 1 else 0) * (if x ∈ J then 1 else 0) := by
  intro U
  by_cases hI : x ∈ I <;> by_cases hJ : x ∈ J <;>
    by_cases hg : μ < (binarySupport x).card <;> by_cases he : (binarySupport x).card = μ <;>
    first
    | (exfalso; omega)
    | simp [U, hI, hJ, hg, he]

theorem subRank_upperTriangular_le (μ : ℕ) (I J : Finset (Fin (2 ^ k))) :
    (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ) ≤
      ∑ x, ((if x ∈ I then 1 else 0) *
          (1 - (if μ < (binarySupport x).card then 1 else 0) -
            (if (binarySupport x).card = μ then 1 else 0)) +
        (if (binarySupport x).card = μ then 1 else 0) *
          ((if x ∈ I then 1 else 0) * (if x ∈ J then 1 else 0)) +
        (if μ < (binarySupport x).card then 1 else 0) * (if x ∈ J then 1 else 0)) := by
  set U := univ.filter (fun z : Fin (2 ^ k) => μ < (binarySupport z).card) ∪
    (univ.filter (fun z : Fin (2 ^ k) => (binarySupport z).card = μ) ∩ (I \ J)) with hUdef
  have hU : ∀ x ∈ U, ∀ y ∉ U, kronPow !![(1 : K), 1; 0, 1] k x y = 0 := by
    intro x hx y hy
    rw [kronPow_upperTriangular_apply]
    split_ifs with hxy
    · exfalso
      apply hy
      have hc := Finset.card_le_card hxy
      simp only [hUdef, mem_union, mem_filter, mem_univ, true_and, mem_inter] at hx ⊢
      rcases hx with hx | ⟨hx, hxIJ⟩
      · exact Or.inl (lt_of_lt_of_le hx hc)
      · by_cases heq : binarySupport x = binarySupport y
        · rw [← binarySupport_injective heq]
          exact Or.inr ⟨hx, hxIJ⟩
        · left
          rw [← hx]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hxy, heq⟩)
    · rfl
  have h := subRank_le_of_zero_block (kronPow !![(1 : K), 1; 0, 1] k) I J U hU
  refine (Nat.cast_le.mpr h).trans_eq ?_
  rw [Nat.cast_add, card_eq_sum_indicator, card_eq_sum_indicator, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => indicator_sdiff_add_inter μ I J x

theorem bernoulliAvg_upperTriangular_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    bernoulliAvg a a (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) ≤
      a * 2 ^ k - a * (1 - a) * (k.choose (k / 2) : ℝ) := by
  refine (bernoulliAvg_mono ha0 ha1 ha0 ha1
    fun I J => subRank_upperTriangular_le (K := K) (k / 2) I J).trans_eq ?_
  rw [bernoulliAvg_sum]
  have hx : ∀ x : Fin (2 ^ k), bernoulliAvg a a (fun I J =>
      (if x ∈ I then (1 : ℝ) else 0) *
          (1 - (if k / 2 < (binarySupport x).card then 1 else 0) -
            (if (binarySupport x).card = k / 2 then 1 else 0)) +
        (if (binarySupport x).card = k / 2 then 1 else 0) *
          ((if x ∈ I then 1 else 0) * (if x ∈ J then 1 else 0)) +
        (if k / 2 < (binarySupport x).card then 1 else 0) * (if x ∈ J then 1 else 0)) =
      a - a * (1 - a) * (if (binarySupport x).card = k / 2 then 1 else 0) := by
    intro x
    rw [bernoulliAvg_add, bernoulliAvg_add, bernoulliAvg_mul_const, bernoulliAvg_const_mul,
      bernoulliAvg_const_mul, bernoulliAvg_mem_left, bernoulliAvg_mem_mul,
      bernoulliAvg_mem_right]
    split_ifs <;> ring
  refine (Finset.sum_congr rfl fun x _ => hx x).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, card_binarySupport_eq,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Count

section CentralBinomial

theorem sixteen_pow_le_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · have ih := ih hpos
      have h := Nat.succ_mul_centralBinom_succ n
      have e1 : n * (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) =
          4 * (2 * n + 1) ^ 2 * (4 * n * n.centralBinom ^ 2) := by
        calc n * (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2)
            = 4 * n * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
          _ = 4 * n * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
          _ = 4 * (2 * n + 1) ^ 2 * (4 * n * n.centralBinom ^ 2) := by ring
      have key : n * (n + 1) * 16 ^ (n + 1) ≤
          n * (n + 1) * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by
        rw [e1]
        calc n * (n + 1) * 16 ^ (n + 1) = 16 * (n * (n + 1)) * 16 ^ n := by ring
          _ ≤ 4 * (2 * n + 1) ^ 2 * 16 ^ n := by
              exact Nat.mul_le_mul_right _ (by nlinarith)
          _ ≤ 4 * (2 * n + 1) ^ 2 * (4 * n * n.centralBinom ^ 2) := by gcongr
      exact Nat.le_of_mul_le_mul_left key (by positivity)

theorem four_pow_le_choose_half_sq {k : ℕ} (hk : 1 ≤ k) :
    4 ^ k ≤ 4 * ((k + 1) / 2) * (k.choose (k / 2)) ^ 2 := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · have hn : 1 ≤ n := by omega
    have h2 : 2 * n / 2 = n := by omega
    have h3 : (2 * n + 1) / 2 = n := by omega
    rw [h2, h3, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    calc (4 ^ 2) ^ n = 16 ^ n := by norm_num
      _ ≤ 4 * n * n.centralBinom ^ 2 := sixteen_pow_le_centralBinom_sq hn
  · have h2 : (2 * n + 1) / 2 = n := by omega
    have h3 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    rw [h3, h2]
    have hc : (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have h := sixteen_pow_le_centralBinom_sq (show 1 ≤ n + 1 by omega)
    rw [hc] at h
    have h' : 4 * 4 ^ (2 * n + 1) ≤ 4 * (4 * (n + 1) * (2 * n + 1).choose n ^ 2) := by
      calc 4 * 4 ^ (2 * n + 1) = 16 ^ (n + 1) := by
            rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]
            ring
        _ ≤ 4 * (n + 1) * (2 * (2 * n + 1).choose n) ^ 2 := h
        _ = 4 * (4 * (n + 1) * (2 * n + 1).choose n ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h' (by norm_num)

theorem two_pow_le_two_mul_sqrt_mul_choose {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ k ≤ 2 * Real.sqrt ((k + 1) / 2 : ℕ) * (k.choose (k / 2) : ℝ) := by
  have h := four_pow_le_choose_half_sq hk
  generalize (k + 1) / 2 = m at h ⊢
  have hR : ((2 : ℝ) ^ k) ^ 2 ≤ (2 * Real.sqrt m * (k.choose (k / 2) : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), ← pow_mul, mul_comm k 2, pow_mul]
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast at this
    norm_num
    linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hR

end CentralBinomial

theorem upperTriangular_deficit {K : Type*} [Field K] (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    a * (1 - a) * (k.choose (k / 2) : ℝ) ≤
        a * 2 ^ k - bernoulliAvg a a
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) ∧
      (1 ≤ k → a * (1 - a) / (2 * Real.sqrt ((k + 1) / 2 : ℕ)) ≤
        a - bernoulliAvg a a
          (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k) := by
  have hE := bernoulliAvg_upperTriangular_le (K := K) (k := k) a ha0 ha1
  refine ⟨by linarith, fun hk => ?_⟩
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hsqrt : 0 < Real.sqrt ((k + 1) / 2 : ℕ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hc := two_pow_le_two_mul_sqrt_mul_choose hk
  have hnn : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h1 : a * (1 - a) / (2 * Real.sqrt ((k + 1) / 2 : ℕ)) ≤
      a * (1 - a) * (k.choose (k / 2) : ℝ) / 2 ^ k := by
    rw [div_le_div_iff₀ (mul_pos two_pos hsqrt) hpow]
    calc a * (1 - a) * 2 ^ k ≤
          a * (1 - a) * (2 * Real.sqrt ((k + 1) / 2 : ℕ) * (k.choose (k / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_left hc hnn
      _ = a * (1 - a) * (k.choose (k / 2) : ℝ) * (2 * Real.sqrt ((k + 1) / 2 : ℕ)) := by ring
  have h2 : a * (1 - a) * (k.choose (k / 2) : ℝ) / 2 ^ k ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k := by
    rw [div_le_iff₀ hpow, sub_mul, div_mul_cancel₀ _ hpow.ne']
    linarith
  exact h1.trans h2

end B0157
