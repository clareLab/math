module

public import B0014.Counting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace B0014

open Finset Filter Topology Statements

variable {n b m : ℕ}

def varCap (b j : ℕ) : ℕ := (8 * (b * j) - 9 * j) / 8

theorem sum_degree_eq (S : Scopes n b m) (J : Finset (Fin m)) :
    ∑ v ∈ vars S J, (J.filter fun i => v ∈ (S i).1).card = b * J.card := by
  calc ∑ v ∈ vars S J, (J.filter fun i => v ∈ (S i).1).card
      = ∑ v ∈ vars S J, ∑ i ∈ J, if v ∈ (S i).1 then 1 else 0 :=
        sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ i ∈ J, ∑ v ∈ vars S J, if v ∈ (S i).1 then 1 else 0 := sum_comm
    _ = ∑ _i ∈ J, b := by
        refine sum_congr rfl fun i hi => ?_
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 ?_, (S i).2]
        exact subset_biUnion_of_mem (fun i => (S i).1) hi
    _ = b * J.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem two_mul_card_vars_le (S : Scopes n b m) (J : Finset (Fin m)) :
    2 * (vars S J).card ≤ (boundary S J).card + b * J.card := by
  rw [← sum_degree_eq S J, boundary, card_filter, mul_comm 2, ← smul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have h1 : 0 < (J.filter fun i => v ∈ (S i).1).card := by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.1 hv
    exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, hvi⟩⟩
  split_ifs <;> omega

theorem boundary_ge (S : Scopes n b m) (J : Finset (Fin m))
    (h : 8 * (b * J.card) ≤ 8 * (vars S J).card + 9 * J.card) :
    ((b : ℝ) - 9 / 4) * J.card ≤ (boundary S J).card := by
  have h1 := two_mul_card_vars_le S J
  have h2 : (8 * (b * J.card) : ℝ) ≤ 8 * (vars S J).card + 9 * J.card := by exact_mod_cast h
  have h3 : (2 * (vars S J).card : ℝ) ≤ (boundary S J).card + b * J.card := by
    exact_mod_cast h1
  linarith

theorem mem_of_not_expanding (s : ℕ) (hbs : b * s ≤ n) (S : Scopes n b m)
    (hS : ¬ Expanding S s ((b : ℝ) - 9 / 4)) :
    S ∈ (Icc 1 s).biUnion fun j => (powersetCard j (univ : Finset (Fin m))).biUnion fun J =>
      (powersetCard (varCap b j) (univ : Finset (Fin n))).biUnion fun U =>
        univ.filter fun S : Scopes n b m => ∀ i ∈ J, (S i).1 ⊆ U := by
  simp only [Expanding, not_forall, not_le] at hS
  obtain ⟨J, hJ1, hJs, hlt⟩ := hS
  have hv : 8 * (vars S J).card + 9 * J.card < 8 * (b * J.card) := by
    by_contra hcon
    exact absurd (boundary_ge S J (not_lt.1 hcon)) (not_le.2 hlt)
  have hvt : (vars S J).card ≤ varCap b J.card := by
    unfold varCap
    omega
  have hbj : b * J.card ≤ b * s := Nat.mul_le_mul_left b hJs
  have htn : varCap b J.card ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    unfold varCap
    omega
  obtain ⟨U, hVU, hU⟩ := exists_superset_card_eq hvt htn
  refine mem_biUnion.2 ⟨J.card, mem_Icc.2 ⟨hJ1, hJs⟩, mem_biUnion.2 ⟨J,
    mem_powersetCard.2 ⟨subset_univ _, rfl⟩, mem_biUnion.2 ⟨U,
      mem_powersetCard.2 ⟨subset_univ _, hU⟩, mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩⟩⟩⟩
  exact (subset_biUnion_of_mem (fun i => (S i).1) hi).trans hVU

theorem card_forall_subset (J : Finset (Fin m)) (U : Finset (Fin n)) :
    (univ.filter fun S : Scopes n b m => ∀ i ∈ J, (S i).1 ⊆ U).card =
      U.card.choose b ^ J.card * n.choose b ^ (m - J.card) := by
  have h := card_pi_forall (β := {s : Finset (Fin n) // s.card = b}) J
    fun _ => univ.filter fun s => s.1 ⊆ U
  rw [prod_const, card_scope_subset, Fintype.card_finset_len, Fintype.card_fin] at h
  convert h using 2
  ext S
  simp only [mem_filter, mem_univ, true_and]

theorem natCard_not_expanding_le (s : ℕ) (hbs : b * s ≤ n) :
    Nat.card {S : Scopes n b m // ¬ Expanding S s ((b : ℝ) - 9 / 4)} ≤
      ∑ j ∈ Icc 1 s, m.choose j * (n.choose (varCap b j) *
        ((varCap b j).choose b ^ j * n.choose b ^ (m - j))) := by
  refine (natCard_le_of_imp (mem_of_not_expanding s hbs)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  calc _ ≤ ∑ j ∈ Icc 1 s, ∑ J ∈ powersetCard j (univ : Finset (Fin m)),
        ∑ U ∈ powersetCard (varCap b j) (univ : Finset (Fin n)),
          (univ.filter fun S : Scopes n b m => ∀ i ∈ J, (S i).1 ⊆ U).card :=
        card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le.trans
          (sum_le_sum fun J _ => card_biUnion_le))
    _ = ∑ j ∈ Icc 1 s, ∑ J ∈ powersetCard j (univ : Finset (Fin m)),
        ∑ U ∈ powersetCard (varCap b j) (univ : Finset (Fin n)),
          (varCap b j).choose b ^ j * n.choose b ^ (m - j) := by
        refine sum_congr rfl fun j _ => sum_congr rfl fun J hJ => sum_congr rfl fun U hU => ?_
        rw [card_forall_subset, (mem_powersetCard.1 hJ).2, (mem_powersetCard.1 hU).2]
    _ = _ := by
        refine sum_congr rfl fun j _ => ?_
        rw [sum_const, sum_const, card_powersetCard, card_powersetCard, card_univ, card_univ,
          Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul]

theorem term_ratio_le {t j : ℕ} (hj : j ≤ m) (ht : t ≤ n) (hbn : b ≤ n) :
    (t.choose b : ℝ) ^ j * n.choose b ^ (m - j) ≤ ((t : ℝ) / n) ^ (b * j) * n.choose b ^ m := by
  have hc : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hbn
  have h1 : (t.choose b : ℝ) ≤ ((t : ℝ) / n) ^ b * n.choose b := by
    have := choose_div_choose_le (b := b) ht
    rwa [div_le_iff₀ hc] at this
  calc (t.choose b : ℝ) ^ j * n.choose b ^ (m - j)
      ≤ (((t : ℝ) / n) ^ b * n.choose b) ^ j * n.choose b ^ (m - j) := by gcongr
    _ = ((t : ℝ) / n) ^ (b * j) * n.choose b ^ m := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]

theorem one_le_growth {M : ℝ} (hM : 1 ≤ M) (hb : 1 ≤ b) :
    1 ≤ Real.exp 1 * M * b * Real.exp b := by
  have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h2 : 1 ≤ Real.exp b := Real.one_le_exp (Nat.cast_nonneg b)
  have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h4 := one_le_mul_of_one_le_of_one_le h1 hM
  have h5 := one_le_mul_of_one_le_of_one_le h4 h3
  exact one_le_mul_of_one_le_of_one_le h5 h2

theorem term_le {j : ℕ} {M : ℝ} (hb : 3 ≤ b) (hM : 1 ≤ M) (hn : 0 < n)
    (hm : (m : ℝ) ≤ M * n) (hj : 1 ≤ j)
    (hjn : 2 * ((Real.exp 1 * M * b * Real.exp b) ^ 8 * b) * j ≤ n) :
    (m.choose j : ℝ) * n.choose (varCap b j) * ((varCap b j : ℝ) / n) ^ (b * j) ≤
      2 * ((Real.exp 1 * M * b * Real.exp b) ^ 8 * b) * j / n * (15 / 16) ^ j := by
  have hK : 1 ≤ Real.exp 1 * M * b * Real.exp b := one_le_growth hM (by omega)
  generalize hKdef : Real.exp 1 * M * b * Real.exp b = K at hK hjn ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : 3 * j ≤ b * j := Nat.mul_le_mul_right j hb
  have key : varCap b j + j + (j + 7) / 8 ≤ b * j := by
    unfold varCap
    omega
  obtain ⟨p, hp1, hjp, htj⟩ : ∃ p, 1 ≤ p ∧ j ≤ 8 * p ∧ varCap b j + j + p ≤ b * j :=
    ⟨(j + 7) / 8, by omega, by omega, key⟩
  generalize htdef : varCap b j = t at htj ⊢
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK
  have hbj0 : (0 : ℝ) ≤ b * j := by positivity
  have hbjn : (b * j : ℝ) ≤ n := by
    have h1 : (b * j : ℝ) ≤ K ^ 8 * b * j := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hK8
    linarith
  have htn : (t : ℝ) ≤ b * j := by exact_mod_cast (show t ≤ b * j by omega)
  have hy0 : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
  have hyz : (t : ℝ) / n ≤ b * j / n := div_le_div_of_nonneg_right htn hn'.le
  have hz1 : (b * j : ℝ) / n ≤ 1 := (div_le_one hn').2 hbjn
  have hA : (m.choose j : ℝ) * ((b * j : ℝ) / n) ^ j ≤ (Real.exp 1 * M * b) ^ j := by
    have h1 : (m.choose j : ℝ) ≤ (M * n) ^ j / j.factorial := by
      refine (Nat.choose_le_pow_div j m).trans ?_
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      gcongr
    have h2 : (j : ℝ) ^ j / j.factorial ≤ Real.exp j :=
      Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j
    have h3 : (M * n) ^ j / j.factorial * ((b * j : ℝ) / n) ^ j =
        (M * b) ^ j * ((j : ℝ) ^ j / j.factorial) := by
      have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
      have e : (M * n) * ((b * j : ℝ) / n) = M * b * j := by field_simp
      rw [div_mul_eq_mul_div, ← mul_pow, e, mul_pow, mul_div_assoc]
    have h4 : Real.exp j = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    calc (m.choose j : ℝ) * ((b * j : ℝ) / n) ^ j
        ≤ (M * n) ^ j / j.factorial * ((b * j : ℝ) / n) ^ j := by gcongr
      _ = (M * b) ^ j * ((j : ℝ) ^ j / j.factorial) := h3
      _ ≤ (M * b) ^ j * Real.exp j := by gcongr
      _ = (Real.exp 1 * M * b) ^ j := by rw [h4]; ring
  have hB : (n.choose t : ℝ) * ((t : ℝ) / n) ^ t ≤ Real.exp b ^ j := by
    have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t / t.factorial := Nat.choose_le_pow_div t n
    have h2 : (n : ℝ) ^ t / t.factorial * ((t : ℝ) / n) ^ t = (t : ℝ) ^ t / t.factorial := by
      have hf : (t.factorial : ℝ) ≠ 0 := by positivity
      rw [div_pow]
      field_simp
    calc (n.choose t : ℝ) * ((t : ℝ) / n) ^ t
        ≤ (n : ℝ) ^ t / t.factorial * ((t : ℝ) / n) ^ t := by gcongr
      _ = (t : ℝ) ^ t / t.factorial := h2
      _ ≤ Real.exp t := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg t) t
      _ ≤ Real.exp (b * j) := Real.exp_le_exp.2 htn
      _ = Real.exp b ^ j := by rw [mul_comm, Real.exp_nat_mul]
  have hC : ((t : ℝ) / n) ^ (b * j - t) ≤ ((b * j : ℝ) / n) ^ j * ((b * j : ℝ) / n) ^ p := by
    rw [← pow_add]
    calc ((t : ℝ) / n) ^ (b * j - t) ≤ ((t : ℝ) / n) ^ (j + p) :=
          pow_le_pow_of_le_one hy0 (hyz.trans hz1) (by omega)
      _ ≤ ((b * j : ℝ) / n) ^ (j + p) := by gcongr
  have hsplit : ((t : ℝ) / n) ^ (b * j) = ((t : ℝ) / n) ^ t * ((t : ℝ) / n) ^ (b * j - t) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have hKp : K ^ j ≤ (K ^ 8) ^ p := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hK hjp
  have hx0 : (0 : ℝ) ≤ K ^ 8 * b * j / n := by positivity
  have hx2 : K ^ 8 * b * j / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn']
    linarith
  have hxp : (K ^ 8 * b * j / n) ^ p ≤ K ^ 8 * b * j / n * 2 * (15 / 16) ^ j := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h4 : (1 / 2 : ℝ) ^ (q + 1) ≤ (15 / 16) ^ j := by
      calc (1 / 2 : ℝ) ^ (q + 1) ≤ ((15 / 16) ^ 8) ^ (q + 1) := by gcongr; norm_num
        _ = (15 / 16) ^ (8 * (q + 1)) := by rw [← pow_mul]
        _ ≤ (15 / 16) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjp
    calc (K ^ 8 * b * j / n) ^ (q + 1) = K ^ 8 * b * j / n * (K ^ 8 * b * j / n) ^ q := by
          rw [pow_succ']
      _ ≤ K ^ 8 * b * j / n * (1 / 2) ^ q := by gcongr
      _ = K ^ 8 * b * j / n * 2 * (1 / 2) ^ (q + 1) := by rw [pow_succ]; ring
      _ ≤ K ^ 8 * b * j / n * 2 * (15 / 16) ^ j := by gcongr
  have hz0 : (0 : ℝ) ≤ (b * j : ℝ) / n := by positivity
  calc (m.choose j : ℝ) * n.choose t * ((t : ℝ) / n) ^ (b * j)
      = ((n.choose t : ℝ) * ((t : ℝ) / n) ^ t) *
          ((m.choose j : ℝ) * ((t : ℝ) / n) ^ (b * j - t)) := by rw [hsplit]; ring
    _ ≤ Real.exp b ^ j * ((m.choose j : ℝ) *
          (((b * j : ℝ) / n) ^ j * ((b * j : ℝ) / n) ^ p)) :=
        mul_le_mul hB (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
          (by positivity)
    _ = ((m.choose j : ℝ) * ((b * j : ℝ) / n) ^ j) * Real.exp b ^ j *
          ((b * j : ℝ) / n) ^ p := by ring
    _ ≤ (Real.exp 1 * M * b) ^ j * Real.exp b ^ j * ((b * j : ℝ) / n) ^ p := by gcongr
    _ = K ^ j * ((b * j : ℝ) / n) ^ p := by rw [← hKdef]; ring
    _ ≤ (K ^ 8) ^ p * ((b * j : ℝ) / n) ^ p := by gcongr
    _ = (K ^ 8 * b * j / n) ^ p := by rw [← mul_pow]; ring
    _ ≤ K ^ 8 * b * j / n * 2 * (15 / 16) ^ j := hxp
    _ = 2 * (K ^ 8 * b) * j / n * (15 / 16) ^ j := by ring

theorem sum_mul_geom (N : ℕ) :
    ∑ j ∈ range N, (j : ℝ) * (15 / 16) ^ j + (15 / 16) ^ N * (16 * N + 240) = 240 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    push_cast
    linear_combination ih

theorem sum_Icc_mul_geom_le (s : ℕ) : ∑ j ∈ Icc 1 s, (j : ℝ) * (15 / 16) ^ j ≤ 240 := by
  have h := sum_mul_geom (s + 1)
  have h1 : ∑ j ∈ Icc 1 s, (j : ℝ) * (15 / 16) ^ j ≤
      ∑ j ∈ range (s + 1), (j : ℝ) * (15 / 16) ^ j := by
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  have h2 : (0 : ℝ) ≤ (15 / 16) ^ (s + 1) * (16 * ((s + 1 : ℕ) : ℝ) + 240) := by positivity
  linarith

theorem bad_count_le {s : ℕ} {M : ℝ} (hb : 3 ≤ b) (hM : 1 ≤ M) (hn : 0 < n) (hbn : b ≤ n)
    (hm : (m : ℝ) ≤ M * n)
    (hs : 2 * ((Real.exp 1 * M * b * Real.exp b) ^ 8 * b) * s ≤ n) :
    (Nat.card {S : Scopes n b m // ¬ Expanding S s ((b : ℝ) - 9 / 4)} : ℝ) ≤
      480 * ((Real.exp 1 * M * b * Real.exp b) ^ 8 * b) / n * Nat.card (Scopes n b m) := by
  have hK : 1 ≤ Real.exp 1 * M * b * Real.exp b := one_le_growth hM (by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbA : (b : ℝ) ≤ (Real.exp 1 * M * b * Real.exp b) ^ 8 * b :=
    le_mul_of_one_le_left (Nat.cast_nonneg b) (one_le_pow₀ hK)
  have hbs : b * s ≤ n := by
    have h1 : ((b * s : ℕ) : ℝ) ≤ n := by
      push_cast
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      nlinarith
    exact_mod_cast h1
  have h1 : (Nat.card {S : Scopes n b m // ¬ Expanding S s ((b : ℝ) - 9 / 4)} : ℝ) ≤
      ∑ j ∈ Icc 1 s, (m.choose j : ℝ) * (n.choose (varCap b j) *
        ((varCap b j).choose b ^ j * n.choose b ^ (m - j))) := by
    exact_mod_cast natCard_not_expanding_le s hbs
  rw [card_scopes]
  refine h1.trans ?_
  set A := (Real.exp 1 * M * b * Real.exp b) ^ 8 * b with hAdef
  have hA0 : 0 < A := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  calc ∑ j ∈ Icc 1 s, (m.choose j : ℝ) * (n.choose (varCap b j) *
        ((varCap b j).choose b ^ j * n.choose b ^ (m - j)))
      ≤ ∑ j ∈ Icc 1 s, 2 * A * j / n * (15 / 16) ^ j * (n.choose b : ℝ) ^ m := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_Icc] at hj
        rcases le_or_gt j m with hjm | hjm
        · have htn : varCap b j ≤ n := by
            have : b * j ≤ b * s := Nat.mul_le_mul_left b hj.2
            unfold varCap
            omega
          have hjn : 2 * A * j ≤ n := by
            have : (j : ℝ) ≤ s := by exact_mod_cast hj.2
            nlinarith
          have h2 := term_ratio_le (m := m) (b := b) (j := j) hjm htn hbn
          have h3 := term_le (m := m) hb hM hn hm hj.1 hjn
          rw [← hAdef] at h3
          calc (m.choose j : ℝ) * (n.choose (varCap b j) *
                ((varCap b j).choose b ^ j * n.choose b ^ (m - j)))
              ≤ (m.choose j : ℝ) * (n.choose (varCap b j) *
                (((varCap b j : ℝ) / n) ^ (b * j) * n.choose b ^ m)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
                  (by positivity)
            _ = ((m.choose j : ℝ) * n.choose (varCap b j) * ((varCap b j : ℝ) / n) ^ (b * j)) *
                (n.choose b : ℝ) ^ m := by ring
            _ ≤ 2 * A * j / n * (15 / 16) ^ j * (n.choose b : ℝ) ^ m := by gcongr
        · rw [Nat.choose_eq_zero_of_lt hjm, Nat.cast_zero, zero_mul]
          positivity
    _ = 2 * A / n * (∑ j ∈ Icc 1 s, (j : ℝ) * (15 / 16) ^ j) * (n.choose b : ℝ) ^ m := by
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun j _ => ?_
        ring
    _ ≤ 2 * A / n * 240 * (n.choose b : ℝ) ^ m := by
        gcongr
        exact sum_Icc_mul_geom_le s
    _ = 480 * A / n * ((n.choose b ^ m : ℕ) : ℝ) := by push_cast; ring

theorem expansion (b : ℕ) (hb : 3 ≤ b) (α : ℝ) (hα : 0 < α) :
    ∃ γ : ℝ, 0 < γ ∧ γ * b ≤ 1 ∧
      WithHighProb (fun n => Scopes n b (clauseCount α n)) fun n S =>
        Expanding S ⌊γ * n⌋₊ ((b : ℝ) - 9 / 4) := by
  have hM : 1 ≤ max 1 α := le_max_left 1 α
  have hαM : α ≤ max 1 α := le_max_right 1 α
  have hK : 1 ≤ Real.exp 1 * max 1 α * b * Real.exp b := one_le_growth hM (by omega)
  have hbA : (b : ℝ) ≤ (Real.exp 1 * max 1 α * b * Real.exp b) ^ 8 * b :=
    le_mul_of_one_le_left (Nat.cast_nonneg b) (one_le_pow₀ hK)
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  set A := (Real.exp 1 * max 1 α * b * Real.exp b) ^ 8 * b with hAdef
  have hA0 : 0 < A := by linarith
  refine ⟨1 / (2 * A), by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  · refine withHighProb_of_bad (fun n => 480 * A / n)
      (tendsto_const_div_atTop_nhds_zero_nat _) ?_
    filter_upwards [eventually_ge_atTop (max 1 b)] with n hn
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have hbn : b ≤ n := le_of_max_le_right hn
    have hm : (clauseCount α n : ℝ) ≤ max 1 α * n :=
      (Nat.floor_le (by positivity)).trans (by gcongr)
    have hs : 2 * A * ⌊1 / (2 * A) * n⌋₊ ≤ n := by
      have h0 : (0 : ℝ) ≤ 1 / (2 * A) * n := by positivity
      have h1 := Nat.floor_le h0
      calc 2 * A * ⌊1 / (2 * A) * n⌋₊ ≤ 2 * A * (1 / (2 * A) * n) := by gcongr
        _ = n := by field_simp
    exact bad_count_le (m := clauseCount α n) hb hM hn1 hbn hm hs

end B0014
