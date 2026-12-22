module

public import B0039.Comparison.Expansion

@[expose] public section

namespace B0039

open Real

noncomputable section

section Words

variable {r : ℕ}

def cntN {s : ℕ} (w : Fin s → Option (Fin r)) : Fin r → ℕ := ∑ t, dOpt (w t)

theorem cntN_cons {s : ℕ} (x : Option (Fin r)) (w : Fin s → Option (Fin r)) :
    cntN (Fin.cons x w : Fin (s + 1) → Option (Fin r)) = dOpt x + cntN w := by
  unfold cntN
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem dOpt_apply_le (x : Option (Fin r)) (i : Fin r) : dOpt x i ≤ 1 := by
  cases x with
  | none => simp [dOpt]
  | some c =>
    simp only [dOpt]
    by_cases h : i = c
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]

theorem sum_dOpt_le (x : Option (Fin r)) : ∑ i, dOpt x i ≤ 1 := by
  cases x with
  | none => simp [dOpt]
  | some c => simp [dOpt]

theorem cntN_le {s : ℕ} (w : Fin s → Option (Fin r)) (i : Fin r) : cntN w i ≤ s := by
  unfold cntN
  rw [Finset.sum_apply]
  calc ∑ t, dOpt (w t) i ≤ ∑ _t : Fin s, 1 := Finset.sum_le_sum fun t _ => dOpt_apply_le _ _
    _ = s := by simp

theorem sum_cntN_le {s : ℕ} (w : Fin s → Option (Fin r)) : ∑ i, cntN w i ≤ s := by
  unfold cntN
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  calc ∑ t, ∑ i, dOpt (w t) i ≤ ∑ _t : Fin s, 1 := Finset.sum_le_sum fun t _ => sum_dOpt_le _
    _ = s := by simp

def toF {s : ℕ} (w : Fin s → Option (Fin r)) : Fin r → Fin (s + 1) := fun i =>
  ⟨cntN w i, Nat.lt_succ_of_le (cntN_le w i)⟩

theorem geom_half (N : ℕ) :
    ∑ j ∈ Finset.range N, ((2 : ℝ) ^ (j + 1))⁻¹ = 1 - ((2 : ℝ) ^ N)⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

theorem kraft_counts (n : ℕ) :
    ∑ γ : Fin r → Fin (n + 1), (2 : ℝ) ^ (-(∑ i, (((γ i : ℕ) : ℝ) + 1))) ≤ 1 := by
  have e : ∀ γ : Fin r → Fin (n + 1), (2 : ℝ) ^ (-(∑ i, (((γ i : ℕ) : ℝ) + 1))) =
      ∏ i, (2 : ℝ) ^ (-(((γ i : ℕ) : ℝ) + 1)) := by
    intro γ
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos two_pos]
  rw [Finset.sum_congr rfl fun γ _ => e γ,
    ← Fintype.prod_sum (fun (_ : Fin r) (g : Fin (n + 1)) => (2 : ℝ) ^ (-(((g : ℕ) : ℝ) + 1)))]
  refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun g _ =>
    (Real.rpow_pos_of_pos two_pos _).le) fun i _ => ?_
  show ∑ g : Fin (n + 1), (2 : ℝ) ^ (-(((g : ℕ) : ℝ) + 1)) ≤ 1
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 : ℝ) ^ (-((j : ℝ) + 1))) (n + 1)]
  have e2 : ∀ j ∈ Finset.range (n + 1), (2 : ℝ) ^ (-((j : ℝ) + 1)) = ((2 : ℝ) ^ (j + 1))⁻¹ := by
    intro j _
    rw [Real.rpow_neg two_pos.le, show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [Finset.sum_congr rfl e2, geom_half]
  have : 0 < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  linarith

def vS (r s : ℕ) (γ : Fin r → Fin (s + 1)) : ℝ :=
  ∑ w : Fin s → Option (Fin r), (∏ t, resW r (w t)) * if toF w = γ then 1 else 0

theorem vS_sum_mul (s : ℕ) (F : (Fin r → Fin (s + 1)) → ℝ) :
    ∑ γ, vS r s γ * F γ = ∑ w : Fin s → Option (Fin r), (∏ t, resW r (w t)) * F (toF w) := by
  unfold vS
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

theorem vS_nonneg (hr : 1 ≤ r) (s : ℕ) (γ : Fin r → Fin (s + 1)) : 0 ≤ vS r s γ :=
  Finset.sum_nonneg fun w _ => mul_nonneg (Finset.prod_nonneg fun t _ => resW_nonneg hr _)
    (by split_ifs <;> norm_num)

theorem sum_resW_prod (hr : 1 ≤ r) (s : ℕ) :
    ∑ w : Fin s → Option (Fin r), ∏ t, resW r (w t) = 1 :=
  sum_prod_one (fun _ => resW r) (fun _ => sum_resW hr)

theorem sum_vS (hr : 1 ≤ r) (s : ℕ) : ∑ γ, vS r s γ = 1 := by
  have h := vS_sum_mul (r := r) s (fun _ => 1)
  simp only [mul_one] at h
  rw [h, sum_resW_prod hr]

theorem vS_len (hr : 1 ≤ r) (s : ℕ) :
    ∑ γ, vS r s γ * ∑ i, ((γ i : ℕ) : ℝ) ≤ s := by
  rw [vS_sum_mul s (fun γ => ∑ i, ((γ i : ℕ) : ℝ))]
  calc ∑ w : Fin s → Option (Fin r), (∏ t, resW r (w t)) * ∑ i, (((toF w) i : ℕ) : ℝ)
      ≤ ∑ w : Fin s → Option (Fin r), (∏ t, resW r (w t)) * s := by
        refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun t _ => resW_nonneg hr _)
        have h := sum_cntN_le w
        have h2 : ∑ i, (((toF w) i : ℕ) : ℝ) = ((∑ i, cntN w i : ℕ) : ℝ) := by
          push_cast
          rfl
        rw [h2]
        exact_mod_cast h
    _ = s := by rw [← Finset.sum_mul, sum_resW_prod hr, one_mul]

end Words

section Walk

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

theorem resK_pow (P : Matrix Ω Ω ℝ) (s : ℕ) :
    (resK (r := r) (m := m) (k := k) P) ^ s =
      ∑ w : Fin s → Option (Fin r), (∏ t, resW r (w t)) • cellOp P (cntN w) := by
  induction s with
  | zero =>
    rw [pow_zero]
    simp [cntN, cellOp_zero]
  | succ s ih =>
    rw [pow_succ', ih]
    conv_rhs => rw [← (Fin.consEquiv (fun _ => Option (Fin r))).sum_comp, Fintype.sum_prod_type]
    unfold resK
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_mul_smul_comm, cellOp_mul, Fin.consEquiv_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, cntN_cons]

theorem vm_resK_pow (P : Matrix Ω Ω ℝ) (x : LSpace Ω r m k → ℝ) (s : ℕ)
    (q : LSpace Ω r m k) :
    vm x (resK P ^ s) q =
      ∑ γ : Fin r → Fin (s + 1), vS r s γ * vm x (cellOp P (fun i => (γ i : ℕ))) q := by
  rw [vS_sum_mul s (fun γ => vm x (cellOp P (fun i => (γ i : ℕ))) q), resK_pow, vm_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [vm_smul]
  rfl

theorem entropy_cellOp_row (P : Matrix Ω Ω ℝ) (γ : Fin r → ℕ) (p : LSpace Ω r m k) :
    entropy (cellOp P γ p) = entropy (prodK P γ p.1) := by
  unfold entropy cellOp
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single p.2]
  · simp
  · intro s' _ hs'
    simp [hs']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem entropy_vm_cellOp_le {ν : Ω → ℝ} (hν : IsLaw ν) {P : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hPν : IsStat ν P) {x : LSpace Ω r m k → ℝ} (hx : IsLaw x)
    (hxm : ∀ u, ∑ s, x (u, s) = resLaw ν u) (γ : Fin r → ℕ) :
    entropy (vm x (cellOp P γ)) ≤ entropy x + (∑ i, (γ i : ℝ)) * kEnt ν P := by
  have hK := isStoch_cellOp (m := m) (k := k) hP γ
  have h1 : entropy (vm x (cellOp P γ)) ≤ entropy x + ∑ p, x p * entropy (cellOp P γ p) :=
    entropy_vecMul_le hx fun p => ⟨fun q => hK.1 p q, hK.2 p⟩
  refine h1.trans ?_
  have e1 : ∑ p, x p * entropy (cellOp P γ p) =
      ∑ i, ∑ u : Fin r → Ω, resLaw ν u * entropy ((P ^ γ i) (u i)) := by
    simp only [entropy_cellOp_row, entropy_prodK_row hP]
    calc ∑ p : LSpace Ω r m k, x p * ∑ i, entropy ((P ^ γ i) (p.1 i))
        = ∑ u : Fin r → Ω, resLaw ν u * ∑ i, entropy ((P ^ γ i) (u i)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hxm u, Finset.sum_mul]
      _ = ∑ i, ∑ u : Fin r → Ω, resLaw ν u * entropy ((P ^ γ i) (u i)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
  have e2 : ∀ i, ∑ u : Fin r → Ω, resLaw ν u * entropy ((P ^ γ i) (u i)) = kEnt ν (P ^ γ i) := by
    intro i
    unfold resLaw kEnt
    exact sum_prod_coord (fun _ => ν) (fun _ => hν.2) i (fun y => entropy ((P ^ γ i) y))
  rw [e1, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_mul]
  have h3 : ∑ i, kEnt ν (P ^ γ i) ≤ ∑ i, (γ i : ℝ) * kEnt ν P :=
    Finset.sum_le_sum fun i _ => kEnt_pow_le hν.1 hP hPν (γ i)
  linarith

theorem block_bound {ν : Ω → ℝ} (hν : IsLaw ν) {P : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hPν : IsStat ν P) (hr : 1 ≤ r) {x : LSpace Ω r m k → ℝ} (hx : IsLaw x)
    (hxm : ∀ u, ∑ s, x (u, s) = resLaw ν u) (n : ℕ) :
    entropy (vm x (resK P ^ n)) ≤ entropy x + n * (1 + kEnt ν P) + r := by
  have ha := kEnt_nonneg hν.1 hP
  have hv : vm x (resK P ^ n) = fun q => ∑ γ ∈ (Finset.univ : Finset (Fin r → Fin (n + 1))),
      vS r n γ * vm x (cellOp P (fun i => (γ i : ℕ))) q := by
    funext q
    exact vm_resK_pow P x n q
  have hlaw : ∀ γ : Fin r → Fin (n + 1), IsLaw (vm x (cellOp P (fun i => (γ i : ℕ)))) :=
    fun γ => isLaw_vm hx (isStoch_cellOp hP _)
  rw [hv]
  refine (entropy_mix_le Finset.univ (fun γ _ => vS_nonneg hr n γ)
    (fun γ _ => hlaw γ)).trans ?_
  rw [Finset.sum_add_distrib]
  have hK := sum_negMulLog_le_kraft (Finset.univ : Finset (Fin r → Fin (n + 1)))
    (fun γ _ => vS_nonneg hr n γ) (fun γ => ∑ i, (((γ i : ℕ) : ℝ) + 1)) (kraft_counts n)
  rw [sum_vS hr, negMulLog_one, zero_div, zero_add] at hK
  have hl1 : ∑ γ : Fin r → Fin (n + 1), vS r n γ * ∑ i, (((γ i : ℕ) : ℝ) + 1) =
      ∑ γ : Fin r → Fin (n + 1), vS r n γ * ∑ i, ((γ i : ℕ) : ℝ) + r := by
    have e : ∀ γ : Fin r → Fin (n + 1), vS r n γ * ∑ i, (((γ i : ℕ) : ℝ) + 1) =
        vS r n γ * ∑ i, ((γ i : ℕ) : ℝ) + r * vS r n γ := by
      intro γ
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_vS hr, mul_one]
  have hlen := vS_len hr n
  have hcell : ∑ γ : Fin r → Fin (n + 1),
      vS r n γ * entropy (vm x (cellOp P (fun i => (γ i : ℕ)))) ≤
        entropy x + n * kEnt ν P := by
    calc ∑ γ : Fin r → Fin (n + 1), vS r n γ * entropy (vm x (cellOp P (fun i => (γ i : ℕ))))
        ≤ ∑ γ : Fin r → Fin (n + 1),
            vS r n γ * (entropy x + (∑ i, ((γ i : ℕ) : ℝ)) * kEnt ν P) :=
          Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (entropy_vm_cellOp_le hν hP hPν hx hxm _) (vS_nonneg hr n γ)
      _ = entropy x + (∑ γ : Fin r → Fin (n + 1), vS r n γ * ∑ i, ((γ i : ℕ) : ℝ)) *
            kEnt ν P := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, sum_vS hr, one_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun γ _ => by ring
      _ ≤ entropy x + n * kEnt ν P := by
          have := mul_le_mul_of_nonneg_right hlen ha
          linarith
  linarith

theorem entropy_vm_lampK_le (κ : (Fin r → Ω) → LampVal k) (hm : 1 ≤ m) {x : LSpace Ω r m k → ℝ}
    (hx : IsLaw x) : entropy (vm x (lampK κ)) ≤ entropy x + Real.logb 2 m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have e : vm x (lampK κ) = fun q => ∑ J ∈ (Finset.univ : Finset (Fin m)),
      (1 / (m : ℝ)) * vm x (lampOp κ J) q := by
    funext q
    unfold lampK
    rw [vm_sum]
    exact Finset.sum_congr rfl fun J _ => vm_smul _ _ _ _
  have h2 : ∀ J : Fin m, entropy (vm x (lampOp κ J)) ≤ entropy x := by
    intro J
    have h := entropy_map_le hx.1 (fun p : LSpace Ω r m k => (p.1, p.2 + Pi.single J (κ p.1)))
    have e2 : vm x (lampOp κ J) = fun b => ∑ a, x a *
        (if b = (a.1, a.2 + Pi.single J (κ a.1)) then 1 else 0) := rfl
    rw [e2]
    exact h
  have hmix := entropy_mix_le (Finset.univ : Finset (Fin m)) (c := fun _ => 1 / (m : ℝ))
    (p := fun J => vm x (lampOp κ J)) (fun J _ => hq)
    (fun J _ => isLaw_vm hx (isStoch_lampOp κ J))
  have h3 : ∀ J ∈ (Finset.univ : Finset (Fin m)), 1 / (m : ℝ) * entropy (vm x (lampOp κ J)) +
      negMulLog (1 / (m : ℝ)) / log 2 ≤
        1 / (m : ℝ) * entropy x + negMulLog (1 / (m : ℝ)) / log 2 := fun J _ => by
    have := mul_le_mul_of_nonneg_left (h2 J) hq
    linarith
  have hl : negMulLog (1 / (m : ℝ)) = Real.log m / m := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  have hfin : ∑ _J ∈ (Finset.univ : Finset (Fin m)),
      (1 / (m : ℝ) * entropy x + negMulLog (1 / (m : ℝ)) / log 2) =
        entropy x + Real.logb 2 m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hl, Real.logb]
    calc (m : ℝ) * (1 / m * entropy x + Real.log m / m / log 2)
        = (m * (1 / m)) * entropy x + (m * (1 / m)) * (Real.log m / log 2) := by ring
      _ = entropy x + Real.log m / log 2 := by rw [mul_one_div_cancel hm'.ne']; ring
  rw [e]
  exact hmix.trans ((Finset.sum_le_sum h3).trans (le_of_eq hfin))

def startLaw (ν : Ω → ℝ) : LSpace Ω r m k → ℝ := fun p =>
  resLaw ν p.1 * if p.2 = 0 then 1 else 0

omit [Fintype Ω] [DecidableEq Ω] in
theorem startLaw_marg (ν : Ω → ℝ) (u : Fin r → Ω) :
    ∑ s, startLaw (m := m) (k := k) ν (u, s) = resLaw ν u := by
  unfold startLaw
  simp

omit [DecidableEq Ω] in
theorem isLaw_startLaw {ν : Ω → ℝ} (hν : IsLaw ν) :
    IsLaw (startLaw (r := r) (m := m) (k := k) ν) := by
  refine ⟨fun p => mul_nonneg (resLaw_nonneg hν.1 _) (by split_ifs <;> norm_num), ?_⟩
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun u _ => startLaw_marg ν u]
  exact sum_resLaw hν.2

omit [DecidableEq Ω] in
theorem entropy_startLaw {ν : Ω → ℝ} (hν : IsLaw ν) :
    entropy (startLaw (r := r) (m := m) (k := k) ν) = r * entropy ν := by
  have h1 : entropy (startLaw (r := r) (m := m) (k := k) ν) = entropy (resLaw (r := r) ν) := by
    unfold entropy startLaw
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs
      simp [hs]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 := entropy_prodLaw (ι := Fin r) (A := Ω) (p := fun _ => ν) (fun _ => hν.2)
  calc entropy (resLaw (r := r) ν) = ∑ _i : Fin r, entropy ν := h2
    _ = r * entropy ν := by simp

theorem sum_vm_cellOp (P : Matrix Ω Ω ℝ) (x : LSpace Ω r m k → ℝ) (γ : Fin r → ℕ)
    (u' : Fin r → Ω) :
    ∑ s', vm x (cellOp P γ) (u', s') = ∑ u, (∑ s, x (u, s)) * prodK P γ u u' := by
  have e : ∀ p : LSpace Ω r m k, ∑ s' : Fin m → LampVal k,
      x p * (prodK P γ p.1 u' * if s' = p.2 then 1 else 0) = x p * prodK P γ p.1 u' := by
    intro p
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  calc ∑ s', vm x (cellOp P γ) (u', s')
      = ∑ p : LSpace Ω r m k, ∑ s' : Fin m → LampVal k,
          x p * (prodK P γ p.1 u' * if s' = p.2 then 1 else 0) := by
        unfold vm cellOp
        rw [Finset.sum_comm]
    _ = ∑ p : LSpace Ω r m k, x p * prodK P γ p.1 u' := Finset.sum_congr rfl fun p _ => e p
    _ = ∑ u, (∑ s, x (u, s)) * prodK P γ u u' := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]

theorem sum_vm_lampOp (κ : (Fin r → Ω) → LampVal k) (J : Fin m) (x : LSpace Ω r m k → ℝ)
    (u' : Fin r → Ω) : ∑ s', vm x (lampOp κ J) (u', s') = ∑ s, x (u', s) := by
  have e : ∀ p : LSpace Ω r m k, ∑ s' : Fin m → LampVal k,
      x p * (if ((u', s') : LSpace Ω r m k) = (p.1, p.2 + Pi.single J (κ p.1)) then 1 else 0) =
      if p.1 = u' then x p else 0 := by
    intro p
    by_cases h : p.1 = u'
    · rw [ite_eq_left h, Finset.sum_eq_single (p.2 + Pi.single J (κ p.1))]
      · rw [ite_eq_left (by rw [h]), mul_one]
      · intro s' _ hs'
        rw [ite_eq_right (fun hh => hs' (congrArg Prod.snd hh)), mul_zero]
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [ite_eq_right h]
      exact Finset.sum_eq_zero fun s' _ => by
        rw [ite_eq_right (fun hh => h (congrArg Prod.fst hh).symm), mul_zero]
  calc ∑ s', vm x (lampOp κ J) (u', s')
      = ∑ p : LSpace Ω r m k, ∑ s' : Fin m → LampVal k,
          x p * (if ((u', s') : LSpace Ω r m k) = (p.1, p.2 + Pi.single J (κ p.1))
            then 1 else 0) := by
        unfold vm lampOp
        rw [Finset.sum_comm]
    _ = ∑ p : LSpace Ω r m k, if p.1 = u' then x p else 0 := Finset.sum_congr rfl fun p _ => e p
    _ = ∑ s, x (u', s) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u']
        · simp
        · intro u _ hu
          simp [hu]
        · intro hh
          exact absurd (Finset.mem_univ _) hh

theorem sum_vm_resK {ν : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hPν : IsStat ν P) (hr : 1 ≤ r)
    {x : LSpace Ω r m k → ℝ} (hxm : ∀ u, ∑ s, x (u, s) = resLaw ν u) (u' : Fin r → Ω) :
    ∑ s', vm x (resK P) (u', s') = resLaw ν u' := by
  unfold resK
  simp only [vm_sum, vm_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_vm_cellOp, hxm, resLaw_prodK hPν]
  rw [← Finset.sum_mul, sum_resW hr, one_mul]

theorem sum_vm_lampK (κ : (Fin r → Ω) → LampVal k) (hm : 1 ≤ m) (x : LSpace Ω r m k → ℝ)
    (u' : Fin r → Ω) : ∑ s', vm x (lampK κ) (u', s') = ∑ s, x (u', s) := by
  have hm' : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  unfold lampK
  simp only [vm_sum, vm_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_vm_lampOp, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sum_vm_lazyK {ν : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hPν : IsStat ν P)
    (κ : (Fin r → Ω) → LampVal k) (hr : 1 ≤ r) (hm : 1 ≤ m) {x : LSpace Ω r m k → ℝ}
    (hxm : ∀ u, ∑ s, x (u, s) = resLaw ν u) (u' : Fin r → Ω) :
    ∑ s', vm x (lazyK (lampKernel P κ)) (u', s') = resLaw ν u' := by
  rw [lazy_eq P κ hr]
  simp only [vm_add, vm_smul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_vm_resK hPν hr hxm,
    sum_vm_lampK κ hm, hxm]
  ring

theorem sum_vm_pow {ν : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hPν : IsStat ν P)
    (κ : (Fin r → Ω) → LampVal k) (hr : 1 ≤ r) (hm : 1 ≤ m) (t : ℕ) (u : Fin r → Ω) :
    ∑ s, vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ t) (u, s) = resLaw ν u := by
  induction t generalizing u with
  | zero =>
    rw [pow_zero, vm_one]
    exact startLaw_marg ν u
  | succ t ih =>
    rw [pow_succ, ← vm_mul]
    exact sum_vm_lazyK hPν κ hr hm ih u

theorem geom_lamp0 (θ : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n - 1 - t) + (1 - θ) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n + 1 - 1 - t) =
        (1 - θ) * ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      have hx : n + 1 - 1 - t = n - 1 - t + 1 := by omega
      rw [hx, pow_succ]
      ring
    have e3 : n + 1 - 1 - n = 0 := by omega
    rw [e, e3, pow_zero, pow_succ]
    linear_combination (1 - θ) * ih

theorem geom_lamp (θ : ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n - 1 - t) * ((t : ℝ) * θ + 1) = n * θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n + 1 - 1 - t) * ((t : ℝ) * θ + 1) =
        (1 - θ) * ∑ t ∈ Finset.range n, θ * (1 - θ) ^ (n - 1 - t) * ((t : ℝ) * θ + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      have hx : n + 1 - 1 - t = n - 1 - t + 1 := by omega
      rw [hx, pow_succ]
      ring
    have e3 : n + 1 - 1 - n = 0 := by omega
    rw [e, ih, e3, pow_zero]
    push_cast
    ring

def lampW (θ : ℝ) (n i : ℕ) : ℝ := if i < n then θ * (1 - θ) ^ (n - 1 - i) else (1 - θ) ^ n

def branch (ν : Ω → ℝ) (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) (n i : ℕ) :
    LSpace Ω r m k → ℝ :=
  if i < n then
    vm (vm (vm (startLaw ν) (lazyK (lampKernel P κ) ^ i)) (lampK κ)) (resK P ^ (n - 1 - i))
  else vm (startLaw ν) (resK P ^ n)

theorem lampW_lt {θ : ℝ} {n i : ℕ} (h : i < n) : lampW θ n i = θ * (1 - θ) ^ (n - 1 - i) :=
  ite_eq_left h

theorem lampW_self (θ : ℝ) (n : ℕ) : lampW θ n n = (1 - θ) ^ n := ite_eq_right (lt_irrefl n)

theorem branch_lt (ν : Ω → ℝ) (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) {n i : ℕ}
    (h : i < n) : branch (m := m) ν P κ n i =
      vm (vm (vm (startLaw ν) (lazyK (lampKernel P κ) ^ i)) (lampK κ)) (resK P ^ (n - 1 - i)) :=
  ite_eq_left h

theorem branch_self (ν : Ω → ℝ) (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) (n : ℕ) :
    branch (m := m) ν P κ n n = vm (startLaw ν) (resK P ^ n) := ite_eq_right (lt_irrefl n)

theorem walk_entropy {ν : Ω → ℝ} (hν : IsLaw ν) {P : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hPν : IsStat ν P) (hr : 1 ≤ r) (hm : 1 ≤ m) (κ : (Fin r → Ω) → LampVal k) (N : ℕ) :
    ∀ n, n ≤ N → entropy (vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ n)) ≤
      r * entropy ν + n * (1 + kEnt ν P) +
        (n * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 (N + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hθ := thetaL_le hr
  have hθ0 := thetaL_pos hr
  have ha := kEnt_nonneg hν.1 hP
  have hM : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hLs : IsStoch (lazyK (lampKernel (m := m) P κ)) :=
    isStoch_lazyK (isStoch_lampKernel hP hr hm κ)
  have hRs := isStoch_resK (r := r) (m := m) (k := k) hP hr
  have hΛs := isStoch_lampK (m := m) κ hm
  have hρ := isLaw_startLaw (r := r) (m := m) (k := k) hν
  have hexp := pow_expand _ _ _ (1 - thetaL r) (thetaL r) (lazy_eq (m := m) P κ hr) n
  have hv : vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ n) = fun q =>
      ∑ i ∈ Finset.range (n + 1), lampW (thetaL r) n i * branch ν P κ n i q := by
    funext q
    rw [hexp, vm_add, vm_smul, vm_sum, Finset.sum_range_succ, lampW_self, branch_self]
    rw [add_comm ((1 - thetaL r) ^ n * vm (startLaw ν) (resK P ^ n) q)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [vm_smul, ← vm_mul, ← vm_mul, lampW_lt hi', branch_lt ν P κ hi']
  have hc0 : ∀ i ∈ Finset.range (n + 1), 0 ≤ lampW (thetaL r) n i := by
    intro i _
    unfold lampW
    split_ifs
    · exact mul_nonneg hθ0.le (pow_nonneg (by linarith) _)
    · exact pow_nonneg (by linarith) _
  have hlaw : ∀ i ∈ Finset.range (n + 1), IsLaw (branch (m := m) ν P κ n i) := by
    intro i _
    unfold branch
    split_ifs
    · exact isLaw_vm (isLaw_vm (isLaw_vm hρ (isStoch_pow hLs i)) hΛs) (isStoch_pow hRs _)
    · exact isLaw_vm hρ (isStoch_pow hRs _)
  rw [hv]
  refine (entropy_mix_le (Finset.range (n + 1)) hc0 hlaw).trans ?_
  rw [Finset.sum_add_distrib]
  have hsumT : ∑ t ∈ Finset.range n, lampW (thetaL r) n t = 1 - (1 - thetaL r) ^ n := by
    rw [Finset.sum_congr rfl fun t ht => lampW_lt (Finset.mem_range.1 ht)]
    have := geom_lamp0 (thetaL r) n
    linarith
  have hsum1 : ∑ i ∈ Finset.range (n + 1), lampW (thetaL r) n i = 1 := by
    rw [Finset.sum_range_succ, hsumT, lampW_self]
    ring
  have hlab : ∑ i ∈ Finset.range (n + 1), negMulLog (lampW (thetaL r) n i) / log 2 ≤
      Real.logb 2 (N + 1) := by
    refine (sum_negMulLog_le_logb_card _ hc0 hsum1).trans ?_
    rw [Finset.card_range]
    push_cast
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hstep : ∀ t ∈ Finset.range n,
      lampW (thetaL r) n t * entropy (branch (m := m) ν P κ n t) ≤
        lampW (thetaL r) n t * (r * entropy ν + ((n : ℝ) - 1) * (1 + kEnt ν P) +
          Real.logb 2 m + r) + (r + Real.logb 2 m + Real.logb 2 (N + 1)) *
            (thetaL r * (1 - thetaL r) ^ (n - 1 - t) * ((t : ℝ) * thetaL r + 1)) := by
    intro t ht
    have ht' := Finset.mem_range.1 ht
    rw [branch_lt ν P κ ht', lampW_lt ht']
    have hx1 := isLaw_vm hρ (isStoch_pow hLs t)
    have hx2 := isLaw_vm hx1 hΛs
    have hxm2 : ∀ u,
        ∑ s, vm (vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ t)) (lampK κ) (u, s) =
          resLaw ν u := by
      intro u
      rw [sum_vm_lampK κ hm]
      exact sum_vm_pow hPν κ hr hm t u
    have hb := block_bound hν hP hPν hr hx2 hxm2 (n - 1 - t)
    have hl := entropy_vm_lampK_le κ hm hx1
    have hi := ih t ht' (by omega)
    have hcast : ((n - 1 - t : ℕ) : ℝ) = (n : ℝ) - 1 - t := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcast] at hb
    have hc0' : 0 ≤ thetaL r * (1 - thetaL r) ^ (n - 1 - t) :=
      mul_nonneg hθ0.le (pow_nonneg (by linarith) _)
    have hbound : entropy (vm (vm (vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ t)) (lampK κ))
        (resK P ^ (n - 1 - t))) ≤ r * entropy ν + ((n : ℝ) - 1) * (1 + kEnt ν P) +
          Real.logb 2 m + r +
            ((t : ℝ) * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 (N + 1)) := by
      linarith
    calc thetaL r * (1 - thetaL r) ^ (n - 1 - t) *
          entropy (vm (vm (vm (startLaw (m := m) ν) (lazyK (lampKernel P κ) ^ t)) (lampK κ))
            (resK P ^ (n - 1 - t)))
        ≤ thetaL r * (1 - thetaL r) ^ (n - 1 - t) * (r * entropy ν +
            ((n : ℝ) - 1) * (1 + kEnt ν P) + Real.logb 2 m + r +
              ((t : ℝ) * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 (N + 1))) :=
          mul_le_mul_of_nonneg_left hbound hc0'
      _ = _ := by ring
  have hsT := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsumT,
    geom_lamp (thetaL r) n] at hsT
  have hlast : lampW (thetaL r) n n * entropy (branch (m := m) ν P κ n n) ≤
      (1 - thetaL r) ^ n * (r * entropy ν + n * (1 + kEnt ν P) + r) := by
    rw [lampW_self, branch_self]
    have hb := block_bound hν hP hPν hr hρ (startLaw_marg ν) n
    rw [entropy_startLaw hν] at hb
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
  rw [Finset.sum_range_succ (fun i => lampW (thetaL r) n i * entropy (branch (m := m) ν P κ n i)) n]
  have hcn1 : (1 - thetaL r) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hS0 : 0 ≤ 1 - (1 - thetaL r) ^ n := by linarith
  have k1 : (1 - (1 - thetaL r) ^ n) * Real.logb 2 m ≤ Real.logb 2 m := by
    have hc0' : 0 ≤ (1 - thetaL r) ^ n := pow_nonneg (by linarith) _
    have := mul_nonneg hc0' hM
    nlinarith
  have k2 : 0 ≤ (1 - (1 - thetaL r) ^ n) * (1 + kEnt ν P) := mul_nonneg hS0 (by linarith)
  linarith

omit [DecidableEq Ω] in
theorem vm_startLaw (ν : Ω → ℝ) (M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ)
    (q : LSpace Ω r m k) : vm (startLaw ν) M q = ∑ u, resLaw ν u * M (u, 0) q := by
  unfold vm startLaw
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp
  · intro s _ hs
    simp [hs]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [DecidableEq Ω] in
theorem incr_eq (ν : Ω → ℝ) (M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ)
    (z : Fin m → LampVal k) : incr M ν z = ∑ u', vm (startLaw ν) M (u', z) := by
  unfold incr
  simp only [vm_startLaw, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem incr_entropy {ν : Ω → ℝ} (hν : IsLaw ν) {P : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hPν : IsStat ν P) (hr : 1 ≤ r) (hm : 1 ≤ m) (κ : (Fin r → Ω) → LampVal k) {T : ℕ}
    (hT : 1 ≤ T) :
    entropy (incr (cesaro (lampKernel (m := m) P κ) T) ν) ≤ Real.logb 2 T + (r * entropy ν +
      T * (1 + kEnt ν P) + (T * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 (T + 1))) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (T : ℝ) ≠ 0 := hT'.ne'
  have hθ0 := thetaL_pos hr
  have ha := kEnt_nonneg hν.1 hP
  have hM : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm)
  have hT1 : 0 ≤ Real.logb 2 ((T : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hLs : IsStoch (lazyK (lampKernel (m := m) P κ)) :=
    isStoch_lazyK (isStoch_lampKernel hP hr hm κ)
  have hρ := isLaw_startLaw (r := r) (m := m) (k := k) hν
  have e : incr (cesaro (lampKernel (m := m) P κ) T) ν = fun z => ∑ h ∈ Finset.range T,
      (1 / (T : ℝ)) * ∑ u', vm (startLaw ν) (lazyK (lampKernel P κ) ^ (h + 1)) (u', z) := by
    funext z
    rw [incr_eq]
    simp only [vm_startLaw, cesaro_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  have hlaw : ∀ h ∈ Finset.range T, IsLaw (fun z : Fin m → LampVal k =>
      ∑ u', vm (startLaw ν) (lazyK (lampKernel P κ) ^ (h + 1)) (u', z)) := by
    intro h _
    have hl := isLaw_vm hρ (isStoch_pow hLs (h + 1))
    refine ⟨fun z => Finset.sum_nonneg fun u' _ => hl.1 _, ?_⟩
    show ∑ z, ∑ u', vm (startLaw ν) (lazyK (lampKernel P κ) ^ (h + 1)) (u', z) = 1
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact hl.2
  rw [e]
  refine (entropy_mix_le (Finset.range T) (fun h _ => by positivity) hlaw).trans ?_
  set Φ := (r : ℝ) * entropy ν + T * (1 + kEnt ν P) +
    (T * thetaL r + 1) * (r + Real.logb 2 m + Real.logb 2 (T + 1)) with hΦ
  have hb : ∀ h ∈ Finset.range T, entropy (fun z : Fin m → LampVal k =>
      ∑ u', vm (startLaw ν) (lazyK (lampKernel P κ) ^ (h + 1)) (u', z)) ≤ Φ := by
    intro h hh
    have hh' := Finset.mem_range.1 hh
    have h1 := entropy_marg_le (y := vm (startLaw (m := m) (k := k) ν)
      (lazyK (lampKernel P κ) ^ (h + 1))) (isLaw_vm hρ (isStoch_pow hLs (h + 1))).1
    have h2 := walk_entropy hν hP hPν hr hm κ T (h + 1) (by omega)
    have hcast : ((h + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hh'
    have h3 : ((h + 1 : ℕ) : ℝ) * (1 + kEnt ν P) ≤ T * (1 + kEnt ν P) :=
      mul_le_mul_of_nonneg_right hcast (by linarith)
    have h4 : ((h + 1 : ℕ) : ℝ) * thetaL r + 1 ≤ T * thetaL r + 1 := by
      have := mul_le_mul_of_nonneg_right hcast hθ0.le
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity :
      (0 : ℝ) ≤ r + Real.logb 2 m + Real.logb 2 (T + 1))
    exact h1.trans (by linarith)
  calc ∑ h ∈ Finset.range T, (1 / (T : ℝ) * entropy (fun z : Fin m → LampVal k =>
          ∑ u', vm (startLaw ν) (lazyK (lampKernel P κ) ^ (h + 1)) (u', z)) +
          negMulLog (1 / (T : ℝ)) / log 2)
      ≤ ∑ h ∈ Finset.range T, (1 / (T : ℝ) * Φ + negMulLog (1 / (T : ℝ)) / log 2) :=
        Finset.sum_le_sum fun h hh => by
          have := mul_le_mul_of_nonneg_left (hb h hh) (by positivity : (0 : ℝ) ≤ 1 / T)
          linarith
    _ = Real.logb 2 T + Φ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.negMulLog, Real.logb, one_div,
          Real.log_inv]
        field_simp
        ring

end Walk

end

end B0039
