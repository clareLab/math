module

public import B0170.Qubit.Entropy

@[expose] public section

namespace B0170

open B0047

def expoM (K : Finset (Fin 4)) : ℕ := 2 - min K.card 2

theorem expoM_ent : ∀ K : Finset (Fin 4),
    (expoM ∅ : ℤ) - expoM Kᶜ - expoM K = ((min K.card (4 - K.card) : ℕ) : ℤ) := by
  decide +kernel

theorem expoM_empty : expoM ∅ = 2 := rfl

def PR (x : ProductRegister → Fin 2) : Prop :=
  (∀ c, P152 fun r => x (.inl (c, r))) ∧
    (∀ m, f4Code (symbols fun r => x (.inr (.inl (m, r))))) ∧
    ∀ p, pairCode fun r => x (.inr (.inr (p, r)))

instance decPR : DecidablePred PR := fun x =>
  inferInstanceAs (Decidable ((∀ c, P152 fun r => x (.inl (c, r))) ∧
    (∀ m, f4Code (symbols fun r => x (.inr (.inl (m, r))))) ∧
    ∀ p, pairCode fun r => x (.inr (.inr (p, r)))))

theorem PR_zero : PR 0 :=
  ⟨fun _ => P152_zero, fun _ => f4Code_zero, fun _ => pairCode_zero⟩

theorem PR_sub (x y : ProductRegister → Fin 2) (hx : PR x) (hy : PR y) : PR (x - y) :=
  ⟨fun c => P152_sub _ _ (hx.1 c) (hy.1 c), fun m => f4Code_sub (hx.2.1 m) (hy.2.1 m),
    fun p => pairCode_sub (hx.2.2 p) (hy.2.2 p)⟩

noncomputable def αR : ℝ := α152 ^ 160 * (1 / 4) ^ 35 * ((Real.sqrt 2)⁻¹ ^ 2) ^ 21

theorem αR_sq : αR ^ 2 * (2 : ℝ) ^ (160 * 74 + (35 * 4 + 21 * 2)) = 1 := by
  have h2 : ((Real.sqrt 2)⁻¹ ^ 2) = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have e : (2 : ℝ) ^ (160 * 74 + (35 * 4 + 21 * 2)) =
      ((2 : ℝ) ^ 74) ^ 160 * (2 ^ 4) ^ 35 * (2 ^ 2) ^ 21 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 160 * 74 + (35 * 4 + 21 * 2) = 74 * 160 + 4 * 35 + 2 * 21 from rfl]
  have hα := α152_sq
  rw [e, αR, h2]
  generalize (2 : ℝ) ^ 74 = T at hα ⊢
  calc _
      = (α152 ^ 2 * T) ^ 160 * ((1 / 4 : ℝ) ^ 2 * 2 ^ 4) ^ 35 *
          ((1 / 2 : ℝ) ^ 2 * 2 ^ 2) ^ 21 := by ring
    _ = 1 := by rw [hα]; norm_num

theorem prod_eq_ite {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (a : ℂ)
    (f : ι → ℂ) (hf : ∀ i, f i = if p i then a else 0) :
    ∏ i, f i = if ∀ i, p i then a ^ Fintype.card ι else 0 := by
  rw [Finset.prod_congr rfl fun i _ => hf i, Fintype.prod_ite_zero, Finset.prod_const,
    Finset.card_univ]

theorem productState_eq : productState = codeState PR αR := by
  funext x
  have h1 := prod_eq_ite (fun c : Fin 160 => P152 fun r => x (.inl (c, r))) _ _
    fun c => congrFun state152_eq fun r => x (.inl (c, r))
  have h2 := prod_eq_ite (fun m : Fin 35 => f4Code (symbols fun r => x (.inr (.inl (m, r))))) _
    _ fun m => f4MdsAmp_eq fun r => x (.inr (.inl (m, r)))
  have h3 := prod_eq_ite (fun p : Fin 21 => pairCode fun r => x (.inr (.inr (p, r)))) _ _
    fun p => prod_pair_ghzAmp fun r => x (.inr (.inr (p, r)))
  show (∏ c : Fin 160, state152 fun r => x (.inl (c, r))) *
      (∏ m : Fin 35, f4MdsAmp fun s => (x (.inr (.inl (m, s, 0))), x (.inr (.inl (m, s, 1))))) *
      (∏ p : Fin 21, ∏ b : Fin 2, ghzAmp fun s => x (.inr (.inr (p, s, b)))) =
      if PR x then (αR : ℂ) else 0
  rw [h1, h2, h3]
  simp only [Fintype.card_fin]
  by_cases hA : ∀ c : Fin 160, P152 fun r => x (.inl (c, r))
  · by_cases hB : ∀ m : Fin 35, f4Code (symbols fun r => x (.inr (.inl (m, r))))
    · by_cases hC : ∀ p : Fin 21, pairCode fun r => x (.inr (.inr (p, r)))
      · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC,
          ite_eq_left (show PR x from ⟨hA, hB, hC⟩)]
        simp only [αR, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      · rw [ite_eq_right hC, ite_eq_right (fun h : PR x => hC h.2.2), mul_zero]
    · rw [ite_eq_right hB, ite_eq_right (fun h : PR x => hB h.2.1), mul_zero, zero_mul]
  · rw [ite_eq_right hA, ite_eq_right (fun h : PR x => hA h.1), zero_mul, zero_mul]

theorem f4Code_vanish' (K : Finset (Fin 4)) :
    (Finset.univ.filter fun y : Fin 4 × Fin 2 → Fin 2 =>
      f4Code (symbols y) ∧ ∀ r, r.1 ∈ K → y r = 0).card = 2 ^ (2 * expoM K) :=
  f4Code_vanish K

theorem countR (V' : Site5 → Prop) [DecidablePred V'] (p : (ProductRegister → Fin 2) → Prop)
    [DecidablePred p] (hp : ∀ x, p x ↔ PR x ∧ ∀ i, V' (productPlace i) → x i = 0) :
    (Finset.univ.filter p).card =
      2 ^ ((∑ _c : Fin 160, ∑ j, 2 * expo5 j (Finset.univ.filter fun s => V' (place5 j s))) +
        ((∑ m : Fin 35, 2 * expoM (Finset.univ.filter fun s => V' (quad35 m s))) +
          ∑ q : Fin 21, 2 * expoG (Finset.univ.filter fun s => V' (pair21 q s)))) := by
  refine (card_vanish_sum (fun y : Fin 160 × Reg152 → Fin 2 => ∀ c, P152 fun r => y (c, r))
      (fun z : (Fin 35 × Fin 4 × Fin 2) ⊕ (Fin 21 × Fin 2 × Fin 2) → Fin 2 =>
        (∀ m, f4Code (symbols fun r => z (.inl (m, r)))) ∧
          ∀ q, pairCode fun r => z (.inr (q, r)))
      (fun i => V' (productPlace i)) p (fun x => (hp x).trans Iff.rfl)).trans ?_
  rw [pow_add]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (card_vanish_curry_prod (fun _ => P152) (fun a => V' (productPlace (.inl a))) _
      fun _ => Iff.rfl).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    exact count152 (fun r => V' (place5 r.1 r.2)) _ fun _ => Iff.rfl
  · refine (card_vanish_sum (fun y : Fin 35 × Fin 4 × Fin 2 → Fin 2 =>
        ∀ m, f4Code (symbols fun r => y (m, r)))
      (fun z : Fin 21 × Fin 2 × Fin 2 → Fin 2 => ∀ q, pairCode fun r => z (q, r))
      (fun b => V' (productPlace (.inr b))) _ fun _ => Iff.rfl).trans ?_
    rw [pow_add]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine (card_vanish_curry_prod (fun _ y => f4Code (symbols y))
        (fun a => V' (productPlace (.inr (.inl a)))) _ fun _ => Iff.rfl).trans
        (Finset.prod_congr rfl fun m _ => ?_)
      rw [← f4Code_vanish']
      exact card_filter_iff fun y => by simp [productPlace, Prod.forall]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine (card_vanish_curry_prod (fun _ => pairCode)
        (fun a => V' (productPlace (.inr (.inr a)))) _ fun _ => Iff.rfl).trans
        (Finset.prod_congr rfl fun q _ => ?_)
      rw [← pairCode2_vanish]
      exact card_filter_iff fun y => by simp [productPlace, Prod.forall]

def regsM (U : Finset Site5) (m : Fin 35) : Finset (Fin 4) :=
  Finset.univ.filter fun s => quad35 m s ∈ U

def regsP (U : Finset Site5) (q : Fin 21) : Finset (Fin 2) :=
  Finset.univ.filter fun s => pair21 q s ∈ U

def RNat (U : Finset Site5) : ℕ :=
  ∑ m, min (regsM U m).card (4 - (regsM U m).card) + ∑ q, ghzI (regsP U q)

def RByCard (k : ℕ) : ℕ := [0, 26, 50, 64, 64, 50, 26, 0].getD k 0

theorem RNat_eq : ∀ U : Finset Site5, RNat U = RByCard U.card := by
  decide +kernel

theorem N_R_card : (Finset.univ.filter PR).card = 2 ^ (160 * 74 + (35 * 4 + 21 * 2)) := by
  have h := countR (fun _ => False) PR fun x => by simp
  have e4 : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  have e2 : (Finset.univ.filter fun _ : Fin 2 => False) = ∅ := by simp
  simp only [e4, e2] at h
  rw [h]
  decide +kernel

theorem sum_norm_sq_productState : ∑ x, ‖productState x‖ ^ 2 = 1 := by
  rw [productState_eq, sum_norm_sq_codeState, N_R_card, Nat.cast_pow, Nat.cast_ofNat]
  exact αR_sq

theorem bulkBase4_productState (U : Finset Site5) :
    bulkBase4 productPlace productState U = 160 * h5Nat U + RNat U := by
  have hα : αR ^ 2 * ((Finset.univ.filter PR).card : ℝ) = 1 := by
    rw [N_R_card, Nat.cast_pow, Nat.cast_ofNat]
    exact αR_sq
  set K := Finset.univ.filter fun r : ProductRegister => productPlace r ∈ U with hK
  have hN := countR (fun _ => False) PR fun x => by simp
  have hIn := countR (fun v => v ∉ U) (fun x => PR x ∧ ∀ i, i ∉ K → x i = 0)
    fun x => and_congr_right fun _ => forall_congr' fun i => imp_congr_left (by simp [hK])
  have hOut := countR (fun v => v ∈ U) (fun x => PR x ∧ ∀ i ∈ K, x i = 0)
    fun x => and_congr_right fun _ => forall_congr' fun i => imp_congr_left (by simp [hK])
  have h := entropy_div_log PR_zero PR_sub αR hα K (by norm_num) hN hIn hOut
  have e4 : (Finset.univ.filter fun _ : Fin 4 => False) = ∅ := by simp
  have e2 : (Finset.univ.filter fun _ : Fin 2 => False) = ∅ := by simp
  have c5 : ∀ j, (Finset.univ.filter fun s => place5 j s ∉ U) = (regs5 U j)ᶜ := by
    intro j
    ext s
    simp [regs5]
  have cM : ∀ m, (Finset.univ.filter fun s => quad35 m s ∉ U) = (regsM U m)ᶜ := by
    intro m
    ext s
    simp [regsM]
  have cP : ∀ q, (Finset.univ.filter fun s => pair21 q s ∉ U) = (regsP U q)ᶜ := by
    intro q
    ext s
    simp [regsP]
  have r5 : ∀ j, (Finset.univ.filter fun s => place5 j s ∈ U) = regs5 U j := fun _ => rfl
  have rM : ∀ m, (Finset.univ.filter fun s => quad35 m s ∈ U) = regsM U m := fun _ => rfl
  have rP : ∀ q, (Finset.univ.filter fun s => pair21 q s ∈ U) = regsP U q := fun _ => rfl
  simp only [e4, e2, c5, cM, cP, r5, rM, rP, Nat.cast_ofNat] at h
  unfold bulkBase4
  rw [← hK, productState_eq, log_four, show (2 : ℝ) * Real.log 2 = Real.log 2 * 2 from mul_comm _ _,
    ← div_div, h]
  have k1 : ∑ j : Fin 19, ((expo5 j ∅ : ℝ) - expo5 j (regs5 U j)ᶜ - expo5 j (regs5 U j)) =
      h5Nat U := by
    rw [h5Nat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact_mod_cast expo5_ent j (regs5 U j)
  have k2 : ∑ m : Fin 35, ((expoM ∅ : ℝ) - expoM (regsM U m)ᶜ - expoM (regsM U m)) =
      ∑ m : Fin 35, ((min (regsM U m).card (4 - (regsM U m).card) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact_mod_cast expoM_ent (regsM U m)
  have k3 : ∑ q : Fin 21, ((1 : ℝ) - expoG (regsP U q)ᶜ - expoG (regsP U q)) =
      ∑ q : Fin 21, (ghzI (regsP U q) : ℝ) :=
    Finset.sum_congr rfl fun q _ => expoG_ghzI (regsP U q)
  simp only [Finset.sum_sub_distrib] at k1 k2 k3
  rw [RNat]
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    expoG_empty] at *
  push_cast at *
  linarith

end B0170
