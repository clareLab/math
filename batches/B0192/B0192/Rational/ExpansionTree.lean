module

public import B0192.Rational.Series

@[expose] public section

namespace B0192

noncomputable section

open NatOrdinal RationalTerm

variable {V : Type*} [Group V] (γ : MulAut V)

def liftTerm (c : RationalTerm V) :
    RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ) :=
  c.mapUnits SemidirectProduct.inl

def shiftUnit (n : ℤ) : V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ :=
  SemidirectProduct.inr (Multiplicative.ofAdd n)

theorem conjHom_shiftUnit_comp_inl (n : ℤ) :
    (conjHom (shiftUnit γ n)).comp SemidirectProduct.inl =
      SemidirectProduct.inl.comp (γ ^ n).toMonoidHom := by
  refine MonoidHom.ext fun v => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, conjHom_apply, shiftUnit, ← map_inv,
    ← SemidirectProduct.inl_aut, zpowersHom_apply, toAdd_ofAdd]
  rfl

theorem liftTerm_conj (c : RationalTerm V) (n : ℤ) :
    (liftTerm γ c).mapUnits (conjHom (shiftUnit γ n)) =
      liftTerm γ (c.mapUnits (γ ^ n).toMonoidHom) := by
  rw [liftTerm, liftTerm, mapUnits_mapUnits, mapUnits_mapUnits, conjHom_shiftUnit_comp_inl]

theorem liftTerm_mul (c c' : RationalTerm V) :
    liftTerm γ (c.mul c') = (liftTerm γ c).mul (liftTerm γ c') :=
  mapUnits_mul _ c c'

theorem liftTerm_star (c : RationalTerm V) : liftTerm γ c.star = (liftTerm γ c).star :=
  mapUnits_star _ c

theorem shiftUnit_mul (a b : ℤ) : shiftUnit γ a * shiftUnit γ b = shiftUnit γ (a + b) := by
  rw [shiftUnit, shiftUnit, shiftUnit, ← map_mul, ofAdd_add]

theorem shiftUnit_inv (a : ℤ) : (shiftUnit γ a)⁻¹ = shiftUnit γ (-a) := by
  rw [shiftUnit, shiftUnit, ← map_inv, ofAdd_neg]

def IsExpansionBounded (S : RationalLaurentSeries V) (T : NatOrdinal)
    (f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)) : Prop :=
  ∀ n, coeffTree (S.coeff n) ≤ T ∧ (coeffTree (S.coeff n) = T →
    (∀ k, k ≠ n → S.coeff k = none) ∧
      ∃ c, S.coeff n = some c ∧ Equiv f ((liftTerm γ c).mulRight (shiftUnit γ n)))

theorem coeffTree_map_mulLeft (ν : V) (x : Option (RationalTerm V)) :
    coeffTree (x.map (RationalTerm.mulLeft ν)) = coeffTree x := by
  cases x with
  | none => rfl
  | some a => exact tree_mulLeft ν a

theorem logLog_sum_lt {ι : Type*} (s : Finset ι) (a : ι → NatOrdinal) {x : NatOrdinal}
    (h : ∀ i ∈ s, logLog (a i) < x) : logLog (∑ i ∈ s, a i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, logLog_zero]
    exact WithBot.bot_lt_coe x
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, logLog_add]
    exact max_lt (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem logLog_coeffTree_lt {x : Option (RationalTerm V)} {T : NatOrdinal}
    (h : coeffTree x ≤ T) : logLog (coeffTree x) < T := by
  cases x with
  | none =>
    rw [show coeffTree (none : Option (RationalTerm V)) = 0 from rfl, logLog_zero]
    exact WithBot.bot_lt_coe T
  | some a =>
    exact (logLog_lt_self (tree_lt_epsilonZero a) (tree_ne_zero a)).trans_le
      (WithBot.coe_le_coe.2 h)

theorem expansionBounded_single (u : V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ) :
    IsExpansionBounded γ (RationalLaurentSeries.single (ofUnit u.left) u.right.toAdd) 1
      (mono (.unit u)) := by
  intro n
  by_cases hn : n = u.right.toAdd
  · have hc : (RationalLaurentSeries.single (ofUnit u.left) u.right.toAdd).coeff n =
        some (ofUnit u.left) := ite_eq_left hn
    rw [hc]
    refine ⟨le_of_eq (tree_ofUnit _), fun _ => ⟨fun k hk => ite_eq_right (hn ▸ hk), _, rfl, ?_⟩⟩
    have he : (liftTerm γ (ofUnit u.left)).mulRight (shiftUnit γ n) = mono (.unit u) := by
      rw [hn]
      change RationalTerm.mono (.unit (SemidirectProduct.inl u.left *
        SemidirectProduct.inr (Multiplicative.ofAdd u.right.toAdd))) = _
      rw [ofAdd_toAdd, SemidirectProduct.inl_left_mul_inr_right]
    rw [he]
    exact equiv_refl _
  · have hc : (RationalLaurentSeries.single (ofUnit u.left) u.right.toAdd).coeff n = none :=
      ite_eq_right hn
    rw [hc]
    exact ⟨NatOrdinal.zero_le _, fun h => absurd h zero_ne_one⟩

theorem expansionBounded_add {S T : RationalLaurentSeries V} {a b : NatOrdinal}
    {m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)}
    {t : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)}
    (hS : IsExpansionBounded γ S a (mono m)) (hT : IsExpansionBounded γ T b t) :
    IsExpansionBounded γ (S.add T) (a + b) (.add m t) := by
  intro n
  obtain ⟨h1, h1'⟩ := hS n
  obtain ⟨h2, h2'⟩ := hT n
  have hc : (S.add T).coeff n = coeffAdd (S.coeff n) (T.coeff n) := rfl
  rw [hc, coeffTree_add]
  refine ⟨add_le_add h1 h2, fun heq => ?_⟩
  have hx : coeffTree (S.coeff n) = a := le_antisymm h1 (not_lt.1 fun hlt =>
    lt_irrefl _ (heq ▸ add_lt_add_of_lt_of_le hlt h2))
  have hy : coeffTree (T.coeff n) = b := le_antisymm h2 (not_lt.1 fun hlt =>
    lt_irrefl _ (heq ▸ add_lt_add_of_le_of_lt h1 hlt))
  obtain ⟨hk1, c1, hc1, he1⟩ := h1' hx
  obtain ⟨hk2, c2, hc2, he2⟩ := h2' hy
  refine ⟨fun k hk => ?_, c1.append c2, ?_, ?_⟩
  · show coeffAdd (S.coeff k) (T.coeff k) = none
    rw [hk1 k hk, hk2 k hk]
    rfl
  · rw [hc1, hc2]
    rfl
  · rw [liftTerm, mapUnits_append, mulRight_append]
    exact equiv_append he1 he2

theorem expansionBounded_mul {A B : RationalLaurentSeries V} {a b : NatOrdinal}
    {X Y : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)}
    (hA : IsExpansionBounded γ A (omegaPow a) X) (hB : IsExpansionBounded γ B (omegaPow b) Y) :
    IsExpansionBounded γ (A.mul γ B) (omegaPow a * omegaPow b) (X.mul Y) := by
  intro n
  have hT : omegaPow a * omegaPow b = omegaPow (a + b) := (omegaPow_add a b).symm
  by_cases hn : n < A.order + B.order
  · rw [(A.mul γ B).coeff_of_lt n hn]
    refine ⟨NatOrdinal.zero_le _, fun h => absurd h.symm ?_⟩
    rw [hT]
    exact omegaPow_ne_zero _
  set k := (n - A.order - B.order).toNat with hk
  have hc : (A.mul γ B).coeff n = A.mulCoeff γ B k := ite_eq_right hn
  have htree : coeffTree (A.mulCoeff γ B k) = ∑ l ∈ Finset.range (k + 1),
      coeffTree (A.coeff (A.order + l)) * coeffTree (B.coeff (B.order + (k - l : ℕ))) := by
    rw [RationalLaurentSeries.mulCoeff, coeffTree_sumRange]
    exact Finset.sum_congr rfl fun l _ => by rw [coeffTree_mul, coeffTree_twist]
  have hlog_le : ∀ l ∈ Finset.range (k + 1), log (coeffTree (A.coeff (A.order + l)) *
      coeffTree (B.coeff (B.order + (k - l : ℕ)))) ≤ ((a + b : NatOrdinal) : WithBot NatOrdinal) :=
    fun l _ => by
      rw [log_mul, WithBot.coe_add]
      exact add_le_add ((log_mono (hA _).1).trans_eq (log_omegaPow a))
        ((log_mono (hB _).1).trans_eq (log_omegaPow b))
  rw [hc]
  rcases lt_or_eq_of_le (log_sum_le _ _ hlog_le) with hlt | heq
  · have hlt' : coeffTree (A.mulCoeff γ B k) < omegaPow a * omegaPow b := by
      rw [hT, htree]
      exact lt_omegaPow_of_log_lt hlt
    exact ⟨hlt'.le, fun h => absurd h hlt'.ne⟩
  obtain ⟨l, hl, hl'⟩ := exists_log_eq_of_log_sum _ _ heq WithBot.coe_ne_bot
  rw [log_mul, WithBot.coe_add] at hl'
  obtain ⟨ha', hb'⟩ := add_eq_add_of_le ((log_mono (hA _).1).trans_eq (log_omegaPow a))
    ((log_mono (hB _).1).trans_eq (log_omegaPow b)) hl'
    (by rw [← WithBot.coe_add]; exact WithBot.coe_ne_bot)
  have hXA : coeffTree (A.coeff (A.order + l)) = omegaPow a :=
    le_antisymm (hA _).1 (omegaPow_le_of_log_eq ha')
  have hYB : coeffTree (B.coeff (B.order + (k - l : ℕ))) = omegaPow b :=
    le_antisymm (hB _).1 (omegaPow_le_of_log_eq hb')
  obtain ⟨hAk, c1, hc1, he1⟩ := (hA _).2 hXA
  obtain ⟨hBk, c2, hc2, he2⟩ := (hB _).2 hYB
  have hlk : l < k + 1 := Finset.mem_range.1 hl
  have hnk : ¬n < A.order + B.order := hn
  have hval : A.mulCoeff γ B k =
      some (c1.mul (c2.mapUnits (γ ^ (A.order + (l : ℤ))).toMonoidHom)) := by
    rw [RationalLaurentSeries.mulCoeff, coeffSumRange_eq_single (l₀ := l) (fun l' hl' => by
      show coeffMul (A.coeff (A.order + l')) _ = none
      rw [hAk (A.order + l') (by omega)]
      rfl) (k + 1) hlk]
    show coeffMul (A.coeff (A.order + l)) (twistCoeff γ (A.order + l)
      (B.coeff (B.order + (k - l : ℕ)))) = _
    rw [hc1, hc2]
    rfl
  have hc1t : c1.tree = omegaPow a := by rw [hc1] at hXA; exact hXA
  have hc2t : c2.tree = omegaPow b := by rw [hc2] at hYB; exact hYB
  have htree' : coeffTree (A.mulCoeff γ B k) = omegaPow a * omegaPow b := by
    rw [hval]
    show (c1.mul _).tree = _
    rw [tree_mul, tree_mapUnits, hc1t, hc2t]
  refine ⟨htree'.le, fun _ => ⟨fun n' hn' => ?_, _, hval, ?_⟩⟩
  · by_cases hn'' : n' < A.order + B.order
    · exact (A.mul γ B).coeff_of_lt n' hn''
    · show (if n' < A.order + B.order then none else
        A.mulCoeff γ B (n' - A.order - B.order).toNat) = none
      rw [ite_eq_right hn'', RationalLaurentSeries.mulCoeff]
      refine coeffSumRange_eq_none _ fun l' hl'' => ?_
      show coeffMul (A.coeff (A.order + l')) (twistCoeff γ (A.order + l')
        (B.coeff (B.order + ((n' - A.order - B.order).toNat - l' : ℕ)))) = none
      by_cases hll : l' = l
      · rw [hll, hBk _ (by omega)]
        exact coeffMul_none_right _
      · rw [hAk (A.order + l') (by omega)]
        rfl
  · refine isCompatible_equiv.trans (equiv_mul he1 he2) ?_
    refine isCompatible_equiv.trans (equiv_mulRight_mul_mulRight _ _ _ _) ?_
    rw [liftTerm_conj, shiftUnit_mul, liftTerm_mul,
      show A.order + (l : ℤ) + (B.order + ((k - l : ℕ) : ℤ)) = n by omega]
    exact equiv_refl _

theorem star_mul_mono (f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ))
    (m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)) :
    f.star.mul (mono m) = mono (.atom f m) := by
  change RationalTerm.mono (.atom f (m.mulLeft 1)) = _
  rw [RationalMonomial.mulLeft_one]

variable {E : Type*} [DivisionRing E] (φ : V →* Eˣ) (ν : V)

theorem expansionBounded_star {Sf A : RationalLaurentSeries V}
    {f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ)}
    (hf : IsExpansionBounded γ Sf f.tree f) (h : seriesStar φ γ ν Sf = some A) :
    IsExpansionBounded γ A (omegaPow (omegaPow f.tree)) f.star := by
  unfold seriesStar at h
  split_ifs at h with hcond
  obtain rfl := Option.some.inj h
  set N := leadIndex φ Sf hcond.2 with hN
  set d := (Sf.coeff N).get (isSome_coeff_leadIndex φ Sf hcond.2) with hd'
  have hd : Sf.coeff N = some d := (Option.some_get _).symm
  have hdtree : d.tree ≤ f.tree := by
    have h0 := (hf N).1
    rwa [hd] at h0
  rcases lt_or_eq_of_le hdtree with hlt | heq
  · have key : ∀ j, logLog (coeffTree (RationalLaurentSeries.inverseCoeff γ ν Sf N d j)) <
        f.tree := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
      cases j with
      | zero =>
        rw [RationalLaurentSeries.inverseCoeff]
        show logLog (d.star.mapUnits _).tree < _
        rw [tree_mapUnits, tree_star, logLog_omegaPow_omegaPow]
        exact WithBot.coe_lt_coe.2 hlt
      | succ j =>
        rw [RationalLaurentSeries.inverseCoeff, coeffTree_mul, coeffTree_sumRange]
        refine (logLog_mul_le _ _).trans_lt (max_lt (logLog_sum_lt _ _ fun i hi => ?_) ?_)
        · rw [dite_eq_left (Finset.mem_range.1 hi), coeffTree_mul, coeffTree_twist,
            coeffTree_map_mulLeft]
          exact (logLog_mul_le _ _).trans_lt (max_lt (ih i (Finset.mem_range.1 hi))
            (logLog_coeffTree_lt (hf _).1))
        · show logLog (d.star.mapUnits _).tree < _
          rw [tree_mapUnits, tree_star, logLog_omegaPow_omegaPow]
          exact WithBot.coe_lt_coe.2 hlt
    intro n
    have hlt' : coeffTree ((RationalLaurentSeries.starSeries γ ν Sf N d).coeff n) <
        omegaPow (omegaPow f.tree) := by
      show coeffTree (if n < -N then none else _) < _
      split_ifs
      · exact omegaPow_pos _
      · exact lt_omegaPow_omegaPow_of_logLog_lt (key _)
    exact ⟨hlt'.le, fun h => absurd h hlt'.ne⟩
  · obtain ⟨hk, c, hc, he⟩ := (hf N).2 (by rw [hd]; exact heq)
    rw [hd] at hc
    obtain rfl := Option.some.inj hc
    have hzero : ∀ j, RationalLaurentSeries.inverseCoeff γ ν Sf N d (j + 1) = none := by
      intro j
      rw [RationalLaurentSeries.inverseCoeff, coeffSumRange_eq_none (j + 1) fun i hi => by
        rw [dite_eq_left hi, hk (N + ((j + 1 - i : ℕ) : ℤ)) (by omega)]
        exact coeffMul_none_right _]
      rfl
    intro n
    by_cases hn : n = -N
    · have hcn : (RationalLaurentSeries.starSeries γ ν Sf N d).coeff n =
          some (d.star.mapUnits (γ ^ (-N)).toMonoidHom) := by
        show (if n < -N then none else _) = _
        rw [ite_eq_right (by omega), show (n + N).toNat = 0 by omega,
          RationalLaurentSeries.inverseCoeff]
      rw [hcn]
      have ht : coeffTree (some (d.star.mapUnits (γ ^ (-N)).toMonoidHom)) =
          omegaPow (omegaPow f.tree) := by
        show (d.star.mapUnits _).tree = _
        rw [tree_mapUnits, tree_star, heq]
      refine ⟨ht.le, fun _ => ⟨fun k hk' => ?_, _, rfl, ?_⟩⟩
      · show (if k < -N then none else _) = none
        split_ifs with hk''
        · rfl
        · rw [show (k + N).toNat = ((k + N).toNat - 1) + 1 by omega]
          exact hzero _
      · refine isCompatible_equiv.trans (equiv_star he) ?_
        rw [mulRight_star]
        refine isCompatible_equiv.trans (equiv_mulLeft_conj _ _) ?_
        rw [shiftUnit_inv, ← liftTerm_star, liftTerm_conj, hn]
        exact equiv_refl _
    · have hcn : (RationalLaurentSeries.starSeries γ ν Sf N d).coeff n = none := by
        show (if n < -N then none else _) = none
        split_ifs with hn'
        · rfl
        · rw [show (n + N).toNat = ((n + N).toNat - 1) + 1 by omega]
          exact hzero _
      rw [hcn]
      exact ⟨NatOrdinal.zero_le _, fun h => absurd h.symm (omegaPow_ne_zero _)⟩

mutual

theorem RationalTerm.expansionBounded :
    ∀ (f : RationalTerm (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ))
      (S : RationalLaurentSeries V), f.expansion φ γ ν = some S →
        IsExpansionBounded γ S f.tree f
  | .mono m, S, h => RationalMonomial.expansionBounded m S h
  | .add m t, S, h => by
    change optionAdd (RationalMonomial.expansion φ γ ν m) (RationalTerm.expansion φ γ ν t) =
      some S at h
    cases hm : RationalMonomial.expansion φ γ ν m with
    | none =>
      rw [hm] at h
      exact absurd h (by simp [optionAdd])
    | some Sm =>
      cases ht : RationalTerm.expansion φ γ ν t with
      | none =>
        rw [hm, ht] at h
        exact absurd h (by simp [optionAdd])
      | some St =>
        rw [hm, ht] at h
        obtain rfl := Option.some.inj h
        exact expansionBounded_add γ (RationalMonomial.expansionBounded m Sm hm)
          (RationalTerm.expansionBounded t St ht)

theorem RationalMonomial.expansionBounded :
    ∀ (m : RationalMonomial (V ⋊[zpowersHom (MulAut V) γ] Multiplicative ℤ))
      (S : RationalLaurentSeries V), m.expansion φ γ ν = some S →
        IsExpansionBounded γ S m.tree (mono m)
  | .unit u, S, h => by
    change some (RationalLaurentSeries.single (ofUnit u.left) u.right.toAdd) = some S at h
    obtain rfl := Option.some.inj h
    exact expansionBounded_single γ u
  | .atom f m, S, h => by
    change optionMul γ (optionStar φ γ ν (RationalTerm.expansion φ γ ν f))
      (RationalMonomial.expansion φ γ ν m) = some S at h
    cases hf : RationalTerm.expansion φ γ ν f with
    | none =>
      rw [hf] at h
      exact absurd h (by simp [optionStar, optionMul])
    | some Sf =>
      cases hA : seriesStar φ γ ν Sf with
      | none =>
        rw [hf] at h
        change optionMul γ (seriesStar φ γ ν Sf) _ = _ at h
        rw [hA] at h
        exact absurd h (by simp [optionMul])
      | some A =>
        cases hB : RationalMonomial.expansion φ γ ν m with
        | none =>
          rw [hf, hB] at h
          exact absurd h (by simp [optionMul])
        | some B =>
          rw [hf, hB] at h
          change optionMul γ (seriesStar φ γ ν Sf) (some B) = _ at h
          rw [hA] at h
          obtain rfl := Option.some.inj h
          have h1 := expansionBounded_star γ φ ν (RationalTerm.expansionBounded f Sf hf) hA
          have h2 := RationalMonomial.expansionBounded m B hB
          rw [RationalMonomial.tree_eq_omegaPow m] at h2
          have h3 := expansionBounded_mul γ h1 h2
          rw [star_mul_mono] at h3
          rw [RationalMonomial.tree_atom, RationalMonomial.tree_eq_omegaPow m]
          exact h3

end

end

end B0192
