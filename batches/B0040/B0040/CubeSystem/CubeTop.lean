module

public import B0040.CubeSystem.CubeCount
public import B0040.Basic.Elementary

@[expose] public section

namespace B0040

variable {p : ℕ}

theorem mul_single_apply_eq_ite {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Ring α]
    (A : Matrix n n α) (i j : n) (c : α) (R S : n) :
    (A * Matrix.single i j c) R S = if j = S then A R i * c else 0 := by
  by_cases h : j = S
  · subst h
    rw [Matrix.mul_single_apply_same, ite_eq_left rfl]
  · rw [Matrix.mul_single_apply_of_ne (hbj := Ne.symm h), ite_eq_right h]

theorem single_mul_apply_eq_ite {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Ring α]
    (A : Matrix n n α) (i j : n) (c : α) (R S : n) :
    (Matrix.single i j c * A) R S = if i = R then c * A j S else 0 := by
  by_cases h : i = R
  · subst h
    rw [Matrix.single_mul_apply_same, ite_eq_left rfl]
  · rw [Matrix.single_mul_apply_of_ne (h := Ne.symm h), ite_eq_right h]

theorem sigX_tMat : sigX p * tMat p = tMat p := by
  ext R S
  rw [tMat, mul_single_apply_eq_ite, sigX_apply, Matrix.single_apply]
  by_cases hS : Finset.univ = S
  · by_cases hR : R = ∅
    · rw [ite_eq_left hS, ite_eq_left (Finset.subset_of_eq hR), ite_eq_left ⟨hR.symm, hS⟩,
        mul_one]
    · rw [ite_eq_left hS, ite_eq_right (fun h => hR (Finset.subset_empty.mp h)),
        ite_eq_right (fun h => hR h.1.symm), zero_mul]
  · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.2)]

theorem tMat_sigX : tMat p * sigX p = tMat p := by
  ext R S
  rw [tMat, single_mul_apply_eq_ite, sigX_apply, Matrix.single_apply]
  by_cases hR : ∅ = R
  · by_cases hS : Finset.univ = S
    · rw [ite_eq_left hR, ite_eq_left (Finset.subset_of_eq hS), ite_eq_left ⟨hR, hS⟩, one_mul]
    · rw [ite_eq_left hR, ite_eq_right (fun h => hS (Finset.univ_subset_iff.mp h).symm),
        ite_eq_right (fun h => hS h.2), mul_zero]
  · rw [ite_eq_right hR, ite_eq_right (fun h => hR h.1)]

theorem tMat_sq [Fact p.Prime] : tMat p * tMat p = 0 := by
  have hp : 0 < p := Fact.out (p := p.Prime) |>.pos
  have : (Finset.univ : Co p) ≠ ∅ := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    exact Finset.univ_nonempty.ne_empty
  exact Matrix.single_mul_single_of_ne _ _ _ _ this _

theorem conj_list_prod {ι R : Type*} [Monoid R] {C : R} (hC : C * C = 1) (f : ι → R) :
    ∀ l : List ι, (l.map fun x => C * f x * C).prod = C * (l.map f).prod * C
  | [] => by simp [hC]
  | a :: l => by
    rw [List.map_cons, List.prod_cons, conj_list_prod hC f l, List.map_cons, List.prod_cons]
    calc C * f a * C * (C * (l.map f).prod * C) = C * f a * (C * C) * (l.map f).prod * C := by
          simp only [mul_assoc]
      _ = C * (f a * (l.map f).prod) * C := by
          rw [hC, mul_one]
          simp only [mul_assoc]

def sigY (p : ℕ) : Matrix (Co p) (Co p) (ZMod p) :=
  ((List.finRange p).map fun i => 1 + cubeM p true i).prod

theorem sigY_eq [Fact p.Prime] : sigY p = cMat p * sigX p * cMat p := by
  have h : ∀ i, 1 + cubeM p true i = cMat p * (1 + xMat p i) * cMat p := fun i => by
    show 1 + cMat p * xMat p i * cMat p = _
    rw [mul_add, add_mul, mul_one, cMat_sq]
  rw [sigY, sigX, sigL]
  simp only [h]
  exact conj_list_prod cMat_sq _ _

theorem sigY_eq_sub [Fact p.Prime] (h3 : 3 ≤ p) : sigY p = sigX p - 2 • tMat p := by
  calc sigY p = cMat p * sigX p * cMat p := sigY_eq
    _ = cMat p * (sigX p - tMat p) * cMat p + cMat p * tMat p * cMat p := by
        rw [← add_mul, ← mul_add, sub_add_cancel]
    _ = (sigX p - tMat p) * (cMat p * cMat p) + -tMat p := by
        rw [cMat_comm_sigX, cMat_tMat h3, mul_assoc]
    _ = sigX p - 2 • tMat p := by
        rw [cMat_sq, mul_one, two_nsmul]
        abel

theorem one_add_pow_of_sq {R : Type*} [Ring R] {X : R} (h : X * X = 0) (n : ℕ) :
    (1 + X) ^ n = 1 + n • X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, add_zero,
      succ_nsmul]
    abel

theorem nsmul_p_eq_zero {n : Type*} (M : Matrix n n (ZMod p)) : p • M = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p) p M, ZMod.natCast_self, zero_smul]

theorem list_prod_pow_comm {M : Type*} [Monoid M] (n : ℕ) :
    ∀ l : List M, l.Pairwise Commute → l.prod ^ n = (l.map (· ^ n)).prod
  | [], _ => by simp
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    have hc : Commute a l.prod := Commute.list_prod_right _ _ h.1
    rw [List.prod_cons, hc.mul_pow, list_prod_pow_comm n l h.2, List.map_cons, List.prod_cons]

theorem commute_one_add_of {R : Type*} [Ring R] {A B : R} (h : Commute A B) :
    Commute (1 + A) (1 + B) :=
  (Commute.one_left _).add_left ((Commute.one_right _).add_right h)

theorem sigX_pow : sigX p ^ p = 1 := by
  rw [sigX, sigL, list_prod_pow_comm]
  · rw [List.map_map]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply]
    rw [one_add_pow_of_sq (xMat_sq i), nsmul_p_eq_zero, add_zero]
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    exact commute_one_add_of (xMat_commute i j)

theorem conj_pow {R : Type*} [Monoid R] {C : R} (hC : C * C = 1) (A : R) (n : ℕ) :
    (C * A * C) ^ n = C * A ^ n * C := by
  induction n with
  | zero => simp [hC]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc C * A ^ n * C * (C * A * C) = C * A ^ n * (C * C) * A * C := by simp only [mul_assoc]
      _ = C * (A ^ n * A) * C := by rw [hC, mul_one]; simp only [mul_assoc]

theorem one_sub_two_pow [Fact p.Prime] (n : ℕ) :
    (1 - 2 • tMat p) ^ n = 1 - (2 * n) • tMat p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, one_mul, mul_sub, mul_one, smul_mul_smul_comm, tMat_sq, smul_zero,
      sub_zero, mul_add, mul_one, add_nsmul]
    abel

theorem sigY_eq_mul [Fact p.Prime] (h3 : 3 ≤ p) : sigY p = sigX p * (1 - 2 • tMat p) := by
  rw [sigY_eq_sub h3, mul_sub, mul_one, mul_smul_comm, sigX_tMat]

theorem sigX_pow_mul_sigY_pow [hp : Fact p.Prime] (h3 : 3 ≤ p) :
    sigX p ^ ((p + 1) / 2) * sigY p ^ ((p - 1) / 2) = 1 + tMat p := by
  have hc : Commute (sigX p) (1 - 2 • tMat p) := by
    show sigX p * (1 - 2 • tMat p) = (1 - 2 • tMat p) * sigX p
    rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sigX_tMat, tMat_sigX]
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two (by omega)
  have ha : (p + 1) / 2 = k + 1 := by omega
  have hb : (p - 1) / 2 = k := by omega
  rw [sigY_eq_mul h3, hc.mul_pow, one_sub_two_pow, ha, hb, ← mul_assoc, ← pow_add,
    show k + 1 + k = p by omega, sigX_pow, one_mul]
  have e : ((2 * k : ℕ) : ZMod p) = -1 := by
    rw [show 2 * k = p - 1 by omega, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one,
      zero_sub]
  rw [← Nat.cast_smul_eq_nsmul (ZMod p) (2 * k) (tMat p), e, neg_one_smul, sub_neg_eq_add]

def RaisesCard (M : Matrix (Co p) (Co p) (ZMod p)) : Prop :=
  ∀ R S, M R S ≠ 0 → S.card = R.card + 1

def rowLayer (M : Matrix (Co p) (Co p) (ZMod p)) (k : ℕ) : Matrix (Co p) (Co p) (ZMod p) :=
  Matrix.of fun R S => if R.card = k then M R S else 0

theorem mul_list_sum_eq_zero {R : Type*} [Ring R] (a : R) :
    ∀ l : List R, (∀ b ∈ l, a * b = 0) → a * l.sum = 0
  | [], _ => by simp
  | b :: l, h => by
    rw [List.sum_cons, mul_add, h b List.mem_cons_self,
      mul_list_sum_eq_zero a l fun c hc => h c (List.mem_cons_of_mem b hc), add_zero]

theorem list_prod_one_add {R : Type*} [Ring R] :
    ∀ l : List R, (∀ a ∈ l, ∀ b ∈ l, a * b = 0) → (l.map (1 + ·)).prod = 1 + l.sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons, list_prod_one_add l (fun x hx y hy =>
      h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)), List.sum_cons]
    have h0 : a * l.sum = 0 :=
      mul_list_sum_eq_zero a l fun b hb => h a List.mem_cons_self b (List.mem_cons_of_mem a hb)
    rw [add_mul, one_mul, mul_add, mul_one, h0, add_zero]
    abel

theorem rowLayer_mul_rowLayer {M : Matrix (Co p) (Co p) (ZMod p)} (hM : RaisesCard M)
    (h2 : M * M = 0) (k k' : ℕ) : rowLayer M k * rowLayer M k' = 0 := by
  ext R S
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have e : ∀ U, rowLayer M k R U * rowLayer M k' U S =
      if R.card = k ∧ k' = k + 1 then M R U * M U S else 0 := by
    intro U
    simp only [rowLayer, Matrix.of_apply]
    by_cases hRU : M R U = 0
    · simp [hRU]
    · have hU := hM R U hRU
      by_cases hR : R.card = k
      · by_cases hk : k' = k + 1
        · rw [ite_eq_left hR, ite_eq_left (by omega : U.card = k'), ite_eq_left ⟨hR, hk⟩]
        · rw [ite_eq_left hR, ite_eq_right (by omega : ¬ U.card = k'),
            ite_eq_right (fun h => hk h.2), mul_zero]
      · have hn : ¬ (R.card = k ∧ k' = k + 1) := fun h => hR h.1
        rw [ite_eq_right hR, ite_eq_right hn, zero_mul]
  rw [Finset.sum_congr rfl fun U _ => e U]
  by_cases hc : R.card = k ∧ k' = k + 1
  · rw [Finset.sum_congr rfl fun U _ => ite_eq_left hc, ← Matrix.mul_apply, h2,
      Matrix.zero_apply]
  · rw [Finset.sum_congr rfl fun U _ => ite_eq_right hc, Finset.sum_const_zero]

theorem rowLayer_sum {M : Matrix (Co p) (Co p) (ZMod p)} (hM : RaisesCard M) :
    ((List.finRange p).map fun k : Fin p => rowLayer M k).sum = M := by
  rw [← Fin.sum_univ_def]
  ext R S
  rw [Matrix.sum_apply]
  simp only [rowLayer, Matrix.of_apply]
  by_cases h : M R S = 0
  · simp [h]
  · have hlt : R.card < p := by
      have := hM R S h
      have := card_le_p S
      omega
    rw [Finset.sum_eq_single ⟨R.card, hlt⟩]
    · simp
    · intro k _ hk
      exact ite_eq_right fun h' => hk (Fin.ext h'.symm)
    · intro h'
      exact absurd (Finset.mem_univ _) h'

theorem rowLayer_prod {M : Matrix (Co p) (Co p) (ZMod p)} (hM : RaisesCard M) (h2 : M * M = 0) :
    ((List.finRange p).map fun k : Fin p => 1 + rowLayer M k).prod = 1 + M := by
  have h := list_prod_one_add ((List.finRange p).map fun k : Fin p => rowLayer M k) (by
    intro a ha b hb
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k', -, rfl⟩ := List.mem_map.mp hb
    exact rowLayer_mul_rowLayer hM h2 _ _)
  rw [List.map_map, rowLayer_sum hM] at h
  exact h

theorem mem_coList (a : Co p) : a ∈ coList p := by
  rw [coList, List.mem_map]
  refine ⟨(List.finRange p).filter (fun x => decide (x ∈ a)),
    List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp

theorem mem_arrList (e : Arr p) : e ∈ arrList p := by
  obtain ⟨⟨a, b⟩, h⟩ := e
  rw [arrList, List.mem_dedup, List.mem_flatMap]
  refine ⟨a, mem_coList a, ?_⟩
  rw [List.mem_filterMap]
  exact ⟨b, mem_coList b, by simp [h]⟩

theorem nodup_arrList : (arrList p).Nodup := List.nodup_dedup _

theorem rowLayer_factor {M : Matrix (Co p) (Co p) (ZMod p)} (hM : RaisesCard M) (k : ℕ) :
    ((((arrList p).filter fun e => e.1.1.card = k ∧ M e.1.1 e.1.2 ≠ 0).map
      fun e => xm e.1.1 e.1.2 (M e.1.1 e.1.2)).prod) = 1 + rowLayer M k := by
  set L := (arrList p).filter fun e => e.1.1.card = k ∧ M e.1.1 e.1.2 ≠ 0 with hL
  have hmem : ∀ e, e ∈ L ↔ e.1.1.card = k ∧ M e.1.1 e.1.2 ≠ 0 := fun e => by
    rw [hL, List.mem_filter]
    simp [mem_arrList e]
  have h := list_prod_one_add (L.map fun e => Matrix.single e.1.1 e.1.2 (M e.1.1 e.1.2)) (by
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hb
    refine Matrix.single_mul_single_of_ne _ _ _ _ ?_ _
    intro h'
    have h1 := ((hmem e).mp he).1
    have h2 := ((hmem e').mp he').1
    have h3 := e.2
    have h4 := congrArg Finset.card h'
    omega)
  have hsum : (L.map fun e => Matrix.single e.1.1 e.1.2 (M e.1.1 e.1.2)).sum = rowLayer M k := by
    have hnd : L.Nodup := nodup_arrList.filter _
    rw [← List.sum_toFinset _ hnd]
    ext R S
    rw [Matrix.sum_apply]
    simp only [Matrix.single_apply, rowLayer, Matrix.of_apply]
    by_cases hc : R.card = k ∧ M R S ≠ 0
    · have hRS : S.card = R.card + 1 := hM R S hc.2
      rw [Finset.sum_eq_single ⟨(R, S), hRS⟩, ite_eq_left hc.1]
      · exact ite_eq_left ⟨rfl, rfl⟩
      · intro e _ he
        refine ite_eq_right fun h' => he ?_
        exact Subtype.ext (Prod.ext h'.1 h'.2)
      · intro h'
        exact absurd (List.mem_toFinset.mpr ((hmem _).mpr hc)) h'
    · rw [Finset.sum_eq_zero]
      · by_cases hk : R.card = k
        · rw [ite_eq_left hk]
          exact (not_not.mp fun h => hc ⟨hk, h⟩).symm
        · rw [ite_eq_right hk]
      · intro e he
        refine ite_eq_right fun h' => hc ?_
        have := (hmem e).mp (List.mem_toFinset.mp he)
        rw [← h'.1, ← h'.2]
        exact this
  rw [List.map_map, hsum] at h
  exact h

theorem raisesCard_xMat (i : Fin p) : RaisesCard (xMat p i) := by
  intro R S h
  rw [xMat_apply] at h
  have hc : i ∈ S ∧ R = S.erase i := by
    by_contra hc
    exact h (ite_eq_right hc)
  rw [hc.2, Finset.card_erase_of_mem hc.1]
  have := Finset.card_pos.mpr ⟨i, hc.1⟩
  omega

theorem raisesCard_layer_mul {A M : Matrix (Co p) (Co p) (ZMod p)}
    (hA : ∀ R S, A R S ≠ 0 → R.card = S.card) (hM : RaisesCard M) : RaisesCard (A * M) := by
  intro R S h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA R U (left_ne_zero_of_mul hU)]
  exact hM U S (right_ne_zero_of_mul hU)

theorem raisesCard_mul_layer {A M : Matrix (Co p) (Co p) (ZMod p)}
    (hA : ∀ R S, A R S ≠ 0 → R.card = S.card) (hM : RaisesCard M) : RaisesCard (M * A) := by
  intro R S h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← hA U S (right_ne_zero_of_mul hU)]
  exact hM R U (left_ne_zero_of_mul hU)

theorem raisesCard_cubeM (f : Bool) (i : Fin p) : RaisesCard (cubeM p f i) := by
  cases f with
  | false => exact raisesCard_xMat i
  | true =>
    exact raisesCard_mul_layer (fun R S h => cMat_layer h)
      (raisesCard_layer_mul (fun R S h => cMat_layer h) (raisesCard_xMat i))

theorem cubeM_sq [Fact p.Prime] (f : Bool) (i : Fin p) : cubeM p f i * cubeM p f i = 0 := by
  cases f with
  | false => exact xMat_sq i
  | true =>
    show cMat p * xMat p i * cMat p * (cMat p * xMat p i * cMat p) = 0
    calc cMat p * xMat p i * cMat p * (cMat p * xMat p i * cMat p)
        = cMat p * xMat p i * (cMat p * cMat p) * xMat p i * cMat p := by simp only [mul_assoc]
      _ = cMat p * (xMat p i * xMat p i) * cMat p := by rw [cMat_sq, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [xMat_sq, mul_zero, zero_mul]

theorem cubeM_commute [Fact p.Prime] (f : Bool) (i j : Fin p) :
    cubeM p f i * cubeM p f j = cubeM p f j * cubeM p f i := by
  cases f with
  | false => exact xMat_commute i j
  | true =>
    show cMat p * xMat p i * cMat p * (cMat p * xMat p j * cMat p) =
      cMat p * xMat p j * cMat p * (cMat p * xMat p i * cMat p)
    have e : ∀ a b : Fin p, cMat p * xMat p a * cMat p * (cMat p * xMat p b * cMat p) =
        cMat p * (xMat p a * xMat p b) * cMat p := fun a b => by
      calc cMat p * xMat p a * cMat p * (cMat p * xMat p b * cMat p)
          = cMat p * xMat p a * (cMat p * cMat p) * xMat p b * cMat p := by simp only [mul_assoc]
        _ = cMat p * (xMat p a * xMat p b) * cMat p := by
          rw [cMat_sq, mul_one]; simp only [mul_assoc]
    rw [e, e, xMat_commute]

end B0040
