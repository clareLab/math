module

public import B0016.Poly.SamGen
public import B0016.Poly.Oracle.Lemmas

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Pure

def ltStep (c r : ℕ) : ℕ := if c.testBit r then 2 else 3

def ltPos (c b r : ℕ) : ℕ := b + 1 + ∑ i ∈ Finset.range r, ltStep c i

def ltLen (n c : ℕ) : ℕ := if c < 2 ^ n then ltPos c 0 n else 1

def cmpOff (n j : ℕ) : ℕ := ∑ i ∈ Finset.range j, ltLen n (i / 4)

def ltInstrs (c r x w : ℕ) : List Instr :=
  if c.testBit r then andG w x (w - 1) else orG w x (w - 1)

theorem ltStep_le (c r : ℕ) : ltStep c r ≤ 3 := by
  unfold ltStep
  split_ifs <;> omega

theorem ltInstrs_length (c r x w : ℕ) : (ltInstrs c r x w).length = ltStep c r := by
  unfold ltInstrs ltStep andG orG
  split_ifs <;> rfl

theorem flatMap_range_congr {α : Type} (n : ℕ) (F G : ℕ → List α)
    (h : ∀ j, j < n → F j = G j) : (List.range n).flatMap F = (List.range n).flatMap G := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append,
        ih (fun j hj => h j (by omega))]
      simp [h n (by omega)]

theorem flatMap_rep {α β : Type} (m : ℕ) (a : α) (f : α → List β) :
    (List.replicate m a).flatMap f = (List.range m).flatMap (fun _ => f a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ← ih, List.replicate_succ', List.flatMap_append]
      simp

theorem ltFold_eq (c : ℕ) : ∀ (xs : List ℕ) (r w : ℕ),
    ltFold c r w (w - 1) xs =
      ((List.range xs.length).flatMap (fun j =>
          ltInstrs c (r + j) (xs.getD j 0) (w + ∑ i ∈ Finset.range j, ltStep c (r + i))),
        w + ∑ i ∈ Finset.range xs.length, ltStep c (r + i) - 1)
  | [], r, w => by simp [ltFold]
  | x :: xs, r, w => by
      have hs : ∀ j, ∑ i ∈ Finset.range (j + 1), ltStep c (r + i) =
          ltStep c r + ∑ i ∈ Finset.range j, ltStep c (r + 1 + i) := by
        intro j
        rw [Finset.sum_range_succ', Nat.add_comm]
        simp only [Nat.add_zero]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Nat.add_assoc, Nat.add_comm 1 i]
      by_cases hb : c.testBit r
      · have e := ltFold_eq c xs (r + 1) (w + 2)
        rw [show w + 2 - 1 = w + 1 by omega] at e
        have hst : ltStep c r = 2 := by simp [ltStep, hb]
        simp only [ltFold, hb, ite_true]
        rw [e]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          refine congrArg₂ (· ++ ·) ?_ (flatMap_range_congr _ _ _ (fun j _ => ?_))
          · simp [ltInstrs, hb]
          · simp only [List.getD_cons_succ, hs j, hst]
            congr 1 <;> omega
        · dsimp only
          simp only [List.length_cons, hs, hst]
          omega
      · have e := ltFold_eq c xs (r + 1) (w + 3)
        rw [show w + 3 - 1 = w + 2 by omega] at e
        have hst : ltStep c r = 3 := by simp [ltStep, hb]
        simp only [ltFold, hb, Bool.false_eq_true, ite_false]
        rw [e]
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          refine congrArg₂ (· ++ ·) ?_ (flatMap_range_congr _ _ _ (fun j _ => ?_))
          · simp [ltInstrs, hb]
          · simp only [List.getD_cons_succ, hs j, hst]
            congr 1 <;> omega
        · dsimp only
          simp only [List.length_cons, hs, hst]
          omega

theorem listSum_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, listSum_range f n,
        Finset.sum_range_succ]
      simp

theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {M j : ℕ} (hj : j < M) :
    ((List.range M).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]

theorem ltConst_eq (w : ℕ) (xs : List ℕ) (c : ℕ) :
    ltConstG w xs c = if c < 2 ^ xs.length then
      (Instr.const false :: (List.range xs.length).flatMap (fun j =>
          ltInstrs c j (xs.getD j 0) (ltPos c w j)), w + ltLen xs.length c - 1)
    else ([Instr.const false], w) := by
  unfold ltConstG
  split_ifs with h
  · have e := ltFold_eq c xs 0 (w + 1)
    rw [Nat.add_sub_cancel] at e
    simp only [e, Nat.zero_add, ltLen, h, ite_true, ltPos]
    refine Prod.ext rfl ?_
    simp only
    omega
  · rfl

theorem ltConst_len (w : ℕ) (xs : List ℕ) (c : ℕ) :
    (ltConstG w xs c).1.length = ltLen xs.length c := by
  rw [ltConst_eq]
  unfold ltLen
  split_ifs with h
  · simp only [List.length_cons, List.length_flatMap, ltInstrs_length, ltPos]
    rw [listSum_range (fun j => ltStep c j)]
    omega
  · rfl

theorem ltConst_out (w : ℕ) (xs : List ℕ) (c : ℕ) :
    (ltConstG w xs c).2 = w + ltLen xs.length c - 1 := by
  rw [ltConst_eq]
  unfold ltLen
  split_ifs with h
  · rfl
  · simp

theorem cmpOff_succ (n j : ℕ) : cmpOff n (j + 1) = cmpOff n j + ltLen n (j / 4) := by
  simp [cmpOff, Finset.sum_range_succ]

theorem cmpBlk_length (K M : ℕ) (rw : List ℕ) : ∀ m,
    ((List.range m).flatMap (fun l =>
        (ltConstG (K + M + cmpOff rw.length l) rw (l / 4)).1)).length = cmpOff rw.length m
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, List.length_append, cmpBlk_length K M rw m,
        cmpOff_succ]
      simp [ltConst_len]

theorem mb_foldl (K M : ℕ) (rw : List ℕ) : ∀ m,
    (List.range m).foldl (fun acc l =>
      ((acc.1 ++ (ltConstG (K + M + acc.1.length) rw (l / 4)).1,
        acc.2 ++ [(ltConstG (K + M + acc.1.length) rw (l / 4)).2]) : List Instr × List ℕ))
      (([] : List Instr), ([] : List ℕ)) =
      ((List.range m).flatMap (fun l => (ltConstG (K + M + cmpOff rw.length l) rw (l / 4)).1),
        (List.range m).map (fun l => K + M + cmpOff rw.length (l + 1) - 1))
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ, List.foldl_append, mb_foldl K M rw m]
      simp only [List.foldl_cons, List.foldl_nil, cmpBlk_length]
      refine Prod.ext ?_ ?_
      · simp [List.flatMap_append]
      · simp only [List.map_append, List.map_cons, List.map_nil, ltConst_out, cmpOff_succ]
        congr 2
        omega

theorem andPairs_eq : ∀ (ps : List (ℕ × ℕ)) (w : ℕ),
    andPairsG w ps = ((List.range ps.length).flatMap (fun j =>
        andG (w + 2 * j) (ps.getD j (0, 0)).1 (ps.getD j (0, 0)).2),
      (List.range ps.length).map (fun j => w + 2 * j + 1))
  | [], _ => rfl
  | p :: ps, w => by
      rw [andPairsG, andPairs_eq ps (w + 2)]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        refine congrArg₂ (· ++ ·) ?_ (flatMap_range_congr _ _ _ (fun j _ => ?_))
        · simp
        · simp only [List.getD_cons_succ]
          congr 1
          omega
      · dsimp only
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons ?_ (List.map_congr_left (fun j _ => ?_))
        · simp
        · simp only [Function.comp_apply]
          omega

theorem mb_closed (K M : ℕ) (rw : List ℕ) :
    (maskedBitsS K rw M).instrs = List.replicate (K + M) Instr.coin ++
      (List.range M).flatMap (fun l => (ltConstG (K + M + cmpOff rw.length l) rw (l / 4)).1) ++
      (List.range M).flatMap (fun l => andG (K + M + cmpOff rw.length M + 2 * l) (K + l)
        (K + M + cmpOff rw.length (l + 1) - 1)) ∧
    (maskedBitsS K rw M).out =
      (List.range M).map (fun l => K + M + cmpOff rw.length M + 2 * l + 1) := by
  have hf := mb_foldl K M rw M
  have hl := cmpBlk_length K M rw M
  refine ⟨?_, ?_⟩
  swap
  · simp only [maskedBitsS, hf, hl, andPairs_eq, List.length_map, List.length_range]
  simp only [maskedBitsS, hf, hl, andPairs_eq, List.length_map, List.length_range]
  congr 1
  refine flatMap_range_congr M _ _ (fun j hj => ?_)
  rw [getD_range_map _ _ hj]
  simp only
  rw [getD_range_map _ _ hj]

end Pure

section Expr

def bitTE (c r : Ex) : Ex := bitE c r (addE c (.num 1))

def ltOkE (n c : Ex) : Ex := ltE c (cpowE n (addE c (.num 1)))

def ltStepE (c r : Ex) : Ex := subE (.num 3) (bitTE c r)

def ltPosE (c b r : Ex) : Ex :=
  .fold r (addE b (.num 1)) (addE (.bv 1) (ltStepE (lift 2 c) (.bv 0)))

def ltLenE (n c : Ex) : Ex := .ifz (ltOkE n c) (.num 1) (ltPosE c (.num 0) n)

def offE (n j : Ex) : Ex :=
  .fold j (.num 0) (addE (.bv 1) (ltLenE (lift 2 n) (divE (.bv 0) (.num 4))))

variable (L : ℕ → List ℕ) (β : List ℕ)

theorem sem_bitTE (c r : Ex) :
    (bitTE c r).sem L β = if (c.sem L β).testBit (r.sem L β) then 1 else 0 := by
  simp only [bitTE, sem_bitE, sem_addE, Ex.sem]
  generalize c.sem L β = x
  generalize r.sem L β = k
  by_cases h : 2 ^ k ≤ x + 1
  · exact bit_eq x k (x + 1) h
  · have hx : x < 2 ^ k := by omega
    rw [min_eq_right (by omega), Nat.div_eq_of_lt (by omega), Nat.testBit_lt_two_pow hx]
    rfl

theorem sem_ltOkE (n c : Ex) :
    (ltOkE n c).sem L β = if c.sem L β < 2 ^ n.sem L β then 1 else 0 := by
  simp only [ltOkE, sem_ltE, sem_cpowE, sem_addE, Ex.sem, lt_min_iff]
  by_cases h : c.sem L β < 2 ^ n.sem L β <;> simp [h]

theorem sem_ltStepE (c r : Ex) : (ltStepE c r).sem L β = ltStep (c.sem L β) (r.sem L β) := by
  simp only [ltStepE, sem_subE, sem_bitTE, Ex.sem, ltStep]
  split_ifs <;> rfl

theorem sem_ltPosE (c b r : Ex) :
    (ltPosE c b r).sem L β = ltPos (c.sem L β) (b.sem L β) (r.sem L β) := by
  simp only [ltPosE, Ex.sem, sem_addE, sem_ltStepE, sem_lift2, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dfold_add]
  rfl

theorem sem_ltLenE (n c : Ex) : (ltLenE n c).sem L β = ltLen (n.sem L β) (c.sem L β) := by
  simp only [ltLenE, Ex.sem, sem_ltOkE, sem_ltPosE, ltLen]
  by_cases h : c.sem L β < 2 ^ n.sem L β <;> simp [h]

theorem sem_offE (n j : Ex) : (offE n j).sem L β = cmpOff (n.sem L β) (j.sem L β) := by
  simp only [offE, Ex.sem, sem_addE, sem_ltLenE, sem_lift2, sem_divE, List.getD_cons_succ,
    List.getD_cons_zero]
  rw [dfold_add, Nat.zero_add]
  rfl

theorem ltLen_le (n c : ℕ) : ltLen n c ≤ 1 + 3 * n := by
  unfold ltLen ltPos
  split_ifs
  · have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range n) => ltStep_le c i)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    omega
  · omega

theorem gd_bitTE {c r : Ex} (hc : c.Gd) (hr : r.Gd) : (bitTE c r).Gd := by
  unfold bitTE
  gdt

theorem gd_ltOkE {n c : Ex} (hn : n.Gd) (hc : c.Gd) : (ltOkE n c).Gd := by
  unfold ltOkE
  gdt

theorem gd_ltStepE {c r : Ex} (hc : c.Gd) (hr : r.Gd) : (ltStepE c r).Gd :=
  gd_subE (gd_num 3) (gd_bitTE hc hr)

theorem gd_ltPosE {c b r : Ex} (hc : c.Gd) (hb : b.Gd) (hr : r.Gd) : (ltPosE c b r).Gd :=
  gd_fold_add hr (gd_addE hb (gd_num 1))
    (gd_addE (gd_bv 1) (gd_ltStepE (gd_lift hc 2) (gd_bv 0))) 3 (fun V L β _ _ i _ a => by
      have := ltStep_le ((lift 2 c).sem L (i :: a :: β)) i
      simp only [sem_addE, sem_ltStepE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero,
        Polynomial.eval_ofNat]
      omega)

theorem gd_ltLenE {n c : Ex} (hn : n.Gd) (hc : c.Gd) : (ltLenE n c).Gd :=
  gd_ifz (gd_ltOkE hn hc) (gd_num 1) (gd_ltPosE hc (gd_num 0) hn)

theorem gd_offE {n j : Ex} (hn : n.Gd) (hj : j.Gd) : (offE n j).Gd := by
  obtain ⟨pn, hpn⟩ := hn.bound
  refine gd_fold_add hj (gd_num 0) (gd_addE (gd_bv 1) (gd_ltLenE (gd_lift hn 2)
    (gd_divE (gd_bv 0) (gd_num 4)))) (1 + 3 * pn) (fun V L β hβ hL i _ a => ?_)
  have h1 := hpn V L β hβ hL
  have h2 := ltLen_le (n.sem L β) (i / 4)
  simp only [sem_addE, sem_ltLenE, sem_lift2, sem_divE, Ex.sem, List.getD_cons_succ,
    List.getD_cons_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat]
  omega

end Expr

section Tail

def pushAll : List Ex → Gen
  | [] => .nil
  | e :: es => .app (.push e) (pushAll es)

theorem sem_pushAll (L : ℕ → List ℕ) (β : List ℕ) :
    ∀ es : List Ex, (pushAll es).sem L β = es.map (fun e => e.sem L β)
  | [] => rfl
  | e :: es => by simp [pushAll, Gen.sem, sem_pushAll L β es]

theorem gd_pushAll : ∀ {es : List Ex}, (∀ e ∈ es, e.Gd) → (pushAll es).Gd
  | [], _ => ggd_nil
  | _ :: _, h => ggd_app (ggd_push (h _ (by simp))) (gd_pushAll (fun e he => h e (by simp [he])))

theorem ser_ltInstrs (k δ c r x w : ℕ) :
    ((ltInstrs c r x w).map (shiftInstr k δ)).flatMap serInstr =
      if c.testBit r then
        [2, shiftIdx k δ x, shiftIdx k δ (w - 1), 2, shiftIdx k δ w, shiftIdx k δ w]
      else
        [2, shiftIdx k δ x, shiftIdx k δ x, 2, shiftIdx k δ (w - 1), shiftIdx k δ (w - 1), 2,
          shiftIdx k δ w, shiftIdx k δ (w + 1)] := by
  unfold ltInstrs
  split_ifs <;> simp [andG, orG, shiftInstr, serInstr]

def ltStepG (q : ℕ) : Gen :=
  .lett (ltPosE (.bv 1) (.bv 2) (.bv 0))
    (.lett (.get q (addE (.bv 7) (.bv 1)))
      (.ifz (bitTE (.bv 3) (.bv 2))
        (pushAll [.num 2, shV (.bv 10) (.bv 9) (.bv 0), shV (.bv 10) (.bv 9) (.bv 0), .num 2,
          shV (.bv 10) (.bv 9) (subE (.bv 1) (.num 1)),
          shV (.bv 10) (.bv 9) (subE (.bv 1) (.num 1)), .num 2,
          shV (.bv 10) (.bv 9) (.bv 1), shV (.bv 10) (.bv 9) (addE (.bv 1) (.num 1))])
        (pushAll [.num 2, shV (.bv 10) (.bv 9) (.bv 0),
          shV (.bv 10) (.bv 9) (subE (.bv 1) (.num 1)), .num 2,
          shV (.bv 10) (.bv 9) (.bv 1), shV (.bv 10) (.bv 9) (.bv 1)])))

theorem gd_ltStepG (q : ℕ) : (ltStepG q).Gd := by
  have h0 := gd_bv 0
  have h1 := gd_bv 1
  have h9 := gd_bv 9
  have h10 := gd_bv 10
  refine ggd_lett (gd_ltPosE (gd_bv 1) (gd_bv 2) (gd_bv 0)) (ggd_lett (gd_get q (gd_addE
    (gd_bv 7) (gd_bv 1))) (ggd_ifz (gd_bitTE (gd_bv 3) (gd_bv 2)) (gd_pushAll ?_)
      (gd_pushAll ?_)))
  all_goals
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact gd_num _ | exact gd_shV h10 h9 (by gdt)

theorem sem_ltStepG (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (j c b l m n o δ k x : ℕ)
    (hx : (L q).getD (o + j) 0 = x) :
    (ltStepG q).sem L (j :: c :: b :: l :: m :: n :: o :: δ :: k :: β) =
      ((ltInstrs c j x (ltPos c b j)).map (shiftInstr k δ)).flatMap serInstr := by
  rw [ser_ltInstrs]
  simp only [ltStepG, Gen.sem, sem_ltPosE, Ex.sem, sem_addE, List.getD_cons_zero,
    List.getD_cons_succ, hx, sem_bitTE]
  by_cases hb : c.testBit j <;> simp [hb, sem_pushAll, sem_shV, Ex.sem]

def cmpBlkG (q : ℕ) : Gen :=
  .lett (addE (addE (.bv 5) (.bv 1)) (offE (.bv 2) (.bv 0)))
    (.lett (divE (.bv 1) (.num 4))
      (.app (.push (.num 1)) (.app (.push (.num 0))
        (.ifz (ltOkE (.bv 4) (.bv 0)) .nil (.loop (.bv 4) (ltStepG q))))))

theorem gd_cmpBlkG (q : ℕ) : (cmpBlkG q).Gd :=
  ggd_lett (gd_addE (gd_addE (gd_bv 5) (gd_bv 1)) (gd_offE (gd_bv 2) (gd_bv 0)))
    (ggd_lett (gd_divE (gd_bv 1) (gd_num 4))
      (ggd_app (ggd_push (gd_num 1)) (ggd_app (ggd_push (gd_num 0))
        (ggd_ifz (gd_ltOkE (gd_bv 4) (gd_bv 0)) ggd_nil (ggd_loop (gd_bv 4) (gd_ltStepG q))))))

theorem sem_cmpBlkG (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (l m o δ k : ℕ)
    (pre rw rest : List ℕ) (hl : L q = pre ++ (rw ++ rest)) (ho : o = pre.length) :
    (cmpBlkG q).sem L (l :: m :: rw.length :: o :: δ :: k :: β) =
      (((ltConstG (k + m + cmpOff rw.length l) rw (l / 4)).1).map (shiftInstr k δ)).flatMap
        serInstr := by
  have hx : ∀ j, j < rw.length → (L q).getD (o + j) 0 = rw.getD j 0 := by
    intro j hj
    rw [ho, getD_mid _ _ _ hl j]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  rw [ltConst_eq]
  by_cases h : l / 4 < 2 ^ rw.length
  · simp only [h, ↓reduceIte]
    simp only [cmpBlkG, Gen.sem, sem_addE, sem_offE, sem_divE, sem_ltOkE, Ex.sem,
      List.getD_cons_zero, List.getD_cons_succ, h, ite_true, one_ne_zero, ite_false]
    rw [flatMap_range_congr _ _ _ (fun j hj =>
      sem_ltStepG q L β j _ _ l m rw.length o δ k _ (hx j hj))]
    simp [List.map_flatMap, List.flatMap_assoc, serInstr, shiftInstr, bitNat]
  · simp only [h, ↓reduceIte]
    simp [cmpBlkG, Gen.sem, sem_offE, sem_ltOkE, Ex.sem, h, serInstr, shiftInstr, bitNat]

def andBlkG : Gen :=
  .lett (addE (addE (.bv 5) (.bv 1)) (offE (.bv 2) (.bv 1)))
    (pushAll [.num 2, shV (.bv 6) (.bv 5) (addE (.bv 6) (.bv 1)),
      shV (.bv 6) (.bv 5)
        (subE (addE (addE (.bv 6) (.bv 2)) (offE (.bv 3) (addE (.bv 1) (.num 1)))) (.num 1)),
      .num 2, shV (.bv 6) (.bv 5) (addE (.bv 0) (mulE (.num 2) (.bv 1))),
      shV (.bv 6) (.bv 5) (addE (.bv 0) (mulE (.num 2) (.bv 1)))])

theorem gd_andBlkG : andBlkG.Gd := by
  have h5 := gd_bv 5
  have h6 := gd_bv 6
  have hf := gd_offE (gd_bv 3) (gd_addE (gd_bv 1) (gd_num 1))
  refine ggd_lett (gd_addE (gd_addE (gd_bv 5) (gd_bv 1)) (gd_offE (gd_bv 2) (gd_bv 1)))
    (gd_pushAll ?_)
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact gd_num _ | exact gd_shV h6 h5 (by gdt)

theorem sem_andBlkG (L : ℕ → List ℕ) (β : List ℕ) (l m n o δ k : ℕ) :
    andBlkG.sem L (l :: m :: n :: o :: δ :: k :: β) =
      ((andG (k + m + cmpOff n m + 2 * l) (k + l) (k + m + cmpOff n (l + 1) - 1)).map
        (shiftInstr k δ)).flatMap serInstr := by
  simp [andBlkG, Gen.sem, sem_pushAll, sem_shV, sem_offE, Ex.sem, andG, shiftInstr, serInstr]

def mbBody (q : ℕ) : Gen :=
  .app (.loop (.bv 0) (.push (.num 0))) (.app (.loop (.bv 0) (cmpBlkG q)) (.loop (.bv 0) andBlkG))

theorem gd_mbBody (q : ℕ) : (mbBody q).Gd :=
  ggd_app (ggd_loop (gd_bv 0) (ggd_push (gd_num 0)))
    (ggd_app (ggd_loop (gd_bv 0) (gd_cmpBlkG q)) (ggd_loop (gd_bv 0) gd_andBlkG))

theorem mb_drop (k m : ℕ) (rw : List ℕ) :
    (maskedBitsS k rw m).instrs.drop k = List.replicate m Instr.coin ++
      (List.range m).flatMap (fun l => (ltConstG (k + m + cmpOff rw.length l) rw (l / 4)).1) ++
      (List.range m).flatMap (fun l => andG (k + m + cmpOff rw.length m + 2 * l) (k + l)
        (k + m + cmpOff rw.length (l + 1) - 1)) := by
  rw [(mb_closed k m rw).1, List.replicate_add]
  simp only [List.append_assoc]
  rw [List.drop_left' (by simp)]

theorem mb_drop_length (k m : ℕ) (rw : List ℕ) :
    ((maskedBitsS k rw m).instrs.drop k).length = 3 * m + cmpOff rw.length m := by
  rw [mb_drop, List.length_append, List.length_append, cmpBlk_length, List.length_replicate,
    List.length_flatMap]
  have e : ∀ l, (andG (k + m + cmpOff rw.length m + 2 * l) (k + l)
      (k + m + cmpOff rw.length (l + 1) - 1)).length = 2 := fun _ => rfl
  simp only [e, listSum_range, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem mb_out_length (k m : ℕ) (rw : List ℕ) : (maskedBitsS k rw m).out.length = m := by
  rw [(mb_closed k m rw).2, List.length_map, List.length_range]

theorem sem_mbBody (q : ℕ) (L : ℕ → List ℕ) (β : List ℕ) (m o δ k : ℕ)
    (pre rw rest : List ℕ) (hl : L q = pre ++ (rw ++ rest)) (ho : o = pre.length) :
    (mbBody q).sem L (m :: rw.length :: o :: δ :: k :: β) =
      (((maskedBitsS k rw m).instrs.drop k).map (shiftInstr k δ)).flatMap serInstr := by
  rw [mb_drop]
  simp only [mbBody, Gen.sem, Ex.sem, List.getD_cons_zero,
    sem_cmpBlkG q L β _ m o δ k pre rw rest hl ho, sem_andBlkG, range_zeros]
  simp [List.map_flatMap, List.flatMap_assoc, List.flatMap_append, List.map_replicate,
    shiftInstr]

def mbTailG (q : ℕ) (k δ o n m : Ex) : Gen :=
  .lett k (.lett (lift 1 δ) (.lett (lift 2 o) (.lett (lift 3 n) (.lett (lift 4 m) (mbBody q)))))

theorem gd_mbTailG (q : ℕ) {k δ o n m : Ex} (hk : k.Gd) (hδ : δ.Gd) (ho : o.Gd) (hn : n.Gd)
    (hm : m.Gd) : (mbTailG q k δ o n m).Gd :=
  ggd_lett hk (ggd_lett (gd_lift hδ 1) (ggd_lett (gd_lift ho 2) (ggd_lett (gd_lift hn 3)
    (ggd_lett (gd_lift hm 4) (gd_mbBody q)))))

theorem sem_mbTailG (q : ℕ) (k δ o n m : Ex) (L : ℕ → List ℕ) (β : List ℕ)
    (pre rw rest : List ℕ) (hl : L q = pre ++ (rw ++ rest)) (ho : o.sem L β = pre.length)
    (hn : n.sem L β = rw.length) :
    (mbTailG q k δ o n m).sem L β =
      (((maskedBitsS (k.sem L β) rw (m.sem L β)).instrs.drop (k.sem L β)).map
        (shiftInstr (k.sem L β) (δ.sem L β))).flatMap serInstr := by
  simp only [mbTailG, Gen.sem, sem_lift, List.drop_succ_cons, List.drop_zero, hn]
  exact sem_mbBody q L β _ _ _ _ pre rw rest hl ho

def mbOutG (k δ n m : Ex) : Gen :=
  .lett k (.lett (lift 1 δ) (.lett (lift 2 n) (.lett (lift 3 m)
    (.loop (.bv 0) (.push (shV (.bv 4) (.bv 3) (addE (addE (addE (addE (.bv 4) (.bv 1))
      (offE (.bv 2) (.bv 1))) (mulE (.num 2) (.bv 0))) (.num 1))))))))

theorem gd_mbOutG {k δ n m : Ex} (hk : k.Gd) (hδ : δ.Gd) (hn : n.Gd) (hm : m.Gd) :
    (mbOutG k δ n m).Gd := by
  have h3 := gd_bv 3
  have h4 := gd_bv 4
  have hf := gd_offE (gd_bv 2) (gd_bv 1)
  exact ggd_lett hk (ggd_lett (gd_lift hδ 1) (ggd_lett (gd_lift hn 2) (ggd_lett (gd_lift hm 3)
    (ggd_loop (gd_bv 0) (ggd_push (gd_shV h4 h3 (by gdt)))))))

theorem sem_mbOutG (k δ n m : Ex) (L : ℕ → List ℕ) (β : List ℕ) (rw : List ℕ)
    (hn : n.sem L β = rw.length) :
    (mbOutG k δ n m).sem L β =
      (maskedBitsS (k.sem L β) rw (m.sem L β)).out.map (shiftIdx (k.sem L β) (δ.sem L β)) := by
  rw [(mb_closed _ _ _).2, List.map_map]
  simp only [mbOutG, Gen.sem, sem_lift, List.drop_succ_cons, List.drop_zero, hn, sem_shV,
    sem_addE, sem_mulE, sem_offE, Ex.sem, List.getD_cons_zero, List.getD_cons_succ,
    flatMap_single_map]
  rfl

def mbCntE (n m : Ex) : Ex := addE (mulE (.num 3) m) (offE n m)

theorem sem_mbCntE (n m : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (mbCntE n m).sem L β = 3 * m.sem L β + cmpOff (n.sem L β) (m.sem L β) := by
  simp [mbCntE, sem_offE, Ex.sem]

theorem gd_mbCntE {n m : Ex} (hn : n.Gd) (hm : m.Gd) : (mbCntE n m).Gd :=
  gd_addE (gd_mulE (gd_num 3) hm) (gd_offE hn hm)

end Tail

section Masked

def jkE : Ex := .get 0 (.num 0)

def jnE : Ex := .get 0 (.num 1)

def jrE : Ex := .get 0 (addE (.num 2) jnE)

theorem gd_jkE : jkE.Gd := gd_get 0 (gd_num 0)

theorem gd_jnE : jnE.Gd := gd_get 0 (gd_num 1)

theorem gd_jrE : jrE.Gd := gd_get 0 (gd_addE (gd_num 2) gd_jnE)

theorem hdr_facts (k R : ℕ) (rw tail : List ℕ) (β : List ℕ) :
    jkE.sem (inL ((k :: rw.length :: rw) ++ (R :: tail))) β = k ∧
      jnE.sem (inL ((k :: rw.length :: rw) ++ (R :: tail))) β = rw.length ∧
      jrE.sem (inL ((k :: rw.length :: rw) ++ (R :: tail))) β = R := by
  have hn : jnE.sem (inL ((k :: rw.length :: rw) ++ (R :: tail))) β = rw.length := rfl
  refine ⟨rfl, hn, ?_⟩
  simp only [jrE, Ex.sem, sem_addE, hn, inL0]
  rw [show 2 + rw.length = (k :: rw.length :: rw).length + 0 by simp; omega,
    getD_mid _ _ _ rfl]
  rfl

end Masked

section EntShift

theorem ser_prodCopies (k r : ℕ) (C D : Sampler) :
    serSampler (prodS k (copiesS k r C) D) =
      (k + r * (C.instrs.length - k) + (D.instrs.drop k).length) ::
        ((List.replicate k Instr.coin).flatMap serInstr ++
          (List.range r).flatMap (fun j => ((C.instrs.drop k).map
            (shiftInstr k (j * instrsWidth (C.instrs.drop k)))).flatMap serInstr) ++
          ((D.instrs.drop k).map (shiftInstr k (r * instrsWidth (C.instrs.drop k)))).flatMap
            serInstr) ++
        ((r * C.out.length + D.out.length) ::
          ((List.range r).flatMap (fun j => C.out.map
              (shiftIdx k (j * instrsWidth (C.instrs.drop k)))) ++
            D.out.map (shiftIdx k (r * instrsWidth (C.instrs.drop k))))) := by
  obtain ⟨h1, h2, h3⟩ := copiesS_closed k r C
  have hl := copiesS_instrs_length k r C
  have ho := copiesS_out_length k r C
  simp only [serSampler, prodS, tailInstrs, h3, Nat.add_sub_cancel_left, List.length_append,
    List.length_map, hl, ho]
  rw [h1, h2]
  simp [List.flatMap_append, List.flatMap_assoc]

def pcBody (q : ℕ) (dc doc : Ex) (dg dO : Gen) : Gen :=
  .app (.push (addE (addE (.bv 7) (mulE (.bv 6) (subE (.bv 4) (.bv 3)))) dc))
    (.app (.loop (.bv 7) (.push (.num 0)))
      (.app (.loop (.bv 6)
          (shInstrsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (.bv 2) (subE (.bv 5) (.bv 4))))
        (.app dg
          (.app (.push (addE (mulE (.bv 6) (.get q (.bv 2))) doc))
            (.app (.loop (.bv 6) (shOutsG q (.bv 8) (mulE (.bv 0) (.bv 1))
              (addE (.bv 3) (.num 1)) (.get q (.bv 3))))
              dO)))))

theorem gd_pcBody (q : ℕ) {dc doc : Ex} {dg dO : Gen} (h1 : dc.Gd) (h2 : doc.Gd) (h3 : dg.Gd)
    (h4 : dO.Gd) : (pcBody q dc doc dg dO).Gd :=
  ggd_app (ggd_push (gd_addE (gd_addE (gd_bv 7) (gd_mulE (gd_bv 6)
      (gd_subE (gd_bv 4) (gd_bv 3)))) h1))
    (ggd_app (ggd_loop (gd_bv 7) (ggd_push (gd_num 0)))
      (ggd_app (ggd_loop (gd_bv 6) (gd_shInstrsG q (gd_bv 8) (gd_mulE (gd_bv 0) (gd_bv 1))
          (gd_bv 2) (gd_subE (gd_bv 5) (gd_bv 4))))
        (ggd_app h3
          (ggd_app (ggd_push (gd_addE (gd_mulE (gd_bv 6) (gd_get q (gd_bv 2))) h2))
            (ggd_app (ggd_loop (gd_bv 6) (gd_shOutsG q (gd_bv 8) (gd_mulE (gd_bv 0) (gd_bv 1))
              (gd_addE (gd_bv 3) (gd_num 1)) (gd_get q (gd_bv 3))))
              h4)))))

theorem sem_pcBody (q : ℕ) (dc doc : Ex) (dg dO : Gen) (L : ℕ → List ℕ) (β : List ℕ)
    (k r : ℕ) (C D : Sampler) (pre rest : List ℕ) (hl : L q = pre ++ (serSampler C ++ rest))
    (w ts oc a n c : ℕ) (hw : w = instrsWidth (C.instrs.drop k))
    (hts : ts = pre.length + 1 + ((C.instrs.take (min k C.instrs.length)).flatMap serInstr).length)
    (hoc : oc = pre.length + 1 + (C.instrs.flatMap serInstr).length)
    (ha : a = min k C.instrs.length) (hn : n = C.instrs.length)
    (hdc : dc.sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) = (D.instrs.drop k).length)
    (hdoc : doc.sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) = D.out.length)
    (hdg : dg.sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      ((D.instrs.drop k).map (shiftInstr k (r * w))).flatMap serInstr)
    (hdO : dO.sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      D.out.map (shiftIdx k (r * w))) :
    (pcBody q dc doc dg dO).sem L (w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      serSampler (prodS k (copiesS k r C) D) := by
  have oC := sam_outLen hl
  have hg := (sam_instrs hl).trans (flatMap_take_drop _ _ C.instrs (min k C.instrs.length))
  have hG : ∀ j, (shInstrsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (.bv 2) (subE (.bv 5) (.bv 4))).sem L
      (j :: w :: ts :: oc :: a :: n :: c :: r :: k :: β) = ((C.instrs.drop k).map
        (shiftInstr k (j * instrsWidth (C.instrs.drop k)))).flatMap serInstr := by
    intro j
    rw [sem_shInstrsG q _ _ _ _ L _ _ (C.instrs.drop (min k C.instrs.length)) _ hg
      (by
        simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hts, List.length_append,
          List.length_singleton])
      (by simp only [Ex.sem, sem_subE, List.getD_cons_succ, List.getD_cons_zero, hn, ha,
        List.length_drop]),
      instrs_drop_min]
    simp only [Ex.sem, sem_mulE, List.getD_cons_succ, List.getD_cons_zero, hw]
  have hO : ∀ j, (shOutsG q (.bv 8) (mulE (.bv 0) (.bv 1)) (addE (.bv 3) (.num 1))
      (.get q (.bv 3))).sem L (j :: w :: ts :: oc :: a :: n :: c :: r :: k :: β) =
      C.out.map (shiftIdx k (j * instrsWidth (C.instrs.drop k))) := by
    intro j
    rw [sem_shOutsG q _ _ _ _ L _ _ C.out rest (sam_outs hl)
      (by
        simp only [Ex.sem, sem_addE, List.getD_cons_succ, List.getD_cons_zero, hoc,
          List.length_append, List.length_cons, List.length_nil]
        omega)
      (by simp only [Ex.sem, List.getD_cons_succ, List.getD_cons_zero, hoc, oC])]
    simp only [Ex.sem, sem_mulE, List.getD_cons_succ, List.getD_cons_zero, hw]
  have hm : C.instrs.length - min k C.instrs.length = C.instrs.length - k := by omega
  rw [ser_prodCopies]
  simp only [pcBody, Gen.sem, hG, hO, hdg, hdO, sem_addE, hdc, hdoc]
  simp only [Ex.sem, sem_mulE, sem_subE, List.getD_cons_succ, List.getD_cons_zero, hn, ha, hoc,
    oC, hm]
  rw [range_zeros]
  subst hw
  simp

def pcSInstr (q : ℕ) (k r o dc doc : Ex) (dg dO : Gen) : Gen :=
  .lett k (.lett (lift 1 r) (.lett (lift 2 o) (.lett (.get q (.bv 0))
    (.lett (minE (.bv 3) (.bv 0)) (.lett (gptrQ q (addE (.bv 2) (.num 1)) (.bv 1))
      (.lett (gptrQ q (addE (.bv 3) (.num 1)) (.bv 1))
        (.lett (subE (widthQ q (addE (.bv 4) (.num 1)) (.bv 3))
            (widthQ q (addE (.bv 4) (.num 1)) (.bv 2)))
          (pcBody q dc doc dg dO))))))))

theorem gd_pcSInstr (q : ℕ) {k r o dc doc : Ex} {dg dO : Gen} (hk : k.Gd) (hr : r.Gd) (ho : o.Gd)
    (h1 : dc.Gd) (h2 : doc.Gd) (h3 : dg.Gd) (h4 : dO.Gd) : (pcSInstr q k r o dc doc dg dO).Gd :=
  ggd_lett hk (ggd_lett (gd_lift hr 1) (ggd_lett (gd_lift ho 2) (ggd_lett (gd_get q (gd_bv 0))
    (ggd_lett (gd_minE (gd_bv 3) (gd_bv 0))
      (ggd_lett (gd_gptrQ q (gd_addE (gd_bv 2) (gd_num 1)) (gd_bv 1))
        (ggd_lett (gd_gptrQ q (gd_addE (gd_bv 3) (gd_num 1)) (gd_bv 1))
          (ggd_lett (gd_subE (gd_widthQ q (gd_addE (gd_bv 4) (gd_num 1)) (gd_bv 3))
              (gd_widthQ q (gd_addE (gd_bv 4) (gd_num 1)) (gd_bv 2)))
            (gd_pcBody q h1 h2 h3 h4))))))))

theorem sem_pcSInstr (q : ℕ) (k r o dc doc : Ex) (dg dO : Gen) (L : ℕ → List ℕ) (β : List ℕ)
    (C D : Sampler) (pre rest : List ℕ) (hl : L q = pre ++ (serSampler C ++ rest))
    (ho : o.sem L β = pre.length)
    (hdc : ∀ w ts oc a n, dc.sem L (w :: ts :: oc :: a :: n :: pre.length :: r.sem L β ::
      k.sem L β :: β) = (D.instrs.drop (k.sem L β)).length)
    (hdoc : ∀ w ts oc a n, doc.sem L (w :: ts :: oc :: a :: n :: pre.length :: r.sem L β ::
      k.sem L β :: β) = D.out.length)
    (hdg : ∀ w ts oc a n, dg.sem L (w :: ts :: oc :: a :: n :: pre.length :: r.sem L β ::
      k.sem L β :: β) =
        ((D.instrs.drop (k.sem L β)).map (shiftInstr (k.sem L β) (r.sem L β * w))).flatMap serInstr)
    (hdO : ∀ w ts oc a n, dO.sem L (w :: ts :: oc :: a :: n :: pre.length :: r.sem L β ::
      k.sem L β :: β) = D.out.map (shiftIdx (k.sem L β) (r.sem L β * w))) :
    (pcSInstr q k r o dc doc dg dO).sem L β =
      serSampler (prodS (k.sem L β) (copiesS (k.sem L β) (r.sem L β) C) D) := by
  simp only [pcSInstr, Gen.sem, sem_lift1, sem_lift2, ho]
  generalize k.sem L β = kv at hdc hdoc hdg hdO ⊢
  generalize r.sem L β = rv at hdc hdoc hdg hdO ⊢
  have e1 : (Ex.get q (.bv 0)).sem L (pre.length :: rv :: kv :: β) = C.instrs.length := by
    simp only [Ex.sem, List.getD_cons_zero]
    exact sam_count hl
  rw [e1]
  have e2 : (minE (.bv 3) (.bv 0)).sem L (C.instrs.length :: pre.length :: rv :: kv :: β) =
      min kv C.instrs.length := by
    simp only [sem_minE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
  rw [e2]
  have e3 : (gptrQ q (addE (.bv 2) (.num 1)) (.bv 1)).sem L
      (min kv C.instrs.length :: C.instrs.length :: pre.length :: rv :: kv :: β) =
      pre.length + 1 + (C.instrs.flatMap serInstr).length := by
    rw [sem_gptrQ]
    exact sam_outPos hl
  rw [e3]
  have e4 : (gptrQ q (addE (.bv 3) (.num 1)) (.bv 1)).sem L
      ((pre.length + 1 + (C.instrs.flatMap serInstr).length) :: min kv C.instrs.length ::
        C.instrs.length :: pre.length :: rv :: kv :: β) =
      pre.length + 1 + ((C.instrs.take (min kv C.instrs.length)).flatMap serInstr).length := by
    rw [sem_gptrQ]
    exact sam_ptr hl _ (min_le_right _ _)
  rw [e4, sem_subE,
    sem_widthQ q _ _ L _ (pre ++ [C.instrs.length]) C.instrs _ (sam_instrs hl) ?_ C.instrs.length ?_
      le_rfl,
    sem_widthQ q _ _ L _ (pre ++ [C.instrs.length]) C.instrs _ (sam_instrs hl) ?_
      (min kv C.instrs.length) ?_ (min_le_right _ _),
    List.take_of_length_le le_rfl]
  · exact sem_pcBody q dc doc dg dO L β kv rv C D pre rest hl _ _ _ _ _ _
      (by rw [instrs_take_min, instrsWidth_drop_eq]) rfl rfl rfl rfl (hdc _ _ _ _ _)
      (hdoc _ _ _ _ _) (hdg _ _ _ _ _) (hdO _ _ _ _ _)
  all_goals simp [Ex.sem]

def jmE : Ex := mulE (.num 4) jrE

def joE : Ex := addE (.num 3) jnE

theorem gd_jmE : jmE.Gd := gd_mulE (gd_num 4) gd_jrE

theorem gd_joE : joE.Gd := gd_addE (gd_num 3) gd_jnE

def constTailG : Gen := .loop (lift 8 jmE) (pushAll [.num 1, .num 0])

def constOutG : Gen :=
  .loop (lift 8 jmE) (.push (shV (.bv 8) (mulE (.bv 7) (.bv 1)) (addE (.bv 8) (.bv 0))))

theorem gd_constTailG : constTailG.Gd :=
  ggd_loop (gd_lift gd_jmE 8) (gd_pushAll (fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact gd_num _))

theorem gd_constOutG : constOutG.Gd :=
  ggd_loop (gd_lift gd_jmE 8)
    (ggd_push (gd_shV (gd_bv 8) (gd_mulE (gd_bv 7) (gd_bv 1)) (gd_addE (gd_bv 8) (gd_bv 0))))

def entShiftG : Gen :=
  .app (pcSInstr 0 jkE jmE joE (lift 8 jmE) (lift 8 jmE) constTailG constOutG)
    (pcSInstr 0 jkE jmE (samEndE 0 joE) (lift 8 (mbCntE jnE jmE)) (lift 8 jmE)
      (mbTailG 0 (.bv 7) (mulE (.bv 6) (.bv 0)) (lift 8 (.num 2)) (lift 8 jnE) (lift 8 jmE))
      (mbOutG (.bv 7) (mulE (.bv 6) (.bv 0)) (lift 8 jnE) (lift 8 jmE)))

theorem gd_entShiftG : entShiftG.Gd :=
  ggd_app (gd_pcSInstr 0 gd_jkE gd_jmE gd_joE (gd_lift gd_jmE 8) (gd_lift gd_jmE 8) gd_constTailG
      gd_constOutG)
    (gd_pcSInstr 0 gd_jkE gd_jmE (gd_samEndE 0 gd_joE) (gd_lift (gd_mbCntE gd_jnE gd_jmE) 8)
      (gd_lift gd_jmE 8)
      (gd_mbTailG 0 (gd_bv 7) (gd_mulE (gd_bv 6) (gd_bv 0)) (gd_lift (gd_num 2) 8)
        (gd_lift gd_jnE 8) (gd_lift gd_jmE 8))
      (gd_mbOutG (gd_bv 7) (gd_mulE (gd_bv 6) (gd_bv 0)) (gd_lift gd_jnE 8) (gd_lift gd_jmE 8)))

theorem constS_drop (k : ℕ) (y : Word) : (constS k y).instrs.drop k = y.map Instr.const :=
  List.drop_left' (by simp)

theorem sem_entShiftG (k : ℕ) (rw : List ℕ) (R : ℕ) (C₀ C₁ : Sampler) (rest : List ℕ) :
    entShiftG.sem (inL (k :: rw.length :: rw ++ R :: serSampler C₀ ++ serSampler C₁ ++ rest)) [] =
      serSampler (entShiftS k rw R C₀ C₁).1 ++ serSampler (entShiftS k rw R C₀ C₁).2 := by
  have e : k :: rw.length :: rw ++ R :: serSampler C₀ ++ serSampler C₁ ++ rest =
      (k :: rw.length :: rw) ++ (R :: (serSampler C₀ ++ (serSampler C₁ ++ rest))) := by simp
  rw [e]
  set l := (k :: rw.length :: rw) ++ (R :: (serSampler C₀ ++ (serSampler C₁ ++ rest))) with hl
  have hk : ∀ β, jkE.sem (inL l) β = k := fun β => (hdr_facts k R rw _ β).1
  have hn : ∀ β, jnE.sem (inL l) β = rw.length := fun β => (hdr_facts k R rw _ β).2.1
  have hr : ∀ β, jrE.sem (inL l) β = R := fun β => (hdr_facts k R rw _ β).2.2
  have hm : ∀ β, jmE.sem (inL l) β = 4 * R := fun β => by
    simp only [jmE, sem_mulE, Ex.sem, hr]
  have h0 : inL l 0 = (k :: rw.length :: rw ++ [R]) ++
      (serSampler C₀ ++ (serSampler C₁ ++ rest)) := by simp [inL0, hl]
  have h1 : inL l 0 = (k :: rw.length :: rw ++ [R] ++ serSampler C₀) ++
      (serSampler C₁ ++ rest) := by simp [inL0, hl]
  have h2 : inL l 0 = [k, rw.length] ++
      (rw ++ (R :: (serSampler C₀ ++ (serSampler C₁ ++ rest)))) := by simp [inL0, hl]
  have ho0 : joE.sem (inL l) [] = (k :: rw.length :: rw ++ [R]).length := by
    simp only [joE, sem_addE, Ex.sem, hn, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have ho1 : (samEndE 0 joE).sem (inL l) [] =
      (k :: rw.length :: rw ++ [R] ++ serSampler C₀).length := by
    rw [sem_samEndE_of 0 joE _ [] _ _ C₀ h0 ho0]
    simp only [List.length_append]
  simp only [entShiftG, Gen.sem, entShiftS]
  rw [sem_pcSInstr 0 _ _ _ _ _ _ _ _ [] C₀ (constS k (List.replicate (4 * R) false)) _ _ h0 ho0
      (fun w ts oc a n => ?_) (fun w ts oc a n => ?_) (fun w ts oc a n => ?_)
      (fun w ts oc a n => ?_),
    sem_pcSInstr 0 _ _ _ _ _ _ _ _ [] C₁ (maskedBitsS k rw (4 * R)) _ _ h1 ho1
      (fun w ts oc a n => ?_) (fun w ts oc a n => ?_) (fun w ts oc a n => ?_)
      (fun w ts oc a n => ?_), hk, hm]
  · rw [sem_lift, hk, mb_drop_length]
    simp [sem_mbCntE, hn, hm]
  · rw [sem_lift, mb_out_length, hm]
  · rw [sem_mbTailG 0 _ _ _ _ _ _ _ [k, rw.length] rw _ h2 rfl rfl]
    simp only [Ex.sem, sem_mulE, sem_lift, List.getD_cons_succ, List.getD_cons_zero, hm, hk,
      List.drop_succ_cons, List.drop_zero]
  · rw [sem_mbOutG _ _ _ _ _ _ rw rfl]
    simp only [Ex.sem, sem_mulE, sem_lift, List.getD_cons_succ, List.getD_cons_zero, hm, hk,
      List.drop_succ_cons, List.drop_zero]
  · rw [sem_lift, hm, hk, constS_drop]
    simp
  · rw [sem_lift, hm]
    simp [constS]
  · rw [hk, hm, constS_drop, List.map_map, List.map_replicate, flatMap_rep]
    simp only [constTailG, Gen.sem, sem_lift, List.drop_succ_cons, List.drop_zero, hm,
      sem_pushAll]
    simp [shiftInstr, serInstr, bitNat, Ex.sem]
  · rw [hk, hm]
    simp only [constOutG, Gen.sem, sem_lift, List.drop_succ_cons, List.drop_zero, hm,
      sem_shV, sem_mulE, sem_addE, Ex.sem, List.getD_cons_zero, List.getD_cons_succ,
      flatMap_single_map]
    simp [constS, List.map_map, Function.comp_def]

end EntShift

end B0016.Poly
