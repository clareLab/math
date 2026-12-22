module

public import B0016.Circuit.Ops
public import B0016.Defs.Leaf

@[expose] public section

namespace B0016

open B0016.Statements Real

def readBits (w : Word) : List ℕ → ℕ
  | [] => 0
  | i :: is => (bitAt w i).toNat + 2 * readBits w is

private def bval : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bval bs

private theorem readBits_eq (w : Word) (rw : List ℕ) : readBits w rw = bval (rw.map (bitAt w)) := by
  induction rw with
  | nil => rfl
  | cons i is ih => simp [readBits, bval, ih]

private theorem bval_lt (bs : List Bool) : bval bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bval]
  | cons b bs ih =>
    simp only [bval, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem readBits_congr (w w' : Word) (rw : List ℕ) (h : ∀ i ∈ rw, bitAt w i = bitAt w' i) :
    readBits w rw = readBits w' rw := by
  rw [readBits_eq, readBits_eq, List.map_congr_left h]

private theorem getD_eq_get (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

private theorem detVals_app (gs hs : List Instr) (w : Word) (h : Deterministic gs) :
    detVals (gs ++ hs) w = detVals gs w ++ detVals hs (w ++ detVals gs w) := by
  induction gs generalizing w with
  | nil => simp [detVals]
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    cases a with
    | coin => simp [detInstr] at ha
    | const b => simp [detVals, ih _ hgs]
    | nand i j => simp [detVals, ih _ hgs]
    | oracle N body => simp [detInstr] at ha

private theorem detVals_len (gs : List Instr) (w : Word) (h : Deterministic gs) :
    (detVals gs w).length = gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons a gs ih =>
    rw [deterministic_cons] at h
    obtain ⟨ha, hgs⟩ := h
    cases a with
    | coin => simp [detInstr] at ha
    | const b => simp [detVals, ih _ hgs]
    | nand i j => simp [detVals, ih _ hgs]
    | oracle N body => simp [detInstr] at ha

private theorem bitAt_snoc (v : Word) (b : Bool) : bitAt (v ++ [b]) v.length = b := by
  rw [show v.length = v.length + 0 from rfl, bitAt_append_right]
  rfl

private theorem andG_det (p x g : ℕ) : Deterministic (andG p x g) := by
  simp [Deterministic, andG, detInstr]

private theorem orG_det (p x g : ℕ) : Deterministic (orG p x g) := by
  simp [Deterministic, orG, detInstr]

private theorem detVals_andG (v : Word) (x g : ℕ) :
    detVals (andG v.length x g) v = [!(bitAt v x && bitAt v g), bitAt v x && bitAt v g] := by
  simp only [andG, detVals, bitAt_snoc, Bool.and_self, Bool.not_not]

private theorem detVals_orG (v : Word) (x g : ℕ) (hg : g < v.length) :
    detVals (orG v.length x g) v = [!bitAt v x, !bitAt v g, bitAt v x || bitAt v g] := by
  have h1 : bitAt (v ++ [!bitAt v x]) g = bitAt v g := bitAt_append_left _ _ _ hg
  have h2 : ∀ a b : Bool, bitAt (v ++ [a] ++ [b]) v.length = a := fun a b => by
    rw [bitAt_append_left _ _ _ (by simp), bitAt_snoc]
  have h3 : ∀ a b : Bool, bitAt (v ++ [a] ++ [b]) (v.length + 1) = b := fun a b => by
    have := bitAt_snoc (v ++ [a]) b
    simpa using this
  simp only [orG, detVals, h1, h2, h3, Bool.and_self]
  simp

private def ltSpec (c : ℕ) : ℕ → Bool → List Bool → Bool
  | _, g, [] => g
  | r, g, b :: bs => ltSpec c (r + 1) (if c.testBit r then b && g else b || g) bs

private theorem ltSpec_eq (c : ℕ) (bs : List Bool) :
    ∀ (r a : ℕ) (G : Bool), a < 2 ^ r → G = decide (c % 2 ^ r < a) →
      ltSpec c r G bs =
        decide (c % 2 ^ (r + bs.length) < a + 2 ^ r * bval bs) := by
  induction bs with
  | nil =>
    intro r a G _ hG
    simp [ltSpec, hG, bval]
  | cons b bs ih =>
    intro r a G ha hG
    have hP : 0 < 2 ^ r := by positivity
    have hlo : c % 2 ^ r < 2 ^ r := Nat.mod_lt _ hP
    have hq : c / 2 ^ r % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hbound : a + 2 ^ r * b.toNat < 2 ^ (r + 1) := by
      rw [Nat.pow_succ]
      cases b <;> simp <;> omega
    have hG' : (if c.testBit r then b && G else b || G) =
        decide (c % 2 ^ (r + 1) < a + 2 ^ r * b.toNat) := by
      rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, hG]
      generalize c / 2 ^ r % 2 = q at hq ⊢
      generalize c % 2 ^ r = lo at hlo ⊢
      generalize 2 ^ r = P at hP hlo ha ⊢
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> cases b <;> simp <;> omega
    simp only [ltSpec]
    have hb : bval (b :: bs) = b.toNat + 2 * bval bs := rfl
    rw [ih (r + 1) (a + 2 ^ r * b.toNat) _ hbound hG', hb, List.length_cons]
    have e1 : r + 1 + bs.length = r + (bs.length + 1) := by omega
    have e2 : a + 2 ^ r * b.toNat + 2 ^ (r + 1) * bval bs =
        a + 2 ^ r * (b.toNat + 2 * bval bs) := by
      rw [Nat.pow_succ]
      ring
    rw [e1, e2]

private theorem ltFold_spec (c : ℕ) (xs : List ℕ) :
    ∀ (r p : ℕ) (v : Word) (g : ℕ), v.length = p → g < p → (∀ x ∈ xs, x < p) →
      Deterministic (ltFold c r p g xs).1 ∧
      (ltFold c r p g xs).2 < p + (ltFold c r p g xs).1.length ∧
      bitAt (v ++ detVals (ltFold c r p g xs).1 v) (ltFold c r p g xs).2 =
        ltSpec c r (bitAt v g) (xs.map (bitAt v)) := by
  induction xs with
  | nil =>
    intro r p v g hp hg _
    simp [ltFold, ltSpec, deterministic_nil, detVals, hg]
  | cons x xs ih =>
    intro r p v g hp hg hxs
    subst hp
    have hxs' : ∀ y ∈ xs, y < v.length := fun y hy => hxs y (by simp [hy])
    by_cases hc : c.testBit r = true
    · have e : ltFold c r v.length g (x :: xs) =
          (andG v.length x g ++ (ltFold c (r + 1) (v.length + 2) (v.length + 1) xs).1,
            (ltFold c (r + 1) (v.length + 2) (v.length + 1) xs).2) := by
        simp [ltFold, hc]
      obtain ⟨d, b, w⟩ := ih (r + 1) (v.length + 2)
        (v ++ [!(bitAt v x && bitAt v g), bitAt v x && bitAt v g]) (v.length + 1) (by simp)
        (by omega) (fun y hy => by have := hxs' y hy; omega)
      have hw1 : bitAt (v ++ [!(bitAt v x && bitAt v g), bitAt v x && bitAt v g]) (v.length + 1) =
          (bitAt v x && bitAt v g) := by
        rw [bitAt_append_right]
        rfl
      have hmap : xs.map (bitAt (v ++ [!(bitAt v x && bitAt v g), bitAt v x && bitAt v g])) =
          xs.map (bitAt v) :=
        List.map_congr_left fun y hy => bitAt_append_left _ _ _ (hxs' y hy)
      rw [e]
      refine ⟨deterministic_append.mpr ⟨andG_det _ _ _, d⟩, ?_, ?_⟩
      · simp only [andG, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [detVals_app _ _ _ (andG_det _ _ _), detVals_andG, ← List.append_assoc, w, hw1, hmap]
        simp [ltSpec, hc]
    · have e : ltFold c r v.length g (x :: xs) =
          (orG v.length x g ++ (ltFold c (r + 1) (v.length + 3) (v.length + 2) xs).1,
            (ltFold c (r + 1) (v.length + 3) (v.length + 2) xs).2) := by
        simp [ltFold, hc]
      obtain ⟨d, b, w⟩ := ih (r + 1) (v.length + 3)
        (v ++ [!bitAt v x, !bitAt v g, bitAt v x || bitAt v g]) (v.length + 2) (by simp)
        (by omega) (fun y hy => by have := hxs' y hy; omega)
      have hw1 : bitAt (v ++ [!bitAt v x, !bitAt v g, bitAt v x || bitAt v g]) (v.length + 2) =
          (bitAt v x || bitAt v g) := by
        rw [bitAt_append_right]
        rfl
      have hmap : xs.map (bitAt (v ++ [!bitAt v x, !bitAt v g, bitAt v x || bitAt v g])) =
          xs.map (bitAt v) :=
        List.map_congr_left fun y hy => bitAt_append_left _ _ _ (hxs' y hy)
      rw [e]
      refine ⟨deterministic_append.mpr ⟨orG_det _ _ _, d⟩, ?_, ?_⟩
      · simp only [orG, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [detVals_app _ _ _ (orG_det _ _ _), detVals_orG _ _ _ hg, ← List.append_assoc, w, hw1,
          hmap]
        simp [ltSpec, hc]

private theorem ltConstG_spec (v : Word) (xs : List ℕ) (c : ℕ) (hxs : ∀ x ∈ xs, x < v.length) :
    Deterministic (ltConstG v.length xs c).1 ∧
    (ltConstG v.length xs c).2 < v.length + (ltConstG v.length xs c).1.length ∧
    bitAt (v ++ detVals (ltConstG v.length xs c).1 v) (ltConstG v.length xs c).2 =
      decide (c < readBits v xs) := by
  have hlt : readBits v xs < 2 ^ xs.length := by
    rw [readBits_eq]
    simpa using bval_lt (xs.map (bitAt v))
  by_cases hc : c < 2 ^ xs.length
  · have e : ltConstG v.length xs c =
        (Instr.const false :: (ltFold c 0 (v.length + 1) v.length xs).1,
          (ltFold c 0 (v.length + 1) v.length xs).2) := by
      simp [ltConstG, hc]
    obtain ⟨d, b, w⟩ := ltFold_spec c xs 0 (v.length + 1) (v ++ [false]) v.length (by simp)
      (by omega) (fun x hx => by have := hxs x hx; omega)
    have hmap : xs.map (bitAt (v ++ [false])) = xs.map (bitAt v) :=
      List.map_congr_left fun y hy => bitAt_append_left _ _ _ (hxs y hy)
    rw [e]
    refine ⟨deterministic_cons.mpr ⟨rfl, d⟩, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [detVals]
      rw [show v ++ false :: detVals (ltFold c 0 (v.length + 1) v.length xs).1 (v ++ [false]) =
          v ++ [false] ++ detVals (ltFold c 0 (v.length + 1) v.length xs).1 (v ++ [false]) by
        simp, w, bitAt_snoc, hmap]
      rw [ltSpec_eq c (xs.map (bitAt v)) 0 0 false (by norm_num) (by simp)]
      rw [decide_eq_decide, readBits_eq]
      simp only [Nat.zero_add, pow_zero, one_mul, List.length_map]
      rw [Nat.mod_eq_of_lt hc]
  · have e : ltConstG v.length xs c = ([Instr.const false], v.length) := by
      simp [ltConstG, hc]
    rw [e]
    refine ⟨deterministic_cons.mpr ⟨rfl, deterministic_nil⟩, by simp, ?_⟩
    simp only [detVals]
    rw [bitAt_snoc]
    symm
    simp only [decide_eq_false_iff_not, not_lt]
    omega

private theorem andPairs_spec (pairs : List (ℕ × ℕ)) :
    ∀ (p : ℕ) (v : Word), v.length = p → (∀ q ∈ pairs, q.1 < p ∧ q.2 < p) →
      Deterministic (andPairsG p pairs).1 ∧
      (andPairsG p pairs).2.map (bitAt (v ++ detVals (andPairsG p pairs).1 v)) =
        pairs.map (fun q => bitAt v q.1 && bitAt v q.2) := by
  induction pairs with
  | nil =>
    intro p v _ _
    simp [andPairsG, deterministic_nil]
  | cons q ps ih =>
    intro p v hp hq
    subst hp
    have hps : ∀ q' ∈ ps, q'.1 < v.length ∧ q'.2 < v.length := fun q' h => hq q' (by simp [h])
    have e : andPairsG v.length (q :: ps) =
        (andG v.length q.1 q.2 ++ (andPairsG (v.length + 2) ps).1,
          (v.length + 1) :: (andPairsG (v.length + 2) ps).2) := by
      simp [andPairsG]
    obtain ⟨d, w⟩ := ih (v.length + 2)
      (v ++ [!(bitAt v q.1 && bitAt v q.2), bitAt v q.1 && bitAt v q.2]) (by simp)
      (fun q' h => ⟨by have := (hps q' h).1; omega, by have := (hps q' h).2; omega⟩)
    have hmap : ps.map (fun q' => bitAt (v ++ [!(bitAt v q.1 && bitAt v q.2),
        bitAt v q.1 && bitAt v q.2]) q'.1 && bitAt (v ++ [!(bitAt v q.1 && bitAt v q.2),
        bitAt v q.1 && bitAt v q.2]) q'.2) = ps.map (fun q' => bitAt v q'.1 && bitAt v q'.2) :=
      List.map_congr_left fun q' h => by
        rw [bitAt_append_left _ _ _ (hps q' h).1, bitAt_append_left _ _ _ (hps q' h).2]
    rw [e]
    refine ⟨deterministic_append.mpr ⟨andG_det _ _ _, d⟩, ?_⟩
    rw [detVals_app _ _ _ (andG_det _ _ _), detVals_andG, ← List.append_assoc]
    simp only [List.map_cons]
    rw [w, hmap]
    congr 1
    rw [bitAt_append_left _ _ _ (by simp), bitAt_append_right]
    rfl

private theorem andPairsG_out_length (pairs : List (ℕ × ℕ)) :
    ∀ p : ℕ, (andPairsG p pairs).2.length = pairs.length := by
  induction pairs with
  | nil => intro p; simp [andPairsG]
  | cons q ps ih => intro p; simp [andPairsG, ih]

private def cmpStep (n0 : ℕ) (rw : List ℕ) (acc : List Instr × List ℕ) (l : ℕ) :
    List Instr × List ℕ :=
  let t := ltConstG (n0 + acc.1.length) rw (l / 4)
  (acc.1 ++ t.1, acc.2 ++ [t.2])

private theorem cmp_fold (rw : List ℕ) (v : Word) (hrw : ∀ i ∈ rw, i < v.length) :
    ∀ (ls : List ℕ) (acc : List Instr × List ℕ), Deterministic acc.1 →
      (∀ o ∈ acc.2, o < v.length + acc.1.length) →
      Deterministic (ls.foldl (cmpStep v.length rw) acc).1 ∧
      (∀ o ∈ (ls.foldl (cmpStep v.length rw) acc).2,
        o < v.length + (ls.foldl (cmpStep v.length rw) acc).1.length) ∧
      (ls.foldl (cmpStep v.length rw) acc).2.map
          (bitAt (v ++ detVals (ls.foldl (cmpStep v.length rw) acc).1 v)) =
        acc.2.map (bitAt (v ++ detVals acc.1 v)) ++
          ls.map (fun l => decide (l / 4 < readBits v rw)) := by
  intro ls
  induction ls with
  | nil =>
    intro acc hd hb
    exact ⟨hd, hb, by simp⟩
  | cons l ls ih =>
    intro acc hd hb
    rw [List.foldl_cons]
    have hul : (v ++ detVals acc.1 v).length = v.length + acc.1.length := by
      simp [detVals_len _ _ hd]
    obtain ⟨d, b, w⟩ := ltConstG_spec (v ++ detVals acc.1 v) rw (l / 4)
      (fun i hi => by have := hrw i hi; omega)
    rw [hul] at d b w
    have hacc : cmpStep v.length rw acc l =
        (acc.1 ++ (ltConstG (v.length + acc.1.length) rw (l / 4)).1,
          acc.2 ++ [(ltConstG (v.length + acc.1.length) rw (l / 4)).2]) := rfl
    have hd' : Deterministic (cmpStep v.length rw acc l).1 := by
      rw [hacc]
      exact deterministic_append.mpr ⟨hd, d⟩
    have hb' : ∀ o ∈ (cmpStep v.length rw acc l).2,
        o < v.length + (cmpStep v.length rw acc l).1.length := by
      rw [hacc]
      intro o ho
      simp only [List.mem_append, List.mem_singleton] at ho
      simp only [List.length_append]
      rcases ho with ho | ho
      · have := hb o ho
        omega
      · omega
    obtain ⟨d', b', w'⟩ := ih _ hd' hb'
    refine ⟨d', b', ?_⟩
    rw [w', hacc]
    rw [detVals_app _ _ _ hd, ← List.append_assoc, List.map_append, List.map_singleton, w]
    have hold : acc.2.map (bitAt (v ++ detVals acc.1 v ++
        detVals (ltConstG (v.length + acc.1.length) rw (l / 4)).1 (v ++ detVals acc.1 v))) =
        acc.2.map (bitAt (v ++ detVals acc.1 v)) :=
      List.map_congr_left fun o ho => bitAt_append_left _ _ _ (by rw [hul]; exact hb o ho)
    have hval : readBits (v ++ detVals acc.1 v) rw = readBits v rw :=
      readBits_congr _ _ rw fun i hi => bitAt_append_left _ _ _ (hrw i hi)
    rw [hold, hval]
    simp

theorem maskedBitsS_out_length (k : ℕ) (rw : List ℕ) (L : ℕ) :
    (maskedBitsS k rw L).out.length = L := by
  simp [maskedBitsS, andPairsG_out_length]

private theorem prob_masked (A : Approximator) (rw : List ℕ) (L : ℕ) (σ y : Word)
    (hrw : ∀ i ∈ rw, i < σ.length) :
    prob A (fixS σ (maskedBitsS σ.length rw L)) y =
      (∑ u ∈ words L, if (List.range L).map (fun l => bitAt u l && decide (l / 4 < readBits σ rw))
        = y then (1 : ℝ) else 0) / 2 ^ L := by
  set cmp := (List.range L).foldl (cmpStep (σ.length + L) rw) ([], []) with hcmp
  set ands := andPairsG (σ.length + L + cmp.1.length)
    ((List.range L).map fun l => (σ.length + l, cmp.2.getD l 0)) with hands
  have hM : maskedBitsS σ.length rw L =
      ⟨List.replicate (σ.length + L) Instr.coin ++ cmp.1 ++ ands.1, ands.2⟩ := rfl
  rw [prob_fixS, hM]
  have hdrop : (List.replicate (σ.length + L) Instr.coin ++ cmp.1 ++ ands.1).drop σ.length =
      List.replicate L Instr.coin ++ (cmp.1 ++ ands.1) := by
    rw [← List.replicate_append_replicate]
    simp only [List.append_assoc]
    exact List.drop_left' (by simp)
  rw [hdrop, expect_coins, sum_words]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hv0 : (σ ++ List.ofFn τ).length = σ.length + L := by simp
  have hrw0 : ∀ i ∈ rw, i < (σ ++ List.ofFn τ).length := fun i hi => by
    have := hrw i hi
    omega
  obtain ⟨dc, bc, wc⟩ := cmp_fold rw (σ ++ List.ofFn τ) hrw0 (List.range L) ([], [])
    deterministic_nil (by simp)
  rw [hv0] at dc bc wc
  rw [← hcmp] at dc bc wc
  have hval : readBits (σ ++ List.ofFn τ) rw = readBits σ rw :=
    readBits_congr _ _ rw fun i hi => bitAt_append_left _ _ _ (hrw i hi)
  rw [hval] at wc
  simp only [List.map_nil, List.nil_append] at wc
  have hcl : cmp.2.length = L := by
    have := congrArg List.length wc
    simpa using this
  set V1 := σ ++ List.ofFn τ ++ detVals cmp.1 (σ ++ List.ofFn τ) with hV1
  have hV1l : V1.length = σ.length + L + cmp.1.length := by
    simp [hV1, detVals_len _ _ dc]
    omega
  obtain ⟨da, wa⟩ := andPairs_spec ((List.range L).map fun l => (σ.length + l, cmp.2.getD l 0))
    (σ.length + L + cmp.1.length) V1 hV1l (fun q hq => by
      simp only [List.mem_map, List.mem_range] at hq
      obtain ⟨l, hl, rfl⟩ := hq
      refine ⟨show σ.length + l < _ by omega, show cmp.2.getD l 0 < _ from ?_⟩
      have : cmp.2.getD l 0 ∈ cmp.2 := by
        rw [getD_eq_get cmp.2 l (by omega)]
        exact List.getElem_mem _
      have := bc _ this
      omega)
  rw [← hands] at da wa
  have hdet : Deterministic (cmp.1 ++ ands.1) := deterministic_append.mpr ⟨dc, da⟩
  rw [expect_det _ _ _ _ hdet]
  rw [detVals_app _ _ _ dc, ← List.append_assoc, ← hV1, wa]
  have hfin : ((List.range L).map fun l => (σ.length + l, cmp.2.getD l 0)).map
      (fun q => bitAt V1 q.1 && bitAt V1 q.2) =
      (List.range L).map (fun l => bitAt (List.ofFn τ) l && decide (l / 4 < readBits σ rw)) := by
    rw [List.map_map]
    refine List.map_congr_left fun l hl => ?_
    rw [List.mem_range] at hl
    simp only [Function.comp_apply]
    have h1 : bitAt V1 (σ.length + l) = bitAt (List.ofFn τ) l := by
      rw [hV1, bitAt_append_left _ _ _ (by simp; omega), bitAt_append_right]
    have h2 : bitAt V1 (cmp.2.getD l 0) = decide (l / 4 < readBits σ rw) := by
      have := congrArg (fun m => m[l]?) wc
      simp only [List.getElem?_map, List.getElem?_range hl] at this
      rw [getD_eq_get cmp.2 l (by omega)]
      rw [List.getElem?_eq_getElem (show l < cmp.2.length by omega)] at this
      simpa using this
    rw [h1, h2]
  rw [hfin]

theorem sEnt_of_prefix (A : Approximator) (C : Sampler) (L f : ℕ) (hf : f ≤ L)
    (hl : C.out.length = L)
    (h : ∀ x z : Word, x.length = f → z.length = L - f →
      prob A C (x ++ z) = if z = List.replicate (L - f) false then 1 / 2 ^ f else 0) :
    sEnt A C = f := by
  rw [← sEnt_bitsS A 0 f, ← sEnt_padS A L (bitsS 0 f), sEnt_eq, sEnt_eq]
  have hp : (padS L (bitsS 0 f)).out.length = L := by
    rw [padS_out_length, bitsS_out_length]
    omega
  rw [hl, hp]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mem_words] at hy
  have h1 : (y.take f).length = f := by simp; omega
  have h2 : (y.drop f).length = L - f := by simp; omega
  rw [← List.take_append_drop f y, h _ _ h1 h2,
    prob_padS A L _ _ _ (by rw [bitsS_out_length]; exact h1), bitsS_out_length, prob_bitsS,
    ite_eq_left h1]

private theorem sum_mask (L f : ℕ) (hf : f ≤ L) (P : ℕ → Bool)
    (hP : ∀ l, l < L → (P l = true ↔ l < f)) (x' z' : Word) (hx' : x'.length = f) :
    (∑ u ∈ words L, if (List.range L).map (fun l => bitAt u l && P l) = x' ++ z'
      then (1 : ℝ) else 0) / 2 ^ L =
      if z' = List.replicate (L - f) false then 1 / 2 ^ f else 0 := by
  have hw : words L = words (f + (L - f)) := by rw [Nat.add_sub_cancel' hf]
  rw [hw, sum_words_add]
  have hm : ∀ x ∈ words f, ∀ z ∈ words (L - f),
      (List.range L).map (fun l => bitAt (x ++ z) l && P l) =
        x ++ List.replicate (L - f) false := by
    intro x hx z hzr
    rw [mem_words] at hx hzr
    apply List.ext_getElem (by simp; omega)
    intro l h1 h2
    have hlL : l < L := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    by_cases hl : l < f
    · have hP' := (hP l hlL).mpr hl
      rw [List.getElem_append_left (by omega), bitAt_append_left _ _ _ (by omega),
        bitAt_eq_getElem _ _ (by omega), hP', Bool.and_true]
    · have hP' : P l = false := by
        cases hc : P l
        · rfl
        · exact absurd ((hP l hlL).mp hc) hl
      rw [List.getElem_append_right (by omega), hP', Bool.and_false, List.getElem_replicate]
  have hsum : (∑ x ∈ words f, ∑ z ∈ words (L - f),
      if (List.range L).map (fun l => bitAt (x ++ z) l && P l) = x' ++ z' then (1 : ℝ) else 0) =
      2 ^ (L - f) * (if List.replicate (L - f) false = z' then 1 else 0) := by
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun z hzr => by rw [hm x hx z hzr]]
    have hx2 : ∀ x ∈ words f, (∑ _z ∈ words (L - f),
        if x ++ List.replicate (L - f) false = x' ++ z' then (1 : ℝ) else 0) =
        2 ^ (L - f) * (if x = x' then (if List.replicate (L - f) false = z' then 1 else 0)
          else 0) := by
      intro x hx
      rw [mem_words] at hx
      have hiff : x ++ List.replicate (L - f) false = x' ++ z' ↔
          x = x' ∧ List.replicate (L - f) false = z' := append_eq_iff (hx.trans hx'.symm)
      rw [Finset.sum_const, card_words, nsmul_eq_mul]
      simp only [hiff, ite_and]
      push_cast
      ring
    rw [Finset.sum_congr rfl hx2, ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left (by
      rw [mem_words]
      exact hx')]
  rw [hsum]
  have h2 : (2 : ℝ) ^ L = 2 ^ f * 2 ^ (L - f) := by rw [← pow_add, Nat.add_sub_cancel' hf]
  rw [h2]
  by_cases hzr : z' = List.replicate (L - f) false
  · rw [ite_eq_left hzr.symm, ite_eq_left hzr]
    field_simp
  · rw [ite_eq_right (Ne.symm hzr), ite_eq_right hzr]
    simp

theorem sEnt_fixS_maskedBitsS (A : Approximator) (k : ℕ) (rw : List ℕ) (L : ℕ) (σ : Word)
    (hσ : σ.length = k) (hrw : ∀ i ∈ rw, i < k) :
    sEnt A (fixS σ (maskedBitsS k rw L)) = min (4 * readBits σ rw) L := by
  subst hσ
  refine sEnt_of_prefix A _ L _ (min_le_right _ _)
    (by rw [fixS_out, maskedBitsS_out_length]) fun x z hx _ => ?_
  rw [prob_masked A rw L σ _ hrw]
  exact sum_mask L _ (min_le_right _ _) _ (fun l hl => by
    simp only [decide_eq_true_eq]
    omega) x z hx

theorem prob_fixS_constS (A : Approximator) (k : ℕ) (σ y u : Word) (hσ : σ.length = k) :
    prob A (fixS σ (constS k y)) u = if y = u then 1 else 0 := by
  subst hσ
  rw [prob_fixS]
  have hg : (constS σ.length y).instrs.drop σ.length = y.map Instr.const ++ [] := by
    rw [List.append_nil]
    exact List.drop_left' (by simp)
  rw [hg, expect_consts, expect_nil]
  have hout : (constS σ.length y).out.map (bitAt (σ ++ y)) = y := by
    show ((List.range y.length).map (σ.length + ·)).map (bitAt (σ ++ y)) = y
    rw [List.map_map]
    calc _ = (List.range y.length).map (bitAt y) :=
          List.map_congr_left fun i _ => bitAt_append_right σ y i
      _ = y := map_range_bitAt_self y _ rfl
  rw [hout]

theorem sEnt_fixS_constS (A : Approximator) (k : ℕ) (σ y : Word) (hσ : σ.length = k) :
    sEnt A (fixS σ (constS k y)) = 0 := by
  rw [sEnt_eq]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [prob_fixS_constS A k σ y u hσ]
  split_ifs <;> simp

private theorem det_ltFold (c : ℕ) (xs : List ℕ) :
    ∀ r m g : ℕ, Deterministic (ltFold c r m g xs).1 := by
  induction xs with
  | nil => intro r m g; exact deterministic_nil
  | cons x xs ih =>
    intro r m g
    simp only [ltFold]
    split
    · exact deterministic_append.mpr ⟨andG_det _ _ _, ih _ _ _⟩
    · exact deterministic_append.mpr ⟨orG_det _ _ _, ih _ _ _⟩

private theorem det_ltConstG (n : ℕ) (xs : List ℕ) (c : ℕ) :
    Deterministic (ltConstG n xs c).1 := by
  unfold ltConstG
  split
  · exact deterministic_cons.mpr ⟨rfl, det_ltFold _ _ _ _ _⟩
  · exact deterministic_cons.mpr ⟨rfl, deterministic_nil⟩

private theorem det_andPairsG (pairs : List (ℕ × ℕ)) :
    ∀ n : ℕ, Deterministic (andPairsG n pairs).1 := by
  induction pairs with
  | nil => intro n; exact deterministic_nil
  | cons p ps ih =>
    intro n
    simp only [andPairsG]
    exact deterministic_append.mpr ⟨andG_det _ _ _, ih _⟩

private theorem det_cmpFold (n0 : ℕ) (rw : List ℕ) :
    ∀ (ls : List ℕ) (acc : List Instr × List ℕ), Deterministic acc.1 →
      Deterministic (ls.foldl (cmpStep n0 rw) acc).1 := by
  intro ls
  induction ls with
  | nil => intro acc h; exact h
  | cons l ls ih =>
    intro acc h
    exact ih _ (deterministic_append.mpr ⟨h, det_ltConstG _ _ _⟩)

theorem coinPrefixed_constS (k : ℕ) (y : Word) : CoinPrefixed k (constS k y) := by
  refine coinPrefixed_of_instrs (y.map Instr.const) rfl ?_
  intro N body r hm
  simp at hm

theorem coinPrefixed_maskedBitsS (k : ℕ) (rw : List ℕ) (L : ℕ) : CoinPrefixed k (maskedBitsS k rw
    L) := by
  have hd := det_cmpFold (k + L) rw (List.range L) ([], []) deterministic_nil
  set cmp := (List.range L).foldl (cmpStep (k + L) rw) ([], []) with hcmp
  set ands := andPairsG (k + L + cmp.1.length)
    ((List.range L).map fun l => (k + l, cmp.2.getD l 0)) with hands
  have hM : maskedBitsS k rw L =
      ⟨List.replicate (k + L) Instr.coin ++ cmp.1 ++ ands.1, ands.2⟩ := rfl
  rw [hM]
  refine coinPrefixed_of_instrs (List.replicate L Instr.coin ++ cmp.1 ++ ands.1) ?_ ?_
  · show List.replicate (k + L) Instr.coin ++ cmp.1 ++ ands.1 = _
    rw [← List.replicate_append_replicate]
    simp only [List.append_assoc]
  · exact oracleAt_append.2 ⟨oracleAt_append.2 ⟨oracleAt_replicate_coin k L,
      oracleAt_of_deterministic k hd⟩, oracleAt_of_deterministic k (det_andPairsG _ _)⟩

theorem coinPrefixed_entShiftS_fst (k : ℕ) (rw : List ℕ) (R : ℕ) (C₀ C₁ : Sampler) (h₀ :
    CoinPrefixed k C₀) :
    CoinPrefixed k (entShiftS k rw R C₀ C₁).1 :=
  coinPrefixed_prodS (coinPrefixed_copiesS k _ h₀) (coinPrefixed_constS k _)

theorem coinPrefixed_entShiftS_snd (k : ℕ) (rw : List ℕ) (R : ℕ) (C₀ C₁ : Sampler) (h₁ :
    CoinPrefixed k C₁) :
    CoinPrefixed k (entShiftS k rw R C₀ C₁).2 :=
  coinPrefixed_prodS (coinPrefixed_copiesS k _ h₁) (coinPrefixed_maskedBitsS k rw _)

theorem sEnt_fixS_entShiftS_fst (A : Approximator) (k : ℕ) (rw : List ℕ) (R : ℕ)
    (C₀ C₁ : Sampler) (σ : Word) (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (o₀ : OutBound C₀) :
    sEnt A (fixS σ (entShiftS k rw R C₀ C₁).1) = 4 * R * sEnt A (fixS σ C₀) := by
  show sEnt A (fixS σ (prodS k (copiesS k (4 * R) C₀)
    (constS k (List.replicate (4 * R) false)))) = _
  rw [sEnt_fixS_prodS A k σ _ _ hσ (coinPrefixed_copiesS k _ h₀) (coinPrefixed_constS k _)
      (outBound_copiesS h₀ o₀ _),
    sEnt_fixS_copiesS A k _ σ C₀ hσ h₀ o₀, sEnt_fixS_constS A k σ _ hσ, add_zero]
  push_cast
  ring

theorem sEnt_fixS_entShiftS_snd (A : Approximator) (k : ℕ) (rw : List ℕ) (R : ℕ)
    (C₀ C₁ : Sampler) (σ : Word) (hσ : σ.length = k) (h₁ : CoinPrefixed k C₁) (o₁ : OutBound C₁)
    (hrw : ∀ i ∈ rw, i < k) :
    sEnt A (fixS σ (entShiftS k rw R C₀ C₁).2) =
      4 * R * sEnt A (fixS σ C₁) + 4 * (min (readBits σ rw) R : ℕ) := by
  show sEnt A (fixS σ (prodS k (copiesS k (4 * R) C₁) (maskedBitsS k rw (4 * R)))) = _
  rw [sEnt_fixS_prodS A k σ _ _ hσ (coinPrefixed_copiesS k _ h₁) (coinPrefixed_maskedBitsS k rw _)
      (outBound_copiesS h₁ o₁ _),
    sEnt_fixS_copiesS A k _ σ C₁ hσ h₁ o₁, sEnt_fixS_maskedBitsS A k rw _ σ hσ hrw]
  have e : min (4 * readBits σ rw) (4 * R) = 4 * min (readBits σ rw) R := by omega
  rw [e]
  push_cast
  ring

theorem sEnt_fixS_entShiftS (A : Approximator) (k : ℕ) (rw : List ℕ) (R : ℕ) (C₀ C₁ : Sampler)
    (σ : Word) (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k C₁) (o₀ : OutBound
        C₀)
    (o₁ : OutBound C₁) (hrw : ∀ i ∈ rw, i < k) :
    sEnt A (fixS σ (entShiftS k rw R C₀ C₁).1) - sEnt A (fixS σ (entShiftS k rw R C₀ C₁).2) =
      4 * R * (sEnt A (fixS σ C₀) - sEnt A (fixS σ C₁)) - 4 * (min (readBits σ rw) R : ℕ) := by
  rw [sEnt_fixS_entShiftS_fst A k rw R C₀ C₁ σ hσ h₀ o₀,
    sEnt_fixS_entShiftS_snd A k rw R C₀ C₁ σ hσ h₁ o₁ hrw]
  ring

theorem sEnt_fixS_entShiftS_of_lt (A : Approximator) (k : ℕ) (rw : List ℕ) (R : ℕ)
    (C₀ C₁ : Sampler) (σ : Word) (hσ : σ.length = k) (h₀ : CoinPrefixed k C₀) (h₁ : CoinPrefixed k
        C₁)
    (o₀ : OutBound C₀) (o₁ : OutBound C₁) (hrw : ∀ i ∈ rw, i < k) (hr : readBits σ rw < R) :
    sEnt A (fixS σ (entShiftS k rw R C₀ C₁).1) - sEnt A (fixS σ (entShiftS k rw R C₀ C₁).2) =
      4 * R * (sEnt A (fixS σ C₀) - sEnt A (fixS σ C₁)) - 4 * readBits σ rw := by
  rw [sEnt_fixS_entShiftS A k rw R C₀ C₁ σ hσ h₀ h₁ o₀ o₁ hrw, min_eq_left hr.le]

theorem abs_sub_lt_one_of_near {x a b : ℝ} (h₁ : |x - 4 * a| ≤ 1) (h₂ : |x - 4 * b| ≤ 1) :
    |a - b| < 1 := by
  rw [abs_le] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith

theorem card_near_le (xs : List ℝ) (R : ℕ) :
    ((Finset.range R).filter (fun r : ℕ => ∃ x ∈ xs, |x - 4 * (r : ℝ)| ≤ 1)).card ≤
      xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hsub : (Finset.range R).filter (fun r : ℕ => ∃ y ∈ x :: xs, |y - 4 * (r : ℝ)| ≤ 1) ⊆
        (Finset.range R).filter (fun r : ℕ => |x - 4 * (r : ℝ)| ≤ 1) ∪
          (Finset.range R).filter (fun r : ℕ => ∃ y ∈ xs, |y - 4 * (r : ℝ)| ≤ 1) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_union, List.mem_cons] at hr ⊢
      obtain ⟨hr, y, hy, hxy⟩ := hr
      rcases hy with rfl | hy
      · exact Or.inl ⟨hr, hxy⟩
      · exact Or.inr ⟨hr, y, hy, hxy⟩
    have hone : ((Finset.range R).filter (fun r : ℕ => |x - 4 * (r : ℝ)| ≤ 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have h := abs_sub_lt_one_of_near ha.2 hb.2
      rw [abs_lt] at h
      have h3 : (a : ℝ) < b + 1 := by linarith
      have h4 : (b : ℝ) < a + 1 := by linarith
      have h5 : a < b + 1 := by exact_mod_cast h3
      have h6 : b < a + 1 := by exact_mod_cast h4
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 1 + xs.length := by omega
      _ = (x :: xs).length := by simp [Nat.add_comm]

theorem gap_pos {d : ℝ} {R r : ℕ} (hr : r < R) (h : 2 < d) : 1 < 4 * R * d - 4 * r := by
  have h1 : r + 1 ≤ R := hr
  have h2 : (r : ℝ) + 1 ≤ R := by exact_mod_cast h1
  have h3 : (R : ℝ) * 2 < R * d := mul_lt_mul_of_pos_left h (by linarith)
  linarith

theorem gap_neg {d : ℝ} {R r : ℕ} (hr : r < R) (h : d < -2) : 4 * R * d - 4 * r < -1 := by
  have h1 : r + 1 ≤ R := hr
  have h2 : (r : ℝ) + 1 ≤ R := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h3 : (R : ℝ) * d < R * (-2) := mul_lt_mul_of_pos_left h (by linarith)
  linarith

end B0016
