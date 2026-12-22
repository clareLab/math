module

public import B0016.Circuit.Expect
public import B0016.Info.Entropy

@[expose] public section

namespace B0016

open B0016.Statements Real

theorem sum_words (n : ℕ) (g : Word → ℝ) :
    ∑ y ∈ words n, g y = ∑ f : Fin n → Bool, g (List.ofFn f) := by
  unfold words
  rw [Finset.sum_image fun x _ y _ h => List.ofFn_injective h]

theorem card_words (n : ℕ) : (words n).card = 2 ^ n := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

theorem words_add (a b : ℕ) :
    words (a + b) = (words a ×ˢ words b).image (fun p => p.1 ++ p.2) := by
  ext l
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, mem_words]
  constructor
  · intro h
    refine ⟨l.take a, l.drop a, ⟨?_, ?_⟩, List.take_append_drop a l⟩
    · rw [List.length_take]
      omega
    · rw [List.length_drop]
      omega
  · rintro ⟨x, z, ⟨hx, hzr⟩, rfl⟩
    rw [List.length_append, hx, hzr]

theorem sum_words_add (a b : ℕ) (g : Word → ℝ) :
    ∑ y ∈ words (a + b), g y = ∑ x ∈ words a, ∑ z ∈ words b, g (x ++ z) := by
  rw [words_add, Finset.sum_image, Finset.sum_product]
  intro p hp q hq e
  simp only [Finset.mem_coe, Finset.mem_product, mem_words] at hp hq
  have e' : p.1 ++ p.2 = q.1 ++ q.2 := e
  have := List.append_inj e' (by rw [hp.1, hq.1])
  exact Prod.ext this.1 this.2

theorem sum_fin_const (k : ℕ) (c : ℝ) : ∑ _σ : Fin k → Bool, c = 2 ^ k * c := by
  simp

theorem append_eq_iff {a b c d : Word} (h : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun e => List.append_inj e h, fun e => by rw [e.1, e.2]⟩

theorem sum_ofFn_ite (n : ℕ) (σ : Word) (hσ : σ.length = n) (X : ℝ) :
    ∑ τ : Fin n → Bool, (if List.ofFn τ = σ then X else 0) = X := by
  have e : ∑ y ∈ words n, (if y = σ then X else 0) =
      ∑ τ : Fin n → Bool, (if List.ofFn τ = σ then X else 0) := sum_words n _
  rw [← e, Finset.sum_ite_eq', ite_eq_left ((mem_words n σ).2 hσ)]

theorem sum_ofFn_ind (n : ℕ) (y : Word) :
    ∑ τ : Fin n → Bool, (if List.ofFn τ = y then (1 : ℝ) else 0) =
      if y.length = n then 1 else 0 := by
  by_cases hy : y.length = n
  · rw [ite_eq_left hy, sum_ofFn_ite n y hy 1]
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun τ _ => ite_eq_right fun e => hy ?_
    rw [← e, List.length_ofFn]

theorem tv_eq_of_length (A : Approximator) (C D : Sampler) (h : C.out.length = D.out.length) :
    tv A C D = (∑ y ∈ words C.out.length, |prob A C y - prob A D y|) / 2 := by
  unfold tv
  rw [h, Finset.union_self]

theorem tv_of_length_ne (A : Approximator) (C D : Sampler) (h : C.out.length ≠ D.out.length) :
    tv A C D = 1 := by
  unfold tv
  have hd : Disjoint (words C.out.length) (words D.out.length) := by
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    rw [mem_words] at h₁ h₂
    exact h (h₁.symm.trans h₂)
  rw [Finset.sum_union hd]
  have e₁ : ∑ y ∈ words C.out.length, |prob A C y - prob A D y| = 1 := by
    rw [← sum_prob A C]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mem_words] at hy
    rw [prob_eq_zero A D y (by rw [hy]; exact h), sub_zero,
      abs_of_nonneg (prob_nonneg A C y)]
  have e₂ : ∑ y ∈ words D.out.length, |prob A C y - prob A D y| = 1 := by
    rw [← sum_prob A D]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [mem_words] at hy
    rw [prob_eq_zero A C y (by rw [hy]; exact Ne.symm h), zero_sub, abs_neg,
      abs_of_nonneg (prob_nonneg A D y)]
  rw [e₁, e₂]
  norm_num

theorem swapS_fst (P : Sampler × Sampler) : (swapS P).1 = P.2 := rfl

theorem swapS_snd (P : Sampler × Sampler) : (swapS P).2 = P.1 := rfl

theorem sEnt_eq (A : Approximator) (C : Sampler) :
    sEnt A C = ∑ y ∈ words C.out.length, negMulLog (prob A C y) / log 2 := by
  rw [sum_words]
  rfl

theorem sEnt_of_split (A : Approximator) (E C D : Sampler)
    (hl : E.out.length = C.out.length + D.out.length)
    (h : ∀ y z : Word, y.length = C.out.length → z.length = D.out.length →
      prob A E (y ++ z) = prob A C y * prob A D z) :
    sEnt A E = sEnt A C + sEnt A D := by
  rw [sEnt_eq A E, sEnt_eq A C, sEnt_eq A D, hl, sum_words_add]
  have key : ∀ y ∈ words C.out.length,
      ∑ z ∈ words D.out.length, negMulLog (prob A E (y ++ z)) / log 2 =
        negMulLog (prob A C y) / log 2 +
          prob A C y * ∑ z ∈ words D.out.length, negMulLog (prob A D z) / log 2 := by
    intro y hy
    rw [mem_words] at hy
    have hzr : ∀ z ∈ words D.out.length, negMulLog (prob A E (y ++ z)) / log 2 =
        prob A D z * (negMulLog (prob A C y) / log 2) +
          prob A C y * (negMulLog (prob A D z) / log 2) := by
      intro z hzr
      rw [mem_words] at hzr
      rw [h y z hy hzr, Real.negMulLog_mul]
      ring
    rw [Finset.sum_congr rfl hzr, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_prob, one_mul]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]

theorem words_zero : words 0 = {[]} := by
  ext l
  rw [mem_words, Finset.mem_singleton, List.length_eq_zero_iff]

theorem sEnt_of_out_nil (A : Approximator) (C : Sampler) (h : C.out = []) : sEnt A C = 0 := by
  have hp := sum_prob A C
  rw [sEnt_eq]
  rw [h, List.length_nil, words_zero, Finset.sum_singleton] at hp ⊢
  rw [hp, Real.negMulLog_one, zero_div]

theorem sEnt_of_uniform (A : Approximator) (C : Sampler) (r : ℕ) (hl : C.out.length = r)
    (h : ∀ y : Word, y.length = r → prob A C y = 1 / 2 ^ r) : sEnt A C = r := by
  have h2 : log 2 ≠ 0 := log_two_pos'.ne'
  have hzr : ∀ y ∈ words r, negMulLog (prob A C y) / log 2 = negMulLog (1 / 2 ^ r) / log 2 := by
    intro y hy
    rw [h y ((mem_words r y).1 hy)]
  rw [sEnt_eq, hl, Finset.sum_congr rfl hzr, Finset.sum_const, card_words, nsmul_eq_mul, one_div,
    Real.negMulLog, Real.log_inv, Real.log_pow]
  push_cast
  field_simp

theorem bitAt_take (x : Word) (k i : ℕ) (h : i < k) : bitAt (x.take k) i = bitAt x i := by
  simp [bitAt, List.getD_eq_getElem?_getD, h]

theorem bitAt_drop (x : Word) (k i : ℕ) : bitAt (x.drop k) i = bitAt x (k + i) := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem bitAt_eq_getElem (l : Word) (i : ℕ) (h : i < l.length) : bitAt l i = l[i] := by
  simp [bitAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem bitAt_append_false (v : Word) (j : ℕ) : bitAt (v ++ [false]) j = bitAt v j := by
  rcases lt_trichotomy j v.length with h | h | h
  · exact bitAt_append_left _ _ _ h
  · subst h
    rw [bitAt_of_le v _ le_rfl]
    have := bitAt_append_right v [false] 0
    rw [Nat.add_zero] at this
    rw [this]
    rfl
  · rw [bitAt_of_le _ _ (by rw [List.length_append, List.length_singleton]; omega),
      bitAt_of_le _ _ h.le]

theorem map_range_bitAt (l v : Word) (n : ℕ) (h : l.length = n) :
    (List.range n).map (bitAt (l ++ v)) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_map, List.getElem_range, bitAt_append_left _ _ _ h₂, bitAt_eq_getElem _ _ h₂]

theorem map_range_bitAt_self (l : Word) (n : ℕ) (h : l.length = n) :
    (List.range n).map (bitAt l) = l := by
  have := map_range_bitAt l [] n h
  rwa [List.append_nil] at this

theorem expect_consts (A : Approximator) (σ : Word) (gs : List Instr) (w : Word)
    (f : Word → ℝ) : expect A (σ.map Instr.const ++ gs) w f = expect A gs (w ++ σ) f := by
  induction σ generalizing w with
  | nil => simp
  | cons b σ ih =>
    simp only [List.map_cons, List.cons_append, expect, ih]
    simp

theorem expect_coins (A : Approximator) (k : ℕ) (gs : List Instr) (w : Word) (f : Word → ℝ) :
    expect A (List.replicate k Instr.coin ++ gs) w f =
      (∑ σ : Fin k → Bool, expect A gs (w ++ List.ofFn σ) f) / 2 ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have e : ∑ σ : Fin (k + 1) → Bool, expect A gs (w ++ List.ofFn σ) f =
        ∑ σ : Fin k → Bool, expect A gs (w ++ [true] ++ List.ofFn σ) f +
          ∑ σ : Fin k → Bool, expect A gs (w ++ [false] ++ List.ofFn σ) f := by
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp
    rw [List.replicate_succ, List.cons_append]
    simp only [expect]
    rw [ih, ih, e, pow_succ]
    ring

def insW (k : ℕ) (u x : Word) : Word := x.take k ++ u ++ x.drop k

theorem insW_append (k : ℕ) (u x l : Word) (h : k ≤ x.length) :
    insW k u (x ++ l) = insW k u x ++ l := by
  simp [insW, List.take_append_of_le_length h, List.drop_append_of_le_length h]

theorem shiftIdx_le (k δ i : ℕ) : shiftIdx k δ i ≤ i + δ := by
  unfold shiftIdx
  split_ifs <;> omega

theorem le_shiftIdx (k δ i : ℕ) : i ≤ shiftIdx k δ i := by
  unfold shiftIdx
  split_ifs <;> omega

theorem shiftIdx_add (k δ r i : ℕ) (h : k ≤ r) : shiftIdx k δ r + i = shiftIdx k δ (r + i) := by
  unfold shiftIdx
  split_ifs <;> omega

theorem bitAt_insW (k δ : ℕ) (u x : Word) (hu : u.length = δ) (hx : k ≤ x.length) (i : ℕ) :
    bitAt (insW k u x) (shiftIdx k δ i) = bitAt x i := by
  have ht : (x.take k).length = k := by
    rw [List.length_take]
    omega
  unfold insW shiftIdx
  split_ifs with hi
  · rw [List.append_assoc, bitAt_append_left _ _ _ (by omega), bitAt_take _ _ _ hi]
  · have e : i + δ = (x.take k ++ u).length + (i - k) := by
      rw [List.length_append, ht, hu]
      omega
    rw [e, bitAt_append_right, bitAt_drop]
    congr 1
    omega

theorem query_shift (w x : Word) (s : ℕ → ℕ) (h : ∀ i, bitAt w (s i) = bitAt x i)
    (body : List (Clause × ℕ)) :
    query w (body.map fun e => (e.1, s e.2)) = query x body := by
  have hp : ((fun e : Clause × ℕ => bitAt w e.2) ∘ fun e : Clause × ℕ => (e.1, s e.2)) =
      fun e => bitAt x e.2 := funext fun e => h e.2
  unfold query
  rw [List.filter_map, hp, List.map_map]
  rfl

theorem coinWord_insW (A : Approximator) (N : ℕ) (H : CNF) (k δ : ℕ) (u x : Word)
    (hu : u.length = δ) (hx : k ≤ x.length) (r : ℕ) (hr : k ≤ r) :
    coinWord A N H (insW k u x) (shiftIdx k δ r) = coinWord A N H x r := by
  unfold coinWord
  congr 1
  funext i
  rw [shiftIdx_add k δ r i hr, bitAt_insW k δ u x hu hx]

theorem oracleAt_nil (k : ℕ) : OracleAt k [] := fun _ _ _ h => absurd h List.not_mem_nil

theorem oracleAt_cons {k : ℕ} {a : Instr} {gs : List Instr} :
    OracleAt k (a :: gs) ↔ (∀ N body r, a = Instr.oracle N body r → k ≤ r) ∧ OracleAt k gs := by
  constructor
  · intro h
    refine ⟨fun N body r e => h N body r ?_, fun N body r hm => h N body r ?_⟩
    · rw [e]
      simp
    · exact List.mem_cons_of_mem a hm
  · rintro ⟨h₁, h₂⟩ N body r hm
    rcases List.mem_cons.1 hm with e | hm
    · exact h₁ N body r e.symm
    · exact h₂ N body r hm

theorem oracleAt_append {k : ℕ} {gs hs : List Instr} :
    OracleAt k (gs ++ hs) ↔ OracleAt k gs ∧ OracleAt k hs := by
  constructor
  · intro h
    exact ⟨fun N body r hm => h N body r (List.mem_append_left hs hm),
      fun N body r hm => h N body r (List.mem_append_right gs hm)⟩
  · rintro ⟨h₁, h₂⟩ N body r hm
    rcases List.mem_append.1 hm with hm | hm
    · exact h₁ N body r hm
    · exact h₂ N body r hm

theorem oracleAt_mono {j k : ℕ} (hjk : j ≤ k) {gs : List Instr} (h : OracleAt k gs) :
    OracleAt j gs :=
  fun N body r hm => hjk.trans (h N body r hm)

theorem oracleAt_map_shift (k j δ : ℕ) {gs : List Instr} (h : OracleAt j gs) :
    OracleAt j (gs.map (shiftInstr k δ)) := by
  intro N body r hm
  obtain ⟨g, hg, he⟩ := List.mem_map.1 hm
  rcases g with _ | b | ⟨i₁, i₂⟩ | ⟨N', body', r'⟩
  · simp [shiftInstr] at he
  · simp [shiftInstr] at he
  · simp [shiftInstr] at he
  · simp only [shiftInstr, Instr.oracle.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    exact (h N' body' r' hg).trans (le_shiftIdx k δ r')

theorem oracleAt_of_deterministic (k : ℕ) {gs : List Instr} (h : Deterministic gs) :
    OracleAt k gs := by
  intro N body r hm
  have := h _ hm
  simp [detInstr] at this

theorem oracleAt_replicate_coin (k j : ℕ) : OracleAt k (List.replicate j Instr.coin) := by
  intro N body r hm
  simp [List.mem_replicate] at hm

theorem expect_shift (A : Approximator) (k δ : ℕ) (u : Word) (hu : u.length = δ)
    (hs : List Instr) (ha : OracleAt k hs) (x : Word) (hx : k ≤ x.length) (F : Word → ℝ) :
    expect A (hs.map (shiftInstr k δ)) (insW k u x) F =
      expect A hs x (fun v => F (insW k u v)) := by
  revert ha
  induction hs generalizing x with
  | nil => intro _; rfl
  | cons a hs ih =>
    intro ha
    have ha' : OracleAt k hs := (oracleAt_cons.1 ha).2
    have hl : ∀ l : Word, k ≤ (x ++ l).length := fun l => by
      rw [List.length_append]
      omega
    cases a with
    | coin =>
      simp only [List.map_cons, shiftInstr, expect]
      rw [← insW_append k u x _ hx, ← insW_append k u x _ hx, ih _ (hl _) ha',
        ih _ (hl _) ha']
    | const b =>
      simp only [List.map_cons, shiftInstr, expect]
      rw [← insW_append k u x _ hx, ih _ (hl _) ha']
    | nand i j =>
      simp only [List.map_cons, shiftInstr, expect, bitAt_insW k δ u x hu hx]
      rw [← insW_append k u x _ hx, ih _ (hl _) ha']
    | oracle N body r =>
      have hr : k ≤ r := (oracleAt_cons.1 ha).1 N body r rfl
      simp only [List.map_cons, shiftInstr, expect]
      rw [query_shift (insW k u x) x (shiftIdx k δ) (bitAt_insW k δ u x hu hx),
        coinWord_insW A N _ k δ u x hu hx r hr, ← insW_append k u x _ hx, ih _ (hl _) ha']

theorem fixS_out (σ : Word) (C : Sampler) : (fixS σ C).out = C.out := rfl

theorem prob_fixS (A : Approximator) (σ : Word) (C : Sampler) (y : Word) :
    prob A (fixS σ C) y = expect A (C.instrs.drop σ.length) σ
      (fun w => if C.out.map (bitAt w) = y then 1 else 0) := by
  show expect A (σ.map Instr.const ++ C.instrs.drop σ.length) [] _ = _
  rw [expect_consts, List.nil_append]
  rfl

def CoinPrefixed (k : ℕ) (C : Sampler) : Prop :=
  C.instrs.take k = List.replicate k Instr.coin ∧ OracleAt k (C.instrs.drop k)

def OutBound (C : Sampler) : Prop := ∀ j ∈ C.out, j < instrsWidth C.instrs

theorem instrsWidth_replicate_coin (k : ℕ) :
    instrsWidth (List.replicate k Instr.coin) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, instrsWidth_cons, ih]
    show 1 + k = k + 1
    omega

theorem CoinPrefixed.length_le {k : ℕ} {C : Sampler} (h : CoinPrefixed k C) :
    k ≤ C.instrs.length := by
  have := congrArg List.length h.1
  rw [List.length_take, List.length_replicate] at this
  omega

theorem CoinPrefixed.instrs_eq {k : ℕ} {C : Sampler} (h : CoinPrefixed k C) :
    C.instrs = List.replicate k Instr.coin ++ C.instrs.drop k := by
  rw [← h.1, List.take_append_drop]

theorem CoinPrefixed.width {k : ℕ} {C : Sampler} (h : CoinPrefixed k C) :
    instrsWidth C.instrs = k + instrsWidth (C.instrs.drop k) := by
  conv_lhs => rw [h.instrs_eq]
  rw [instrsWidth_append, instrsWidth_replicate_coin]

theorem coinPrefixed_of_instrs {k : ℕ} {C : Sampler} (gs : List Instr)
    (hC : C.instrs = List.replicate k Instr.coin ++ gs) (ha : OracleAt k gs) :
    CoinPrefixed k C := by
  have hl : (List.replicate k Instr.coin).length = k := List.length_replicate
  refine ⟨?_, ?_⟩
  · rw [hC, List.take_left' hl]
  · rw [hC, List.drop_left' hl]
    exact ha

theorem prob_coinPrefixed (A : Approximator) (k : ℕ) (C : Sampler) (h : CoinPrefixed k C) (y :
    Word) :
    prob A C y = (∑ σ : Fin k → Bool, prob A (fixS (List.ofFn σ) C) y) / 2 ^ k := by
  have e : prob A C y = expect A (List.replicate k Instr.coin ++ C.instrs.drop k) []
      (fun w => if C.out.map (bitAt w) = y then 1 else 0) := by
    unfold prob
    rw [← h.instrs_eq]
  rw [e, expect_coins]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prob_fixS, List.length_ofFn, List.nil_append]

theorem instrsWidth_map_shift (k δ : ℕ) (gs : List Instr) :
    instrsWidth (gs.map (shiftInstr k δ)) = instrsWidth gs := by
  simp only [instrsWidth, List.map_map]
  congr 1
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

theorem instrsWidth_prodS (k : ℕ) (C D : Sampler) :
    instrsWidth (prodS k C D).instrs = instrsWidth C.instrs + instrsWidth (D.instrs.drop k) := by
  simp only [prodS, tailInstrs, instrsWidth_append, instrsWidth_map_shift]

theorem instrsWidth_drop_le (k : ℕ) (gs : List Instr) :
    instrsWidth (gs.drop k) ≤ instrsWidth gs := by
  conv_rhs => rw [← List.take_append_drop k gs]
  rw [instrsWidth_append]
  omega

theorem prodS_instrs_drop {k : ℕ} {C : Sampler} (D : Sampler) (h : CoinPrefixed k C) :
    (prodS k C D).instrs.drop k = C.instrs.drop k ++ tailInstrs k C D := by
  simp only [prodS]
  rw [List.drop_append_of_le_length h.length_le]

theorem coinPrefixed_prodS {k : ℕ} {C D : Sampler} (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) :
    CoinPrefixed k (prodS k C D) := by
  refine ⟨?_, ?_⟩
  · simp only [prodS]
    rw [List.take_append_of_le_length hC.length_le]
    exact hC.1
  · rw [prodS_instrs_drop D hC, oracleAt_append]
    exact ⟨hC.2, oracleAt_map_shift k k _ hD.2⟩

theorem outBound_prodS {k : ℕ} {C D : Sampler} (hC : CoinPrefixed k C) (hD : CoinPrefixed k D)
    (oC : OutBound C) (oD : OutBound D) : OutBound (prodS k C D) := by
  intro j hj
  rw [instrsWidth_prodS]
  have wC := hC.width
  have wD := hD.width
  simp only [prodS, List.mem_append, List.mem_map] at hj
  rcases hj with hj | ⟨i, hi, rfl⟩
  · have := oC j hj
    omega
  · have := oD i hi
    unfold shiftIdx
    split_ifs <;> omega

theorem prob_fixS_prodS (A : Approximator) (k : ℕ) (σ : Word) (C D : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (ho : OutBound C) (y z :
        Word)
    (hy : y.length = C.out.length) :
    prob A (fixS σ (prodS k C D)) (y ++ z) = prob A (fixS σ C) y * prob A (fixS σ D) z := by
  subst hσ
  have hW := hC.width
  have hw : instrsWidth C.instrs - σ.length = instrsWidth (C.instrs.drop σ.length) := by
    omega
  have hl := hC.length_le
  rw [prob_fixS, prob_fixS, prob_fixS]
  have hg : (prodS σ.length C D).instrs.drop σ.length =
      C.instrs.drop σ.length ++ (D.instrs.drop σ.length).map
        (shiftInstr σ.length (instrsWidth (C.instrs.drop σ.length))) := by
    simp only [prodS, tailInstrs, hw, List.drop_append_of_le_length hl]
  rw [hg, expect_append, mul_comm, ← expect_smul]
  apply expect_congr
  intro u hu
  have e₁ : σ ++ u = insW σ.length u σ := by
    rw [insW, List.take_length, List.drop_length, List.append_nil]
  rw [e₁, expect_shift A _ _ u hu _ hD.2 σ le_rfl, ← e₁, mul_comm, ← expect_smul]
  apply expect_congr
  intro x _
  have e₂ : insW σ.length u (σ ++ x) = σ ++ u ++ x := by
    rw [insW, List.take_left, List.drop_left]
  have h₁ : C.out.map (bitAt (σ ++ u ++ x)) = C.out.map (bitAt (σ ++ u)) := by
    refine List.map_congr_left fun j hj => ?_
    have := ho j hj
    exact bitAt_append_left _ _ _ (by rw [List.length_append]; omega)
  have h₂ : (D.out.map (shiftIdx σ.length (instrsWidth (C.instrs.drop σ.length)))).map
      (bitAt (σ ++ u ++ x)) = D.out.map (bitAt (σ ++ x)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    rw [Function.comp_apply, ← e₂, bitAt_insW _ _ u _ hu (by simp)]
  simp only [e₂, prodS, hw, List.map_append]
  rw [h₁, h₂]
  simp only [append_eq_iff (a := C.out.map (bitAt (σ ++ u))) (c := y)
    (by rw [List.length_map, hy])]
  by_cases hY : C.out.map (bitAt (σ ++ u)) = y <;>
    by_cases hZr : D.out.map (bitAt (σ ++ x)) = z <;> simp [hY, hZr]

theorem prodS_out_length (k : ℕ) (C D : Sampler) :
    (prodS k C D).out.length = C.out.length + D.out.length := by
  simp [prodS]

theorem sEnt_fixS_prodS (A : Approximator) (k : ℕ) (σ : Word) (C D : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (hD : CoinPrefixed k D) (ho : OutBound C) :
    sEnt A (fixS σ (prodS k C D)) = sEnt A (fixS σ C) + sEnt A (fixS σ D) :=
  sEnt_of_split A _ _ _ (prodS_out_length k C D)
    fun y z hy _ => prob_fixS_prodS A k σ C D hσ hC hD ho y z hy

theorem copiesS_zero (k : ℕ) (C : Sampler) : copiesS k 0 C = randS k := rfl

theorem copiesS_succ (k r : ℕ) (C : Sampler) :
    copiesS k (r + 1) C = prodS k (copiesS k r C) C := rfl

theorem coinPrefixed_randS (k : ℕ) : CoinPrefixed k (randS k) :=
  coinPrefixed_of_instrs [] (List.append_nil _).symm (oracleAt_nil k)

theorem coinPrefixed_copiesS (k r : ℕ) {C : Sampler} (hC : CoinPrefixed k C) : CoinPrefixed k
    (copiesS k r C) := by
  induction r with
  | zero => exact coinPrefixed_randS k
  | succ r ih => exact coinPrefixed_prodS ih hC

theorem outBound_copiesS {k : ℕ} {C : Sampler} (hC : CoinPrefixed k C) (oC : OutBound C) (r : ℕ) :
    OutBound (copiesS k r C) := by
  induction r with
  | zero => intro j hj; simp [copiesS, randS] at hj
  | succ r ih => exact outBound_prodS (coinPrefixed_copiesS k r hC) hC ih oC

theorem copiesS_out_length (k r : ℕ) (C : Sampler) :
    (copiesS k r C).out.length = r * C.out.length := by
  induction r with
  | zero => simp [copiesS, randS]
  | succ r ih =>
    rw [copiesS_succ, prodS_out_length, ih, Nat.add_mul, one_mul]

theorem prob_fixS_copiesS_succ (A : Approximator) (k r : ℕ) (σ : Word) (C : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (oC : OutBound C) (y z : Word)
    (hy : y.length = r * C.out.length) :
    prob A (fixS σ (copiesS k (r + 1) C)) (y ++ z) =
      prob A (fixS σ (copiesS k r C)) y * prob A (fixS σ C) z :=
  prob_fixS_prodS A k σ _ C hσ (coinPrefixed_copiesS k r hC) hC (outBound_copiesS hC oC r) y z
    (by rw [hy, copiesS_out_length])

theorem sEnt_fixS_copiesS (A : Approximator) (k r : ℕ) (σ : Word) (C : Sampler)
    (hσ : σ.length = k) (hC : CoinPrefixed k C) (oC : OutBound C) :
    sEnt A (fixS σ (copiesS k r C)) = r * sEnt A (fixS σ C) := by
  induction r with
  | zero =>
    rw [sEnt_of_out_nil A _ rfl]
    simp
  | succ r ih =>
    rw [copiesS_succ, sEnt_fixS_prodS A k σ _ C hσ (coinPrefixed_copiesS k r hC) hC
      (outBound_copiesS hC oC r), ih]
    push_cast
    ring

theorem bitsS_out_length (k r : ℕ) : (bitsS k r).out.length = r := by
  simp [bitsS]

theorem coinPrefixed_bitsS (k r : ℕ) : CoinPrefixed k (bitsS k r) :=
  coinPrefixed_of_instrs (List.replicate r Instr.coin)
    (show List.replicate (k + r) Instr.coin = _ by rw [List.replicate_add])
    (oracleAt_replicate_coin k r)

theorem bits_out (σ : Word) (r : ℕ) (f : Fin r → Bool) :
    ((List.range r).map (σ.length + ·)).map (bitAt (σ ++ List.ofFn f)) = List.ofFn f := by
  rw [List.map_map]
  refine (List.map_congr_left fun i _ => ?_).trans
    (map_range_bitAt_self (List.ofFn f) r List.length_ofFn)
  rw [Function.comp_apply, bitAt_append_right]

theorem prob_fixS_bitsS (A : Approximator) (k r : ℕ) (σ y : Word) (hσ : σ.length = k) :
    prob A (fixS σ (bitsS k r)) y = if y.length = r then 1 / 2 ^ r else 0 := by
  subst hσ
  rw [prob_fixS]
  have e : (bitsS σ.length r).instrs.drop σ.length = List.replicate r Instr.coin ++ [] := by
    simp [bitsS]
  rw [e, expect_coins]
  simp only [expect_nil, bitsS, bits_out]
  rw [sum_ofFn_ind]
  split_ifs <;> simp

theorem prob_bitsS (A : Approximator) (k r : ℕ) (y : Word) :
    prob A (bitsS k r) y = if y.length = r then 1 / 2 ^ r else 0 := by
  rw [prob_coinPrefixed A k _ (coinPrefixed_bitsS k r)]
  simp only [prob_fixS_bitsS A k r _ y List.length_ofFn]
  rw [sum_fin_const]
  field_simp

theorem sEnt_bitsS (A : Approximator) (k r : ℕ) : sEnt A (bitsS k r) = r :=
  sEnt_of_uniform A _ r (bitsS_out_length k r) fun y hy => by
    rw [prob_bitsS, ite_eq_left hy]

theorem padS_out_length (L : ℕ) (C : Sampler) :
    (padS L C).out.length = C.out.length + (L - C.out.length) := by
  simp [padS]

theorem prob_padS (A : Approximator) (L : ℕ) (C : Sampler) (y z : Word)
    (hy : y.length = C.out.length) :
    prob A (padS L C) (y ++ z) =
      if z = List.replicate (L - C.out.length) false then prob A C y else 0 := by
  have e : prob A (padS L C) (y ++ z) = expect A C.instrs [] (fun v =>
      if (C.out ++ List.replicate (L - C.out.length) (instrsWidth C.instrs)).map
        (bitAt (v ++ [false])) = y ++ z then 1 else 0) := by
    show expect A (C.instrs ++ [Instr.const false]) [] _ = _
    rw [expect_append]
    rfl
  have hf : ∀ v : Word, bitAt (v ++ [false]) = bitAt v := fun v => funext (bitAt_append_false v)
  rw [e]
  split_ifs with hzr
  · unfold prob
    apply expect_congr
    intro v hv
    simp only [List.nil_append, hf, List.map_append, List.map_replicate, bitAt_of_le v _ hv.le, hzr]
    by_cases hY : C.out.map (bitAt v) = y <;> simp [hY]
  · refine (expect_congr A _ _ _ (fun _ => 0) fun v hv => ?_).trans (expect_const A _ _ 0)
    simp only [List.nil_append, hf, List.map_append, List.map_replicate, bitAt_of_le v _ hv.le]
    rw [ite_eq_right]
    intro e'
    exact hzr (List.append_inj e' (by rw [List.length_map, hy])).2.symm

theorem sEnt_padS (A : Approximator) (L : ℕ) (C : Sampler) : sEnt A (padS L C) = sEnt A C := by
  rw [sEnt_eq A (padS L C), padS_out_length, sum_words_add, sEnt_eq A C]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mem_words] at hy
  have hzr : ∀ z ∈ words (L - C.out.length), negMulLog (prob A (padS L C) (y ++ z)) / log 2 =
      if z = List.replicate (L - C.out.length) false then negMulLog (prob A C y) / log 2
      else 0 := by
    intro z _
    rw [prob_padS A L C y z hy]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hzr, Finset.sum_ite_eq', ite_eq_left ((mem_words _ _).2 (by simp))]

theorem encNats_nil_length : (encNats []).length = 0 := rfl

theorem encNats_cons_length (a : ℕ) (l : List ℕ) :
    (encNats (a :: l)).length = a + 1 + (encNats l).length := by
  unfold encNats
  rw [List.flatMap_cons, List.length_append, List.length_append, List.length_replicate,
    List.length_singleton]

theorem encNats_append_length (l₁ l₂ : List ℕ) :
    (encNats (l₁ ++ l₂)).length = (encNats l₁).length + (encNats l₂).length := by
  unfold encNats
  rw [List.flatMap_append, List.length_append]

theorem length_le_encNats (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [encNats_cons_length, List.length_cons]
    omega

theorem encNats_le_of_forall_le (l : List ℕ) (m : ℕ) (h : ∀ a ∈ l, a ≤ m) :
    (encNats l).length ≤ l.length * (m + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [encNats_cons_length, List.length_cons, Nat.succ_mul]
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    omega

theorem forall₂_bump_refl (δ : ℕ) (l : List ℕ) : List.Forall₂ (fun a b => a ≤ b + δ) l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (Nat.le_add_right a δ) ih

theorem forall₂_bump_append (δ : ℕ) {a b c d : List ℕ}
    (h₁ : List.Forall₂ (fun x y => x ≤ y + δ) a b)
    (h₂ : List.Forall₂ (fun x y => x ≤ y + δ) c d) :
    List.Forall₂ (fun x y => x ≤ y + δ) (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

theorem forall₂_serInstr_shift (k δ : ℕ) (g : Instr) :
    List.Forall₂ (fun a b => a ≤ b + δ) (serInstr (shiftInstr k δ g)) (serInstr g) := by
  cases g with
  | coin => exact forall₂_bump_refl δ _
  | const b => exact forall₂_bump_refl δ _
  | nand i j =>
    exact .cons (Nat.le_add_right 2 δ)
      (.cons (shiftIdx_le k δ i) (.cons (shiftIdx_le k δ j) .nil))
  | oracle N body r =>
    simp only [shiftInstr, serInstr, List.length_map]
    refine forall₂_bump_append δ (forall₂_bump_append δ (forall₂_bump_refl δ _) ?_)
      (.cons (shiftIdx_le k δ r) .nil)
    induction body with
    | nil => exact .nil
    | cons e body ih =>
      simp only [List.map_cons, List.flatMap_cons]
      exact forall₂_bump_append δ (forall₂_bump_append δ (forall₂_bump_refl δ _)
        (.cons (shiftIdx_le k δ e.2) .nil)) ih

def instrsSize (gs : List Instr) : ℕ := (encNats (gs.flatMap serInstr)).length

theorem instrsSize_cons (g : Instr) (gs : List Instr) :
    instrsSize (g :: gs) = (encNats (serInstr g)).length + instrsSize gs := by
  unfold instrsSize
  rw [List.flatMap_cons, encNats_append_length]

theorem instrsWidth_le_instrsSize (gs : List Instr) : instrsWidth gs ≤ instrsSize gs := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [instrsWidth_cons, instrsSize_cons]
    have : instrWidth g ≤ (encNats (serInstr g)).length := by
      cases g with
      | coin => exact le_rfl
      | const b =>
        simp only [instrWidth, serInstr, encNats_cons_length, encNats_nil_length]
        omega
      | nand i j =>
        simp only [instrWidth, serInstr, encNats_cons_length, encNats_nil_length]
        omega
      | oracle N body r =>
        simp only [instrWidth, serInstr, List.cons_append, encNats_cons_length]
        omega
    omega

theorem size_eq (C : Sampler) :
    Sampler.size C =
      C.instrs.length + instrsSize C.instrs + C.out.length + (encNats C.out).length + 2 := by
  unfold Sampler.size serSampler instrsSize
  rw [encNats_append_length, encNats_cons_length, encNats_cons_length]
  omega

theorem instrsWidth_le_size (C : Sampler) : instrsWidth C.instrs ≤ Sampler.size C := by
  have h₁ := instrsWidth_le_instrsSize C.instrs
  have h₂ := size_eq C
  omega

end B0016
