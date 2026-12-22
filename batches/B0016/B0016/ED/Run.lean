module

public import B0016.ED.Circuit

@[expose] public section

namespace B0016

open B0016.Statements

def coinCount : List Instr → ℕ
  | [] => 0
  | .coin :: gs => coinCount gs + 1
  | _ :: gs => coinCount gs

noncomputable def runW (A : Approximator) : List Instr → Word → Word → Word
  | [], w, _ => w
  | .coin :: gs, w, c => runW A gs (w ++ [c.headD false]) c.tail
  | .const b :: gs, w, c => runW A gs (w ++ [b]) c
  | .nand i j :: gs, w, c => runW A gs (w ++ [!(bitAt w i && bitAt w j)]) c
  | .oracle N body r :: gs, w, c =>
    runW A gs (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) c

theorem coinCount_nil : coinCount [] = 0 := rfl

theorem coinCount_cons_coin (gs : List Instr) : coinCount (Instr.coin :: gs) = coinCount gs + 1 :=
  rfl

theorem coinCount_cons_of_ne (g : Instr) (gs : List Instr) (hg : g ≠ Instr.coin) :
    coinCount (g :: gs) = coinCount gs := by
  cases g with
  | coin => exact absurd rfl hg
  | const b => rfl
  | nand i j => rfl
  | oracle N body r => rfl

theorem coinBitsFrom_length (w : ℕ) (gs : List Instr) :
    (coinBitsFrom w gs).length = coinCount gs := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    by_cases hg : g = Instr.coin
    · subst hg
      rw [coinBitsFrom_cons_coin, coinCount_cons_coin, List.length_cons, ih]
    · rw [coinBitsFrom_cons_of_ne _ _ _ hg, coinCount_cons_of_ne _ _ hg, ih]

theorem coinBits_length (k : ℕ) (C : Sampler) :
    (coinBits k C).length = coinCount (C.instrs.drop k) :=
  coinBitsFrom_length k (C.instrs.drop k)

theorem runW_nil (A : Approximator) (w c : Word) : runW A [] w c = w := rfl

theorem runW_coin (A : Approximator) (gs : List Instr) (w : Word) (b : Bool) (c : Word) :
    runW A (Instr.coin :: gs) w (b :: c) = runW A gs (w ++ [b]) c := rfl

theorem runW_const (A : Approximator) (gs : List Instr) (w : Word) (b : Bool) (c : Word) :
    runW A (Instr.const b :: gs) w c = runW A gs (w ++ [b]) c := rfl

theorem runW_nand (A : Approximator) (gs : List Instr) (w : Word) (i j : ℕ) (c : Word) :
    runW A (Instr.nand i j :: gs) w c = runW A gs (w ++ [!(bitAt w i && bitAt w j)]) c := rfl

theorem runW_oracle (A : Approximator) (gs : List Instr) (w : Word) (N : ℕ)
    (body : List (Clause × ℕ)) (r : ℕ) (c : Word) :
    runW A (Instr.oracle N body r :: gs) w c =
      runW A gs
        (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) c := rfl

theorem runW_prefix (A : Approximator) (gs : List Instr) (w c : Word) :
    ∃ t, runW A gs w c = w ++ t := by
  induction gs generalizing w c with
  | nil => exact ⟨[], by rw [runW_nil, List.append_nil]⟩
  | cons g gs ih =>
    cases g with
    | coin =>
      obtain ⟨t, ht⟩ := ih (w ++ [c.headD false]) c.tail
      refine ⟨[c.headD false] ++ t, ?_⟩
      show runW A gs (w ++ [c.headD false]) c.tail = _
      rw [ht, List.append_assoc]
    | const b =>
      obtain ⟨t, ht⟩ := ih (w ++ [b]) c
      exact ⟨[b] ++ t, by rw [runW_const, ht, List.append_assoc]⟩
    | nand i j =>
      obtain ⟨t, ht⟩ := ih (w ++ [!(bitAt w i && bitAt w j)]) c
      exact ⟨[!(bitAt w i && bitAt w j)] ++ t, by rw [runW_nand, ht, List.append_assoc]⟩
    | oracle N body r =>
      obtain ⟨t, ht⟩ :=
        ih (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))) c
      exact ⟨List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r)) ++ t,
        by rw [runW_oracle, ht, List.append_assoc]⟩

theorem bitAt_runW_lt (A : Approximator) (gs : List Instr) (w c : Word) (i : ℕ)
    (hi : i < w.length) : bitAt (runW A gs w c) i = bitAt w i := by
  obtain ⟨t, ht⟩ := runW_prefix A gs w c
  rw [ht, bitAt_append_left w t i hi]

theorem sum_fin_succ_bool (n : ℕ) (g : Word → ℝ) :
    ∑ c : Fin (n + 1) → Bool, g (List.ofFn c) =
      ∑ c : Fin n → Bool, g (true :: List.ofFn c) +
        ∑ c : Fin n → Bool, g (false :: List.ofFn c) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]

theorem expect_eq_runW (A : Approximator) (gs : List Instr) (w : Word) (f : Word → ℝ) :
    expect A gs w f =
      (∑ c : Fin (coinCount gs) → Bool, f (runW A gs w (List.ofFn c))) / 2 ^ coinCount gs := by
  induction gs generalizing w with
  | nil =>
    rw [expect_nil, coinCount_nil, Fintype.sum_unique, pow_zero, div_one, runW_nil]
  | cons g gs ih =>
    cases g with
    | coin =>
      rw [coinCount_cons_coin,
        sum_fin_succ_bool (coinCount gs) (fun c => f (runW A (Instr.coin :: gs) w c))]
      simp only [runW_coin]
      show (expect A gs (w ++ [false]) f + expect A gs (w ++ [true]) f) / 2 = _
      rw [ih, ih, pow_succ]
      ring
    | const b =>
      rw [coinCount_cons_of_ne _ _ (by simp)]
      simp only [runW_const]
      exact ih _
    | nand i j =>
      rw [coinCount_cons_of_ne _ _ (by simp)]
      simp only [runW_nand]
      exact ih _
    | oracle N body r =>
      rw [coinCount_cons_of_ne _ _ (by simp)]
      simp only [runW_oracle]
      exact ih _

theorem runW_coinBits (A : Approximator) (gs : List Instr) (w c : Word)
    (hc : c.length = coinCount gs) :
    (coinBitsFrom w.length gs).map (bitAt (runW A gs w c)) = c := by
  induction gs generalizing w c with
  | nil =>
    rw [coinCount_nil, List.length_eq_zero_iff] at hc
    subst hc
    rfl
  | cons g gs ih =>
    cases g with
    | coin =>
      rw [coinCount_cons_coin] at hc
      obtain ⟨b, c', rfl⟩ : ∃ b c', c = b :: c' := by
        cases c with
        | nil => simp at hc
        | cons b c' => exact ⟨b, c', rfl⟩
      have hc' : c'.length = coinCount gs := by simpa using hc
      have hl : (w ++ [b]).length = w.length + 1 := by simp
      rw [coinBitsFrom_cons_coin, List.map_cons, runW_coin, ← hl, ih _ _ hc',
        bitAt_runW_lt A gs _ c' w.length (by simp)]
      have e : bitAt (w ++ [b]) (w.length + 0) = bitAt [b] 0 := bitAt_append_right w [b] 0
      rw [Nat.add_zero] at e
      rw [e]
      rfl
    | const b =>
      have hl : (w ++ [b]).length = w.length + instrWidth (Instr.const b) := by simp [instrWidth]
      rw [coinBitsFrom_cons_of_ne _ _ _ (by simp), runW_const, ← hl]
      exact ih _ _ hc
    | nand i j =>
      have hl : (w ++ [!(bitAt w i && bitAt w j)]).length =
          w.length + instrWidth (Instr.nand i j) := by simp [instrWidth]
      rw [coinBitsFrom_cons_of_ne _ _ _ (by simp), runW_nand, ← hl]
      exact ih _ _ hc
    | oracle N body r =>
      have hl :
          (w ++ List.ofFn (A.out N (query w body) (coinWord A N (query w body) w r))).length =
            w.length + instrWidth (Instr.oracle N body r) := by simp [instrWidth]
      rw [coinBitsFrom_cons_of_ne _ _ _ (by simp), runW_oracle, ← hl]
      exact ih _ _ hc

theorem coinBits_runW (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k) (C : Sampler)
    (c : Word) (hc : c.length = (coinBits k C).length) :
    (coinBits k C).map (bitAt (runW A (C.instrs.drop k) σ c)) = c := by
  have e : coinBits k C = coinBitsFrom σ.length (C.instrs.drop k) := by
    rw [hσ]
    rfl
  rw [coinBits_length] at hc
  rw [e]
  exact runW_coinBits A _ σ c hc

theorem prob_fixS_eq_runW (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (C : Sampler) (y : Word) :
    prob A (fixS σ C) y =
      (∑ c : Fin (coinCount (C.instrs.drop k)) → Bool,
        if C.out.map (bitAt (runW A (C.instrs.drop k) σ (List.ofFn c))) = y then 1 else 0) /
        2 ^ coinCount (C.instrs.drop k) := by
  rw [prob_fixS, hσ, expect_eq_runW]

theorem prob_fixS_tapS_runW (A : Approximator) (k : ℕ) (σ : Word) (hσ : σ.length = k)
    (C : Sampler) (y s : Word) (hs : s.length = (coinBits k C).length) :
    prob A (fixS σ (tapS k C)) (y ++ s) =
      if C.out.map (bitAt (runW A (C.instrs.drop k) σ s)) = y
      then 1 / 2 ^ (coinBits k C).length else 0 := by
  have hn : (coinBits k C).length = coinCount (C.instrs.drop k) := coinBits_length k C
  have hs' : s.length = coinCount (C.instrs.drop k) := hs.trans hn
  rw [prob_fixS_eq_runW A k σ hσ (tapS k C) (y ++ s), show (tapS k C).instrs = C.instrs from rfl,
    show (tapS k C).out = C.out ++ coinBits k C from rfl]
  have e : ∀ c : Fin (coinCount (C.instrs.drop k)) → Bool,
      (if (C.out ++ coinBits k C).map (bitAt (runW A (C.instrs.drop k) σ (List.ofFn c))) = y ++ s
        then (1 : ℝ) else 0) =
      if List.ofFn c = s then
        (if C.out.map (bitAt (runW A (C.instrs.drop k) σ s)) = y then 1 else 0) else 0 := by
    intro c
    have hc : (List.ofFn c).length = (coinBits k C).length := by rw [List.length_ofFn, hn]
    have hw := coinBits_runW A k σ hσ C (List.ofFn c) hc
    rw [List.map_append, hw]
    by_cases h : List.ofFn c = s
    · rw [ite_eq_left h, h]
      by_cases h' : C.out.map (bitAt (runW A (C.instrs.drop k) σ s)) = y
      · rw [ite_eq_left h', ite_eq_left (by rw [h'])]
      · rw [ite_eq_right h', ite_eq_right]
        intro e'
        exact h' (List.append_inj' e' rfl).1
    · rw [ite_eq_right h, ite_eq_right]
      intro e'
      exact h (List.append_inj' e' (by rw [List.length_ofFn, hs'])).2
  rw [Finset.sum_congr rfl fun c _ => e c, sum_ofFn_ite _ s hs', ← hn]
  split_ifs <;> simp

end B0016
