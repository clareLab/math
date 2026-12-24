module

public import B0015.Registers.Decode
public import B0015.Indexing.Vars
public import B0015.Pruning.Recovery

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Polynomial

theorem dfold_congr {f g : ℕ → ℕ → ℕ} : ∀ (m a : ℕ), (∀ i < m, ∀ x, f i x = g i x) →
    dfold f m a = dfold g m a
  | 0, _, _ => rfl
  | m + 1, a, h => by
      rw [dfold, dfold, h m (by omega) a]
      exact dfold_congr m _ (fun i hi x => h i (by omega) x)

theorem dfold_least (Q : ℕ → Prop) [DecidablePred Q] (k : ℕ) (hk : Q k)
    (hl : ∀ j < k, ¬ Q j) : ∀ m a, k < m → dfold (fun i x => if Q i then i else x) m a = k := by
  have stay : ∀ m a, m ≤ k → dfold (fun i x => if Q i then i else x) m a = a := by
    intro m
    induction m with
    | zero => intro a _; rfl
    | succ m ih =>
        intro a hm
        rw [dfold, ite_eq_right (hl m (by omega)), ih a (by omega)]
  intro m
  induction m with
  | zero => intro a h; omega
  | succ m ih =>
      intro a hm
      rw [dfold]
      by_cases e : k = m
      · subst e
        rw [ite_eq_left hk, stay k k le_rfl]
      · exact ih _ (by omega)

theorem ite_bit (p : Prop) [Decidable p] : (if p then 1 else 0) = bitNat (decide p) := by
  by_cases h : p <;> simp [h, bitNat]

theorem xor_bitNat (x y : Bool) : (bitNat x + bitNat y) % 2 = bitNat (x ^^ y) := by
  cases x <;> cases y <;> rfl

theorem bitNat_le_one (x : Bool) : bitNat x ≤ 1 := by
  cases x <;> decide

def xorE (a b : Ex) : Ex := modE (addE a b) (.num 2)

def selE (a b y x : Ex) : Ex := .ifz (ltE a b) x y

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ)

@[simp] theorem sem_xorE (a b : Ex) : (xorE a b).sem L β = (a.sem L β + b.sem L β) % 2 := by
  simp [xorE, Ex.sem]

@[simp] theorem sem_selE (a b y x : Ex) :
    (selE a b y x).sem L β = if a.sem L β < b.sem L β then y.sem L β else x.sem L β := by
  simp only [selE, Ex.sem, sem_ltE]
  by_cases h : a.sem L β < b.sem L β <;> simp [h]

theorem sem_eqE_bit (a b : Ex) :
    (eqE a b).sem L β = bitNat (decide (a.sem L β = b.sem L β)) := by
  rw [sem_eqE, ite_bit]

theorem sem_leE_bit (a b : Ex) :
    (leE a b).sem L β = bitNat (decide (a.sem L β ≤ b.sem L β)) := by
  rw [sem_leE, ite_bit]

theorem sem_ltE_bit (a b : Ex) :
    (ltE a b).sem L β = bitNat (decide (a.sem L β < b.sem L β)) := by
  rw [sem_ltE, ite_bit]

theorem sem_xorE_bit {a b : Ex} {x y : Bool} (ha : a.sem L β = bitNat x)
    (hb : b.sem L β = bitNat y) : (xorE a b).sem L β = bitNat (x ^^ y) := by
  rw [sem_xorE, ha, hb, xor_bitNat]

end Sem

theorem poly_xorE {a b : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) : (xorE a b).PolyBounded :=
    by
  unfold xorE
  poly_tac

theorem poly_selE {a b y x : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) (hy : y.PolyBounded)
    (hx : x.PolyBounded) :
    (selE a b y x).PolyBounded := by
  unfold selE
  poly_tac

def depthStep (n : Ex) : Ex :=
  .ifz (ltE (addE (lift 2 n) (.num 3)) (cpowE (.bv 0) (addE (lift 2 n) (.num 4)))) (.bv 1) (.bv 0)

def depthE (n : Ex) : Ex := .fold (addE n (.num 4)) (.num 0) (depthStep n)

def sideE (n : Ex) : Ex := cpowE (depthE n) (addE (mulE (.num 2) n) (.num 6))

theorem depth_least (N : ℕ) :
    N + 3 < 2 ^ Search.depth N ∧ ∀ j < Search.depth N, ¬ N + 3 < 2 ^ j := by
  refine ⟨(Search.depth_bounds N).1, fun j hj h => ?_⟩
  have h1 : 2 ^ j ≤ 2 ^ Nat.log2 (N + 3) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold Search.depth at hj; omega)
  have h2 := Nat.log2_self_le (n := N + 3) (by omega)
  omega

theorem depth_lt (N : ℕ) : Search.depth N < N + 4 := by
  have h1 := Nat.log2_self_le (n := N + 3) (by omega)
  have h2 : Nat.log2 (N + 3) < 2 ^ Nat.log2 (N + 3) := Nat.lt_two_pow_self
  unfold Search.depth
  omega

theorem sem_depthStep (n : Ex) (L : ℕ → List ℕ) (β : List ℕ) (i x : ℕ) :
    (depthStep n).sem L (i :: x :: β) = if n.sem L β + 3 < 2 ^ i then i else x := by
  simp only [depthStep, Ex.sem, sem_ltE, sem_addE, sem_cpowE, sem_lift2, List.getD_cons_succ,
    List.getD_cons_zero, lt_min_iff, show n.sem L β + 3 < n.sem L β + 4 by omega, and_true]
  by_cases h : n.sem L β + 3 < 2 ^ i <;> simp [h]

theorem sem_depthE (n : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (depthE n).sem L β = Search.depth (n.sem L β) := by
  show dfold _ (n.sem L β + 4) 0 = _
  rw [dfold_congr _ _ (fun i _ x => sem_depthStep n L β i x)]
  exact dfold_least (fun j => n.sem L β + 3 < 2 ^ j) _ (depth_least _).1 (depth_least _).2 _ _
    (depth_lt _)

theorem sem_sideE (n : Ex) (L : ℕ → List ℕ) (β : List ℕ) :
    (sideE n).sem L β = 2 ^ Search.depth (n.sem L β) := by
  simp only [sideE, sem_cpowE, sem_depthE, sem_addE, sem_mulE, Ex.sem]
  have := (Search.depth_bounds (n.sem L β)).2
  omega

theorem poly_depthE {n : Ex} (hn : n.PolyBounded) : (depthE n).PolyBounded := by
  obtain ⟨pn, hpn⟩ := hn.bound
  unfold depthE
  refine poly_fold_le (by poly_tac) (poly_num 0) (by unfold depthStep; poly_tac) (pn + C 4)
    (fun _ _ _ _ _ => Nat.zero_le _) ?_
  intro V L β hβ hL i hi x hx
  have h1 := hpn V L β hβ hL
  simp only [sem_addE, Ex.sem] at hi
  simp only [eval_add, eval_C] at hx ⊢
  rw [sem_depthStep]
  split_ifs <;> omega

theorem poly_sideE {n : Ex} (hn : n.PolyBounded) : (sideE n).PolyBounded := by
  have := poly_depthE hn
  unfold sideE
  poly_tac

def dotStep (a b c : Ex) : Ex :=
  xorE (.bv 1) (mulE (bitE (lift 2 a) (.bv 0) (lift 2 c)) (bitE (lift 2 b) (.bv 0) (lift 2 c)))

def dotE (a b j c : Ex) : Ex := .fold j (.num 0) (dotStep a b c)

theorem dfold_dot (A B : ℕ) : ∀ m x, x < 2 →
    dfold (fun i y => (y + bitNat (A.testBit i && B.testBit i)) % 2) m x =
      bitNat (decide (x = 1) ^^ Search.dot A B m)
  | 0, x, h => by
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rfl
  | m + 1, x, h => by
      rw [dfold, dfold_dot A B m _ (Nat.mod_lt _ (by norm_num)), Search.dot]
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
        cases A.testBit m <;> cases B.testBit m <;> cases Search.dot A B m <;> rfl

theorem sem_dotStep (a b c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (i x : ℕ)
    (hc : 2 ^ i ≤ c.sem L β) :
    (dotStep a b c).sem L (i :: x :: β) =
      (x + bitNat ((a.sem L β).testBit i && (b.sem L β).testBit i)) % 2 := by
  simp only [dotStep, sem_xorE, sem_mulE, sem_bitE, Ex.sem, sem_lift2, List.getD_cons_succ,
    List.getD_cons_zero, bit_eq _ _ _ hc]
  cases (a.sem L β).testBit i <;> cases (b.sem L β).testBit i <;> simp [bitNat]

theorem sem_dotE (a b j c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (h : 2 ^ j.sem L β ≤ c.sem L β) :
    (dotE a b j c).sem L β = bitNat (Search.dot (a.sem L β) (b.sem L β) (j.sem L β)) := by
  show dfold _ (j.sem L β) 0 = _
  rw [dfold_congr _ _ (fun i hi x => sem_dotStep a b c L β i x
    (le_trans (Nat.pow_le_pow_right (by norm_num) hi.le) h))]
  rw [dfold_dot _ _ _ 0 (by norm_num)]
  simp

theorem poly_dotE {a b j c : Ex} (ha : a.PolyBounded) (hb : b.PolyBounded) (hj : j.PolyBounded)
    (hc : c.PolyBounded) :
    (dotE a b j c).PolyBounded := by
  unfold dotE
  refine poly_fold_le hj (poly_num 0) (poly_xorE (poly_bv 1) (by poly_tac)) (C 1)
    (fun _ _ _ _ _ => Nat.zero_le _) ?_
  intro V L β _ _ i _ x _
  simp only [dotStep, sem_xorE, eval_C]
  omega

def signE (t : Ex) : Ex := modE t (.num 2)

def rowE (m t : Ex) : Ex := divE (divE t (.num 2)) m

def colE (m t : Ex) : Ex := modE (divE t (.num 2)) m

def cellE (m i j : Ex) : Ex := addE j (mulE m i)

def tagE (m a b p : Ex) : Ex := addE p (mulE (.num 2) (addE b (mulE m a)))

def widthE (m : Ex) : Ex := mulE m (mulE m (.num 2))

def auxSizeE (m : Ex) : Ex :=
  addE (addE (.num 1) (mulE (.num 4) m)) (mulE (.num 2) (mulE m m))

def sizeE (n m : Ex) : Ex :=
  addE (addE (addE n (.num 1)) (mulE (.num 4) m)) (mulE (.num 2) (mulE m m))

def uEqE (n i : Ex) : Ex := addE (addE n (.num 1)) i

def uLeE (n m i : Ex) : Ex := addE (addE (addE n (.num 1)) m) i

def vEqE (n m i : Ex) : Ex := addE (addE (addE n (.num 1)) (mulE (.num 2) m)) i

def vLeE (n m i : Ex) : Ex := addE (addE (addE n (.num 1)) (mulE (.num 3) m)) i

def selectorE (n m c : Ex) : Ex := addE (addE (addE n (.num 1)) (mulE (.num 4) m)) c

def codeVarE (n m c : Ex) : Ex :=
  addE (addE (addE (addE n (.num 1)) (mulE (.num 4) m)) (mulE m m)) c

section Sem

variable (L : ℕ → List ℕ) (β : List ℕ) {D : ℕ}

theorem sem_signE (t : Ex) : (signE t).sem L β = bitNat (Search.tagSign (t.sem L β)) := by
  simp only [signE, sem_modE, Ex.sem, Search.tagSign]
  rcases Nat.mod_two_eq_zero_or_one (t.sem L β) with h | h <;> simp [h, bitNat]

theorem sem_rowE {m : Ex} (t : Ex) (hm : m.sem L β = 2 ^ D) :
    (rowE m t).sem L β = Search.tagRow D (t.sem L β) := by
  simp only [rowE, sem_divE, Ex.sem, hm, Search.tagRow]

theorem sem_colE {m : Ex} (t : Ex) (hm : m.sem L β = 2 ^ D) :
    (colE m t).sem L β = Search.tagCol D (t.sem L β) := by
  simp only [colE, sem_modE, sem_divE, Ex.sem, hm, Search.tagCol]

theorem sem_cellE {m : Ex} (i j : Ex) (hm : m.sem L β = 2 ^ D) :
    (cellE m i j).sem L β = j.sem L β + 2 ^ D * i.sem L β := by
  simp only [cellE, sem_addE, sem_mulE, hm]

theorem sem_tagE {m : Ex} (a b p : Ex) (hm : m.sem L β = 2 ^ D) :
    (tagE m a b p).sem L β = p.sem L β + 2 * (b.sem L β + 2 ^ D * a.sem L β) := by
  simp only [tagE, sem_addE, sem_mulE, Ex.sem, hm]

theorem sem_widthE {m : Ex} (hm : m.sem L β = 2 ^ D) : (widthE m).sem L β = Search.width D := by
  simp only [widthE, sem_mulE, Ex.sem, hm, Search.width]

theorem sem_auxSizeE {m : Ex} (hm : m.sem L β = 2 ^ D) :
    (auxSizeE m).sem L β = Search.auxSize D := by
  simp only [auxSizeE, sem_addE, sem_mulE, Ex.sem, hm, Search.auxSize]

theorem sem_sizeE {m : Ex} (n : Ex) (hm : m.sem L β = 2 ^ D) :
    (sizeE n m).sem L β = Search.size (n.sem L β) D := by
  rw [Search.size, sq]
  simp only [sizeE, sem_addE, sem_mulE, Ex.sem, hm]

theorem sem_uEqE (n i : Ex) : (uEqE n i).sem L β = Search.uEqAt (n.sem L β) (i.sem L β) := by
  simp only [uEqE, sem_addE, Ex.sem, Search.uEqAt]

theorem sem_uLeE {m : Ex} (n i : Ex) (hm : m.sem L β = 2 ^ D) :
    (uLeE n m i).sem L β = Search.uLeAt (n.sem L β) D (i.sem L β) := by
  simp only [uLeE, sem_addE, Ex.sem, hm, Search.uLeAt]

theorem sem_vEqE {m : Ex} (n i : Ex) (hm : m.sem L β = 2 ^ D) :
    (vEqE n m i).sem L β = Search.vEqAt (n.sem L β) D (i.sem L β) := by
  simp only [vEqE, sem_addE, sem_mulE, Ex.sem, hm, Search.vEqAt]

theorem sem_vLeE {m : Ex} (n i : Ex) (hm : m.sem L β = 2 ^ D) :
    (vLeE n m i).sem L β = Search.vLeAt (n.sem L β) D (i.sem L β) := by
  simp only [vLeE, sem_addE, sem_mulE, Ex.sem, hm, Search.vLeAt]

theorem sem_selectorE {m : Ex} (n c : Ex) (hm : m.sem L β = 2 ^ D) :
    (selectorE n m c).sem L β = Search.selectorAt (n.sem L β) D (c.sem L β) := by
  simp only [selectorE, sem_addE, sem_mulE, Ex.sem, hm, Search.selectorAt]

theorem sem_codeVarE {m : Ex} (n c : Ex) (hm : m.sem L β = 2 ^ D) :
    (codeVarE n m c).sem L β = Search.codeVarAt (n.sem L β) D (c.sem L β) := by
  simp only [codeVarE, sem_addE, sem_mulE, Ex.sem, hm, Search.codeVarAt]

end Sem

theorem poly_signE {t : Ex} (ht : t.PolyBounded) : (signE t).PolyBounded := by
  unfold signE
  poly_tac

theorem poly_rowE {m t : Ex} (hm : m.PolyBounded) (ht : t.PolyBounded) : (rowE m t).PolyBounded :=
    by
  unfold rowE
  poly_tac

theorem poly_colE {m t : Ex} (hm : m.PolyBounded) (ht : t.PolyBounded) : (colE m t).PolyBounded :=
    by
  unfold colE
  poly_tac

theorem poly_cellE {m i j : Ex} (hm : m.PolyBounded) (hi : i.PolyBounded) (hj : j.PolyBounded) :
    (cellE m i j).PolyBounded := by
  unfold cellE
  poly_tac

theorem poly_tagE {m a b p : Ex} (hm : m.PolyBounded) (ha : a.PolyBounded) (hb : b.PolyBounded)
    (hp : p.PolyBounded) :
    (tagE m a b p).PolyBounded := by
  unfold tagE
  poly_tac

theorem poly_widthE {m : Ex} (hm : m.PolyBounded) : (widthE m).PolyBounded := by
  unfold widthE
  poly_tac

theorem poly_auxSizeE {m : Ex} (hm : m.PolyBounded) : (auxSizeE m).PolyBounded := by
  unfold auxSizeE
  poly_tac

theorem poly_sizeE {n m : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) : (sizeE n m).PolyBounded :=
    by
  unfold sizeE
  poly_tac

theorem poly_uEqE {n i : Ex} (hn : n.PolyBounded) (hi : i.PolyBounded) : (uEqE n i).PolyBounded :=
    by
  unfold uEqE
  poly_tac

theorem poly_uLeE {n m i : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hi : i.PolyBounded) :
    (uLeE n m i).PolyBounded := by
  unfold uLeE
  poly_tac

theorem poly_vEqE {n m i : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hi : i.PolyBounded) :
    (vEqE n m i).PolyBounded := by
  unfold vEqE
  poly_tac

theorem poly_vLeE {n m i : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hi : i.PolyBounded) :
    (vLeE n m i).PolyBounded := by
  unfold vLeE
  poly_tac

theorem poly_selectorE {n m c : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hc : c.PolyBounded) :
    (selectorE n m c).PolyBounded := by
  unfold selectorE
  poly_tac

theorem poly_codeVarE {n m c : Ex} (hn : n.PolyBounded) (hm : m.PolyBounded) (hc : c.PolyBounded) :
    (codeVarE n m c).PolyBounded := by
  unfold codeVarE
  poly_tac

end B0015.Poly
