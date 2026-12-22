module

public import B0016.QueryFormula.Shape

@[expose] public section

namespace B0016

open B0016.Statements

def coefBit {n d : ℕ} (z : Fin n → Bits d) (i k : ℕ) : Bool :=
  if h : i < n ∧ k < d then z ⟨i, h.1⟩ ⟨k, h.2⟩ else false

def psum {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) (k i : ℕ) : Bool :=
  (List.range (i + 1)).foldl (fun acc j => acc ^^ (ext x j && coefBit z j k)) false

def AccOk {n d : ℕ} (env : Node → Bool) (z : Fin n → Bits d) (x : Fin n → Bool) (k : ℕ) :
    Prop :=
  env (Node.acc k 0) = (psum z x k 0 ^^ env Node.sign) ∧
    ∀ i < n - 1,
      env (Node.lor k (i + 1)) = ((psum z x k i || ext x (i + 1)) ^^ env Node.sign) ∧
        env (Node.land k (i + 1)) = ((psum z x k i && ext x (i + 1)) ^^ env Node.sign) ∧
        env (Node.acc k (i + 1)) = (psum z x k (i + 1) ^^ env Node.sign)

def VarsSigned {n : ℕ} (env : Node → Bool) (x : Fin n → Bool) : Prop :=
  ∀ i < n, env (Node.var i) = (ext x i ^^ env Node.sign)

def clauseLit (G : CNF) (c j : ℕ) : Lit := (clauseOf G c).getD j (0, true)

theorem coefBit_lt {n d : ℕ} {z : Fin n → Bits d} {i k : ℕ} (h : coefBit z i k = true) :
    i < n := by
  unfold coefBit at h
  split_ifs at h with hik
  exact hik.1

theorem psum_zero {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) (k : ℕ) :
    psum z x k 0 = (ext x 0 && coefBit z 0 k) := by
  simp [psum]

theorem psum_succ {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) (k i : ℕ) :
    psum z x k (i + 1) = (psum z x k i ^^ (ext x (i + 1) && coefBit z (i + 1) k)) := by
  rw [psum, List.range_succ, List.foldl_append]
  rfl

theorem foldl_finRange_xor (n : ℕ) (g : ℕ → Bool) :
    (List.finRange n).foldl (fun acc (i : Fin n) => acc ^^ g i.val) false =
      (List.range n).foldl (fun acc j => acc ^^ g j) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last, List.foldl_append, List.foldl_map, List.range_succ,
      List.foldl_append]
    simp only [Fin.val_castSucc, Fin.val_last, List.foldl_cons, List.foldl_nil]
    rw [ih]

theorem psum_tag {n d : ℕ} (z : Fin n → Bits d) (x : Fin n → Bool) {k : ℕ} (hn : 0 < n)
    (hk : k < d) : psum z x k (n - 1) = tag z x ⟨k, hk⟩ := by
  have h1 : (fun acc (i : Fin n) => acc ^^ (x i && z i ⟨k, hk⟩)) =
      fun acc (i : Fin n) => acc ^^ (ext x i.val && coefBit z i.val k) := by
    funext acc i
    simp [ext, coefBit, hk]
  rw [psum, Nat.sub_add_cancel hn]
  show _ = (List.finRange n).foldl (fun acc i => acc ^^ (x i && z i ⟨k, hk⟩)) false
  rw [h1, foldl_finRange_xor n (fun j => ext x j && coefBit z j k)]

theorem evalGuard_coef {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool)
    (i k : ℕ) (b : Bool) : evalGuard z π P (Src.coef i k, b) = (coefBit z i k == b) := rfl

theorem evalGuard_pin {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool)
    (k : ℕ) (b : Bool) : evalGuard z π P (Src.pin k, b) = (π k == b) := rfl

theorem gholds_coef {n d : ℕ} (env : Node → Bool) (z : Fin n → Bits d) (π : ℕ → Bool)
    (P : Bits d → Bool) (o : Node) (i k : ℕ) (d₁ d₂ : Def) :
    gholds env (evalGuard z π P)
        (cellBody (o, [((Src.coef i k, true), d₁), ((Src.coef i k, false), d₂)])) =
      (env o == if coefBit z i k = true then defVal env d₁ else defVal env d₂) := by
  rw [gholds_cellBody]
  simp only [List.all_cons, List.all_nil, evalGuard_coef]
  cases coefBit z i k <;> simp

theorem accCells_all_iff {n d : ℕ} (env : Node → Bool) (z : Fin n → Bits d) (π : ℕ → Bool)
    (P : Bits d → Bool) (k : ℕ) :
    (accCells n k).all (fun c => gholds env (evalGuard z π P) (cellBody c)) = true ↔
      env (Node.acc k 0) =
          (if coefBit z 0 k = true then env (Node.var 0) else env Node.sign) ∧
        ∀ i < n - 1,
          env (Node.lor k (i + 1)) =
              maj3 (env (Node.acc k i)) (env (Node.var (i + 1))) (!env Node.sign) ∧
            env (Node.land k (i + 1)) =
              maj3 (env (Node.acc k i)) (env (Node.var (i + 1))) (env Node.sign) ∧
            env (Node.acc k (i + 1)) =
              (if coefBit z (i + 1) k = true then
                maj3 (env (Node.lor k (i + 1))) (!env (Node.land k (i + 1))) (env Node.sign)
              else env (Node.acc k i)) := by
  have hev := evalGuard_always z π P
  simp only [accCells, List.all_cons, List.all_flatMap, List.all_nil, Bool.and_true,
    gholds_coef, gholds_instr1 _ _ hev, defVal_copy, defVal_maj, defVal_orD, defVal_andD,
    nval_true, nval_false, nval_zeroL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range]

theorem acc0_val {n d : ℕ} {env : Node → Bool} {z : Fin n → Bits d} {x : Fin n → Bool}
    (henv : VarsSigned env x) (k : ℕ) :
    (if coefBit z 0 k = true then env (Node.var 0) else env Node.sign) =
      (psum z x k 0 ^^ env Node.sign) := by
  rw [psum_zero]
  cases h : coefBit z 0 k
  · simp
  · simp only [↓reduceIte]
    rw [henv 0 (coefBit_lt h), Bool.and_true]

theorem step_val (c A X μ : Bool) :
    (if c = true then maj3 ((A || X) ^^ μ) (!((A && X) ^^ μ)) μ else (A ^^ μ)) =
      ((A ^^ (X && c)) ^^ μ) := by
  cases c <;> cases A <;> cases X <;> cases μ <;> rfl

theorem accCells_iff {n d : ℕ} {env : Node → Bool} {z : Fin n → Bits d} {x : Fin n → Bool}
    (π : ℕ → Bool) (P : Bits d → Bool) (henv : VarsSigned env x) (k : ℕ) :
    (accCells n k).all (fun c => gholds env (evalGuard z π P) (cellBody c)) = true ↔
      AccOk env z x k := by
  rw [accCells_all_iff, acc0_val henv]
  constructor
  · rintro ⟨h0, hs⟩
    have hacc : ∀ i, i ≤ n - 1 → env (Node.acc k i) = (psum z x k i ^^ env Node.sign) := by
      intro i
      induction i with
      | zero => intro _; exact h0
      | succ i ih =>
        intro hi
        obtain ⟨hl, ha, hc⟩ := hs i (by omega)
        have hv := henv (i + 1) (by omega)
        rw [hc, hl, ha, ih (by omega), hv, maj3_or, maj3_and, step_val, psum_succ]
    refine ⟨h0, fun i hi => ?_⟩
    obtain ⟨hl, ha, -⟩ := hs i hi
    have hv := henv (i + 1) (by omega)
    refine ⟨?_, ?_, hacc (i + 1) (by omega)⟩
    · rw [hl, hacc i (by omega), hv, maj3_or]
    · rw [ha, hacc i (by omega), hv, maj3_and]
  · rintro ⟨h0, hs⟩
    refine ⟨h0, fun i hi => ?_⟩
    obtain ⟨hl, ha, hc⟩ := hs i hi
    have hprev : env (Node.acc k i) = (psum z x k i ^^ env Node.sign) := by
      cases i with
      | zero => exact h0
      | succ i => exact (hs i (by omega)).2.2
    have hv := henv (i + 1) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [hl, hprev, hv, maj3_or]
    · rw [ha, hprev, hv, maj3_and]
    · rw [hc, hl, ha, hprev, step_val, psum_succ]

theorem linear_spec {n : ℕ} (s : ℕ) {env : Node → Bool} {z : Fin n → Bits (deg s)}
    {x : Fin n → Bool} (π : ℕ → Bool) (P : Bits (deg s) → Bool) (henv : VarsSigned env x) :
    (chainBlock s n).all (fun c => gholds env (evalGuard z π P) (cellBody c)) = true ↔
      ∀ k < deg s, AccOk env z x k := by
  simp only [chainBlock, List.all_flatMap, List.all_eq_true, List.mem_range]
  exact forall₂_congr fun k _ => by
    rw [← List.all_eq_true]
    exact accCells_iff π P henv k

theorem linear_out {n : ℕ} (s : ℕ) {env : Node → Bool} {z : Fin n → Bits (deg s)}
    {x : Fin n → Bool} (π : ℕ → Bool) (P : Bits (deg s) → Bool) (henv : VarsSigned env x)
    (hn : 0 < n)
    (h : (chainBlock s n).all (fun c => gholds env (evalGuard z π P) (cellBody c)) = true)
    {k : ℕ} (hk : k < deg s) :
    env (Node.acc k (n - 1)) = (tag z x ⟨k, hk⟩ ^^ env Node.sign) := by
  obtain ⟨h0, hs⟩ := (linear_spec s π P henv).1 h k hk
  rw [← psum_tag z x hn hk]
  rcases Nat.eq_zero_or_pos (n - 1) with h1 | h1
  · rw [h1]
    exact h0
  · obtain ⟨i, hi⟩ : ∃ i, n - 1 = i + 1 := ⟨n - 1 - 1, by omega⟩
    rw [hi]
    exact (hs i (by omega)).2.2

theorem nval_var_signed {n : ℕ} {env : Node → Bool} {x : Fin n → Bool}
    (henv : VarsSigned env x) {l : Lit} (hl : l.1 < n) :
    nval env (Node.var l.1, l.2) = (litVal (ext x) l ^^ env Node.sign) :=
  nval_sign env _ l.2 _ _ (henv l.1 hl)

theorem clauseCells_iff {n : ℕ} {env : Node → Bool} {x : Fin n → Bool} (ev : Guard → Bool)
    (hev : ev always = true) (henv : VarsSigned env x) (G : CNF) (hG : Exact3 n G) :
    (clauseCells G.length (clauseOf G)).all (fun c => gholds env ev (cellBody c)) = true ↔
      ∀ c < G.length, env (Node.chk c) =
        ((litVal (ext x) (clauseLit G c 0) || litVal (ext x) (clauseLit G c 1)) ^^
          env Node.sign) := by
  simp only [clauseCells, List.all_map, Function.comp_def, gholds_instr1 _ _ hev,
    List.all_eq_true, List.mem_range, beq_iff_eq, defVal_orD]
  refine forall₂_congr fun c hc => ?_
  rw [nval_var_signed henv (clauseOf_var_lt hG hc (by omega : 0 < 3)),
    nval_var_signed henv (clauseOf_var_lt hG hc (by omega : 1 < 3)), maj3_or]
  rfl

theorem check_val (C L μ : Bool) :
    (((C ^^ μ) || (L ^^ μ) || μ) && (!(C ^^ μ) || !(L ^^ μ) || !μ)) = (C || L) := by
  cases C <;> cases L <;> cases μ <;> rfl

theorem pin_val (p X μ : Bool) :
    ((!(p == false) || ((X ^^ μ) == μ)) && (!(p == true) || ((X ^^ μ) == !μ))) =
      (X == p) := by
  cases p <;> cases X <;> cases μ <;> rfl

theorem any_three (f : Lit → Bool) {cl : Clause} (h : cl.length = 3) :
    cl.any f = (f (cl.getD 0 (0, true)) || f (cl.getD 1 (0, true)) || f (cl.getD 2 (0, true))) := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 h
  simp [Bool.or_assoc]

theorem solution_iff_lits {n : ℕ} {x : Fin n → Bool} {G : CNF} (hG : Exact3 n G) :
    Solution n G x ↔ ∀ c < G.length,
      (litVal (ext x) (clauseLit G c 0) || litVal (ext x) (clauseLit G c 1) ||
        litVal (ext x) (clauseLit G c 2)) = true := by
  rw [Solution, holds, List.all_eq_true]
  constructor
  · intro h c hc
    have hmem : clauseOf G c ∈ G := by
      rw [clauseOf, List.getD_eq_getElem _ _ hc]
      exact List.getElem_mem _
    rw [clauseLit, clauseLit, clauseLit, ← any_three _ (hG _ hmem).1]
    exact h _ hmem
  · intro h cl hcl
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hcl
    have hcl' : clauseOf G c = G[c] := by rw [clauseOf, List.getD_eq_getElem _ _ hc]
    have := h c hc
    rw [clauseLit, clauseLit, clauseLit, hcl', ← any_three _ (hG _ hcl).1] at this
    exact this

theorem checkBody_iff {n : ℕ} {env : Node → Bool} {x : Fin n → Bool} (ev : Guard → Bool)
    (hev : ev always = true) (henv : VarsSigned env x) {G : CNF} (hG : Exact3 n G)
    (hchk : ∀ c < G.length, env (Node.chk c) =
      ((litVal (ext x) (clauseLit G c 0) || litVal (ext x) (clauseLit G c 1)) ^^
        env Node.sign)) :
    gholds env ev (checkBody G.length (clauseOf G)) = true ↔ Solution n G x := by
  rw [gholds_checkBody env ev hev, solution_iff_lits hG, List.all_eq_true]
  simp only [List.mem_range]
  refine forall₂_congr fun c hc => ?_
  have h2 : nval env (varL (clauseLit G c 2)) =
      (litVal (ext x) (clauseLit G c 2) ^^ env Node.sign) :=
    nval_var_signed henv (clauseOf_var_lt hG hc (by omega : 2 < 3))
  rw [show (clauseOf G c).getD 2 (0, true) = clauseLit G c 2 from rfl, h2, hchk c hc,
    check_val]

theorem pinBody_iff {n d : ℕ} {env : Node → Bool} {x : Fin n → Bool} (z : Fin n → Bits d)
    (π : ℕ → Bool) (P : Bits d → Bool) (henv : VarsSigned env x) {pins : List ℕ}
    (hp : ∀ p ∈ pins, p < n) :
    gholds env (evalGuard z π P) (pinBody pins) = true ↔ Pinned n pins π x := by
  rw [gholds_pinBody, List.all_eq_true, Pinned]
  simp only [List.mem_range, evalGuard_pin]
  refine forall₂_congr fun k hk => ?_
  have hlt : pins.getD k 0 < n := by
    rw [List.getD_eq_getElem _ _ hk]
    exact hp _ (List.getElem_mem _)
  rw [henv _ hlt, pin_val, beq_iff_eq]

theorem source_spec {n d : ℕ} {env : Node → Bool} {x : Fin n → Bool} (z : Fin n → Bits d)
    (π : ℕ → Bool) (P : Bits d → Bool) (henv : VarsSigned env x) {G : CNF} (hG : Exact3 n G)
    {pins : List ℕ} (hp : ∀ p ∈ pins, p < n) :
    ((clauseCells G.length (clauseOf G)).all
          (fun c => gholds env (evalGuard z π P) (cellBody c)) &&
        gholds env (evalGuard z π P) (checkBody G.length (clauseOf G)) &&
        gholds env (evalGuard z π P) (pinBody pins)) = true ↔
      (Solution n G x ∧ Pinned n pins π x) ∧
        ∀ c < G.length, env (Node.chk c) =
          ((litVal (ext x) (clauseLit G c 0) || litVal (ext x) (clauseLit G c 1)) ^^
            env Node.sign) := by
  have hev := evalGuard_always z π P
  rw [Bool.and_eq_true, Bool.and_eq_true, clauseCells_iff _ hev henv G hG,
    pinBody_iff z π P henv hp]
  constructor
  · rintro ⟨⟨hchk, hc⟩, hpin⟩
    exact ⟨⟨(checkBody_iff _ hev henv hG hchk).1 hc, hpin⟩, hchk⟩
  · rintro ⟨⟨hsol, hpin⟩, hchk⟩
    exact ⟨⟨hchk, (checkBody_iff _ hev henv hG hchk).2 hsol⟩, hpin⟩

end B0016
