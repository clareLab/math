module

public import B0016.Defs.Isolate

@[expose] public section

namespace B0016

open B0016.Statements

def nholds (env : Node → Bool) (cs : List (List NLit)) : Bool :=
  cs.all fun c => c.any (nval env)

def gholds (env : Node → Bool) (ev : Guard → Bool) (body : List (List NLit × Guard)) : Bool :=
  body.all fun e => !ev e.2 || e.1.any (nval env)

def varL (l : Lit) : NLit := (Node.var l.1, l.2)

theorem litVal_true (a : ℕ → Bool) (v : ℕ) : litVal a (v, true) = a v := by
  simp [litVal]

theorem litVal_false (a : ℕ → Bool) (v : ℕ) : litVal a (v, false) = !a v := by
  simp only [litVal]; cases a v <;> rfl

theorem nval_true (env : Node → Bool) (v : Node) : nval env (v, true) = env v := by
  simp [nval]

theorem nval_false (env : Node → Bool) (v : Node) : nval env (v, false) = !env v := by
  simp only [nval]; cases env v <;> rfl

theorem nval_not (env : Node → Bool) (v : Node) (b : Bool) :
    nval env (v, !b) = !nval env (v, b) := by
  simp only [nval]; cases env v <;> cases b <;> rfl

theorem nval_nneg (env : Node → Bool) (l : NLit) : nval env (nneg l) = !nval env l := by
  simp only [nval, nneg]; cases env l.1 <;> cases l.2 <;> rfl

theorem nval_zeroL (env : Node → Bool) : nval env zeroL = env Node.mask :=
  nval_true env Node.mask

theorem nval_oneL (env : Node → Bool) : nval env oneL = !env Node.mask :=
  nval_false env Node.mask

theorem nval_mask (env : Node → Bool) (v : Node) (b X μ : Bool) (h : env v = (X ^^ μ)) :
    nval env (v, b) = ((X == b) ^^ μ) := by
  simp only [nval, h]; cases X <;> cases b <;> cases μ <;> rfl

theorem nholds_defClauses (env : Node → Bool) (o : Node) (d : Def) :
    nholds env (defClauses o d) = (env o == defVal env d) := by
  cases d with
  | maj u v w =>
    simp only [defClauses, defVal, majPair, maj3, nholds, List.all_append, List.all_cons,
      List.all_nil, List.any_cons, List.any_nil, nval_nneg, nval_true, nval_false]
    cases nval env u <;> cases nval env v <;> cases nval env w <;> cases env o <;> rfl
  | copy u sp =>
    simp only [defClauses, defVal, nholds, List.all_cons, List.all_nil, List.any_cons,
      List.any_nil, nval_nneg, nval_true, nval_false]
    cases nval env u <;> cases env o <;> cases env sp <;> rfl

theorem defVal_maj (env : Node → Bool) (u v w : NLit) :
    defVal env (Def.maj u v w) = maj3 (nval env u) (nval env v) (nval env w) := rfl

theorem defVal_copy (env : Node → Bool) (u : NLit) (sp : Node) :
    defVal env (Def.copy u sp) = nval env u := rfl

theorem defVal_andD (env : Node → Bool) (u v : NLit) :
    defVal env (andD u v) = maj3 (nval env u) (nval env v) (env Node.mask) := by
  simp only [andD, defVal, nval_zeroL]

theorem defVal_orD (env : Node → Bool) (u v : NLit) :
    defVal env (orD u v) = maj3 (nval env u) (nval env v) (!env Node.mask) := by
  simp only [orD, defVal, nval_oneL]

theorem maj3_and (A B μ : Bool) : maj3 (A ^^ μ) (B ^^ μ) μ = ((A && B) ^^ μ) := by
  cases A <;> cases B <;> cases μ <;> rfl

theorem maj3_or (A B μ : Bool) : maj3 (A ^^ μ) (B ^^ μ) (!μ) = ((A || B) ^^ μ) := by
  cases A <;> cases B <;> cases μ <;> rfl

theorem defVal_andD_mask {env : Node → Bool} {u v : NLit} {A B : Bool}
    (hu : nval env u = (A ^^ env Node.mask)) (hv : nval env v = (B ^^ env Node.mask)) :
    defVal env (andD u v) = ((A && B) ^^ env Node.mask) := by
  rw [defVal_andD, hu, hv, maj3_and]

theorem defVal_orD_mask {env : Node → Bool} {u v : NLit} {A B : Bool}
    (hu : nval env u = (A ^^ env Node.mask)) (hv : nval env v = (B ^^ env Node.mask)) :
    defVal env (orD u v) = ((A || B) ^^ env Node.mask) := by
  rw [defVal_orD, hu, hv, maj3_or]

theorem nval_zeroL_mask (env : Node → Bool) : nval env zeroL = (false ^^ env Node.mask) := by
  rw [nval_zeroL]; cases env Node.mask <;> rfl

theorem nval_oneL_mask (env : Node → Bool) : nval env oneL = (true ^^ env Node.mask) := by
  rw [nval_oneL]; cases env Node.mask <;> rfl

theorem evalGuard_always {n d : ℕ} (z : Fin n → Bits d) (π : ℕ → Bool) (P : Bits d → Bool) :
    evalGuard z π P always = true := by
  simp [evalGuard, always, srcVal]

theorem gholds_append (env : Node → Bool) (ev : Guard → Bool)
    (b b' : List (List NLit × Guard)) :
    gholds env ev (b ++ b') = (gholds env ev b && gholds env ev b') := by
  simp [gholds]

theorem gholds_flatMap {α : Type} (env : Node → Bool) (ev : Guard → Bool) (l : List α)
    (f : α → List (List NLit × Guard)) :
    gholds env ev (l.flatMap f) = l.all fun a => gholds env ev (f a) := by
  simp [gholds, List.all_flatMap]

theorem gholds_map_guard (env : Node → Bool) (ev : Guard → Bool) (cs : List (List NLit))
    (g : Guard) : gholds env ev (cs.map fun cl => (cl, g)) = (!ev g || nholds env cs) := by
  cases h : ev g <;> simp [gholds, nholds, h, Function.comp_def]

theorem gholds_cellBody (env : Node → Bool) (ev : Guard → Bool) (c : Cell) :
    gholds env ev (cellBody c) = c.2.all fun a => !ev a.1 || (env c.1 == defVal env a.2) := by
  simp only [cellBody, gholds_flatMap, gholds_map_guard, nholds_defClauses]

theorem gholds_instr1 (env : Node → Bool) (ev : Guard → Bool) (hev : ev always = true)
    (o : Node) (df : Def) : gholds env ev (cellBody (instr1 o df)) = (env o == defVal env df) := by
  simp [gholds_cellBody, instr1, hev]

theorem gholds_checkBody (env : Node → Bool) (ev : Guard → Bool) (hev : ev always = true)
    (m : ℕ) (cl : ℕ → Clause) :
    gholds env ev (checkBody m cl) = (List.range m).all fun c =>
      (env (Node.chk c) || nval env (varL ((cl c).getD 2 (0, true))) || env Node.mask) &&
        (!env (Node.chk c) || !nval env (varL ((cl c).getD 2 (0, true))) ||
          !env Node.mask) := by
  simp only [checkBody, gholds_flatMap]
  simp only [gholds, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, hev, nval_true, nval_false, nval_not, varL, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_true, Bool.or_assoc]

theorem gholds_pinBody (env : Node → Bool) (ev : Guard → Bool) (pins : List ℕ) :
    gholds env ev (pinBody pins) = (List.range pins.length).all fun k =>
      (!ev (Src.pin k, false) || (env (Node.var (pins.getD k 0)) == env Node.mask)) &&
        (!ev (Src.pin k, true) || (env (Node.var (pins.getD k 0)) == !env Node.mask)) := by
  simp only [pinBody, gholds_flatMap, gholds_append, gholds_map_guard, nholds_defClauses,
    defVal_copy, nval_zeroL, nval_oneL]

theorem gholds_tableBody (env : Node → Bool) (ev : Guard → Bool) (s : ℕ) :
    gholds env ev (tableBody s) = (List.range (2 ^ deg s)).all fun j =>
      (!ev (Src.tab j, true) || (env Node.mask || !env (endA s j) || !env (endB s j))) &&
        (!ev (Src.tab j, false) || (!env Node.mask || env (endA s j) || env (endB s j))) := by
  simp only [tableBody, gholds_flatMap]
  simp only [gholds, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, nval_true, nval_false, Bool.or_false, Bool.and_true, Bool.or_assoc]

theorem gholds_symBody (env : Node → Bool) (ev : Guard → Bool) (s n : ℕ) (G : CNF)
    (pins : List ℕ) :
    gholds env ev (symBody s n G pins) =
      ((allCells s n G.length (clauseOf G)).all (fun c => gholds env ev (cellBody c)) &&
        gholds env ev (checkBody G.length (clauseOf G)) && gholds env ev (pinBody pins) &&
        gholds env ev (tableBody s)) := by
  simp only [symBody, gholds_append, gholds_flatMap]

theorem holds_cons (a : ℕ → Bool) (c : Clause) (G : CNF) :
    holds a (c :: G) = (c.any (litVal a) && holds a G) := by
  simp [holds]

theorem holds_append (a : ℕ → Bool) (G G' : CNF) :
    holds a (G ++ G') = (holds a G && holds a G') := by
  simp [holds]

theorem holds_flatMap {α : Type} (a : ℕ → Bool) (l : List α) (f : α → CNF) :
    holds a (l.flatMap f) = l.all (fun e => holds a (f e)) := by
  simp [holds, List.all_flatMap]

theorem holds_filter_map {α : Type} (a : ℕ → Bool) (p : α → Bool) (l : List (Clause × α)) :
    holds a ((l.filter fun e => p e.2).map Prod.fst) =
      l.all fun e => !p e.2 || e.1.any (litVal a) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases h : p e.2
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, ih, List.all_cons,
        Bool.not_false, Bool.true_or, Bool.true_and]
    · simp only [List.filter_cons, h, ↓reduceIte, List.map_cons, holds_cons, ih, List.all_cons,
        Bool.not_true, Bool.false_or]

theorem litVal_toLit (a : ℕ → Bool) (L : List Node) (l : NLit) :
    litVal a (toLit L l) = nval (fun v => a (nodeIdx L v)) l := rfl

theorem holds_qf (a : ℕ → Bool) (s n : ℕ) (G : CNF) (pins : List ℕ)
    (z : Fin n → Bits (deg s)) (π : ℕ → Bool) (P : Bits (deg s) → Bool) :
    holds a (qf s n G pins z π P) =
      gholds (fun v => a (nodeIdx (nodeList s n G) v)) (evalGuard z π P)
        (symBody s n G pins) := by
  rw [qf, holds_filter_map]
  simp only [qfBody, gholds, List.all_map, Function.comp_def, List.any_map, litVal_toLit]

theorem solution_qf_iff {s n : ℕ} {G : CNF} {pins : List ℕ} {z : Fin n → Bits (deg s)}
    {π : ℕ → Bool} {P : Bits (deg s) → Bool} {N : ℕ} (w : Fin N → Bool) :
    Solution N (qf s n G pins z π P) w ↔
      gholds (fun v => ext w (nodeIdx (nodeList s n G) v)) (evalGuard z π P)
        (symBody s n G pins) = true := by
  rw [Solution, holds_qf]

theorem holds_fill (a : ℕ → Bool) (c : Clause) : holds a (fill c) = c.any (litVal a) := by
  match c with
  | [] =>
    simp only [fill, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      litVal_true, litVal_false]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl
  | [l] =>
    simp only [fill, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      litVal_true, litVal_false]
    cases litVal a l <;> cases a ((spares [l]).getD 0 0) <;>
      cases a ((spares [l]).getD 1 0) <;> rfl
  | [l₁, l₂] =>
    simp only [fill, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
      litVal_true, litVal_false]
    cases litVal a l₁ <;> cases litVal a l₂ <;> cases a ((spares [l₁, l₂]).getD 0 0) <;> rfl
  | l₁ :: l₂ :: l₃ :: r =>
    show holds a [l₁ :: l₂ :: l₃ :: r] = _
    simp [holds]

theorem holds_eqCl (x : ℕ → Bool) (u v w : ℕ) : holds x (eqCl u v w) = (x u == x v) := by
  simp only [eqCl, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    litVal_true, litVal_false]
  cases x u <;> cases x v <;> cases x w <;> rfl

theorem holds_andCl (x : ℕ → Bool) (p a b y : ℕ) :
    holds x (andCl p a b y) = (x p == (x a && x b)) := by
  simp only [andCl, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    litVal_true, litVal_false]
  cases x p <;> cases x a <;> cases x b <;> cases x y <;> rfl

theorem holds_xorCl (x : ℕ → Bool) (t a b : ℕ) :
    holds x (xorCl t a b) = (x t == (x a ^^ x b)) := by
  simp only [xorCl, holds, List.all_cons, List.all_nil, List.any_cons, List.any_nil,
    litVal_true, litVal_false]
  cases x t <;> cases x a <;> cases x b <;> rfl

end B0016
