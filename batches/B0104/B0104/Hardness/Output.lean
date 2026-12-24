module

public import B0104.Hardness.Scan
public import B0104.Hardness.Pattern

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd B0001.Statements.Logic B0001.Statements.PNP Statements

theorem emitRows_append (C : ℕ) (rest : List ℕ) : ∀ (l cur : List ℕ), (∀ n ∈ l, n ≠ 0) →
    emitRows C cur (l ++ 0 :: rest) = memberBits (l.reverse ++ cur) 1 C ++ emitRows C [] rest
  | [], cur, _ => by simp [emitRows]
  | n :: l, cur, h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (h n (by simp))
    rw [List.cons_append, emitRows, emitRows_append C rest l _ (fun m hm => h m (by simp [hm]))]
    simp

theorem emitRows_varRows (C : ℕ) : ∀ (k : ℕ) (rest : List ℕ),
    emitRows C [] (varRows k ++ rest) =
      (List.range k).flatMap (fun v => memberBits [v + v + 2, v + v + 1] 1 C) ++
        emitRows C [] rest
  | 0, rest => by simp [varRows]
  | k + 1, rest => by
    have e : varRows (k + 1) ++ rest = varRows k ++ ([k + k + 1, k + k + 2] ++ 0 :: rest) := by
      simp [varRows, List.range_succ]
    rw [e, emitRows_varRows C k, emitRows_append C rest]
    · simp [List.range_succ]
    · simp

theorem literalCode_ne_zero (l : Lit) : literalCode l ≠ 0 := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [literalCode]

theorem emitRows_codeList (C : ℕ) : ∀ (φ : CNF) (rest : List ℕ),
    emitRows C [] (codeList φ ++ rest) =
      φ.flatMap (fun cl => memberBits (cl.map literalCode).reverse 1 C) ++ emitRows C [] rest
  | [], rest => by simp [codeList]
  | cl :: φ, rest => by
    have e : codeList (cl :: φ) ++ rest = cl.map literalCode ++ 0 :: (codeList φ ++ rest) := by
      simp [codeList]
    rw [e, emitRows_append C, emitRows_codeList C φ rest]
    · simp
    · intro n hn
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hn
      exact literalCode_ne_zero l

theorem map_finRange_memberBits (cur : List ℕ) : ∀ (k c : ℕ) (f : Fin k → Bool),
    (∀ j : Fin k, f j = decide (c + j ∈ cur)) → (List.finRange k).map f = memberBits cur c k
  | 0, _, _, _ => by simp [memberBits]
  | k + 1, c, f, h => by
    rw [List.finRange_succ, List.map_cons, List.map_map, memberBits, h 0,
      map_finRange_memberBits cur k (c + 1) (f ∘ Fin.succ) (fun j => by
        show f j.succ = decide (c + 1 + ↑j ∈ cur)
        rw [h]
        show decide (c + (↑j + 1) ∈ cur) = decide (c + 1 + ↑j ∈ cur)
        rw [show c + (↑j + 1) = c + 1 + ↑j by omega])]
    simp

theorem flatMap_finRange {α : Type} : ∀ (k : ℕ) (F : Fin k → List α) (G : ℕ → List α),
    (∀ i : Fin k, F i = G i) → (List.finRange k).flatMap F = (List.range k).flatMap G
  | 0, _, _, _ => by simp
  | k + 1, F, G, h => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map, h 0,
      flatMap_finRange k (fun i => F i.succ) (fun i => G (i + 1)) (fun i => h i.succ)]
    rfl

theorem flatMap_range_getD {α β : Type} (K : α → List β) (d : α) : ∀ φ : List α,
    (List.range φ.length).flatMap (fun t => K (φ.getD t d)) = φ.flatMap K
  | [] => by simp
  | a :: φ => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.succ_eq_add_one]
    rw [flatMap_range_getD K d φ]

theorem literalCode_eq_iff (l : Lit) (j : ℕ) :
    literalCode l = 1 + j ↔ l = (j / 2, decide (j % 2 = 0)) := by
  obtain ⟨v, b⟩ := l
  change ℕ at v
  constructor
  · intro h
    cases b
    · have h' : 2 * (v : ℕ) + 2 = 1 + j := h
      have e1 : j / 2 = v := by omega
      have e2 : decide (j % 2 = 0) = false := decide_eq_false (by omega)
      rw [e1, e2]
    · have h' : 2 * (v : ℕ) + 1 = 1 + j := h
      have e1 : j / 2 = v := by omega
      have e2 : decide (j % 2 = 0) = true := decide_eq_true (by omega)
      rw [e1, e2]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    by_cases hj : j % 2 = 0
    · have e : literalCode (j / 2, decide (j % 2 = 0)) = 2 * (j / 2) + 1 := by
        rw [decide_eq_true hj]
        rfl
      omega
    · have e : literalCode (j / 2, decide (j % 2 = 0)) = 2 * (j / 2) + 2 := by
        rw [decide_eq_false hj]
        rfl
      omega

def coverRow (φ : CNF) (N i : ℕ) : List Bool :=
  if i < N then memberBits [i + i + 2, i + i + 1] 1 (2 * N)
  else memberBits ((φ.getD (i - N) []).map literalCode).reverse 1 (2 * N)

theorem coverRow_eq (φ : CNF) (N : ℕ) (i : Fin (N + φ.length)) :
    (List.finRange (2 * N)).map (coverPattern φ N i) = coverRow φ N i := by
  have hi := i.isLt
  by_cases h : (i : ℕ) < N
  · rw [coverRow, ite_eq_left h]
    refine map_finRange_memberBits _ _ _ _ (fun j => ?_)
    rw [coverPattern_variable φ i h]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact decide_eq_decide.2 (by constructor <;> intro h' <;> omega)
  · rw [coverRow, ite_eq_right h]
    refine map_finRange_memberBits _ _ _ _ (fun j => ?_)
    rw [coverPattern, dite_eq_right h, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : (i : ℕ) - N < φ.length), Option.getD_some]
    refine decide_eq_decide.2 ?_
    simp only [List.mem_reverse, List.mem_map, literalCode_eq_iff, exists_eq_right, iff_self]

theorem emitRows_cover (φ : CNF) (N : ℕ) :
    emitRows (2 * N) [] (varRows N ++ codeList φ) =
      (List.finRange (N + φ.length)).flatMap fun i =>
        (List.finRange (2 * N)).map (coverPattern φ N i) := by
  rw [flatMap_finRange _ _ (coverRow φ N) (coverRow_eq φ N), List.range_add,
    List.flatMap_append, List.flatMap_map]
  have e1 : (List.range N).flatMap (coverRow φ N) =
      (List.range N).flatMap (fun v => memberBits [v + v + 2, v + v + 1] 1 (2 * N)) := by
    simp only [List.flatMap_def]
    congr 1
    exact List.map_congr_left fun v hv => ite_eq_left (List.mem_range.1 hv)
  have e2 : (List.range φ.length).flatMap (fun t => coverRow φ N (N + t)) =
      (List.range φ.length).flatMap (fun t =>
        memberBits ((φ.getD t []).map literalCode).reverse 1 (2 * N)) := by
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [coverRow, ite_eq_right (Nat.not_lt.2 (Nat.le_add_right N t)), Nat.add_sub_cancel_left]
  rw [e1, e2,
    flatMap_range_getD (fun cl => memberBits (cl.map literalCode).reverse 1 (2 * N)) [],
    ← List.append_nil (varRows N ++ codeList φ), List.append_assoc, emitRows_varRows,
    emitRows_codeList]
  simp [emitRows]

theorem scan_toSt (q : ScanState) (hpar : q.parity = 0) (hpen : q.pending = 0)
    (hidx : q.index = 0) (hf : q.failure = 0) (hne : q.nonempty = 0) :
    q.toSt [] = (startState q.length q.clauses q.stack).toSt := by
  refine St_eq (fun r => ?_) (fun s => ?_) rfl rfl
  · cases r <;> simp [ScanState.toSt, ScanState.registers, PatternState.toSt,
      PatternState.registers, startState, hpar, hpen, hidx, hf, hne]
  · cases s <;> simp [ScanState.toSt, ScanState.stores, PatternState.toSt,
      PatternState.stores, startState]

theorem scan_toSt_valid (N m : ℕ) (S : List ℕ) :
    (⟨N, 0, 0, 0, 0, 0, m, S⟩ : ScanState).toSt [] = (startState N m S).toSt :=
  scan_toSt _ rfl rfl rfl rfl rfl

theorem eval_errorCmd_start (N m : ℕ) (S : List ℕ) :
    eval errorCmd (startState N m S).toSt = (startState N m S).toSt := by
  rw [errorCmd]
  pattern_ext

theorem errorCmd_error (s : St Register Store) :
    (eval errorCmd s).regs .error =
      s.regs .failure + s.regs .parity + s.regs .index + s.regs .nonempty := by
  simp [errorCmd, eval, mov]

theorem errorCmd_outr (s : St Register Store) : (eval errorCmd s).outr = s.outr := by
  simp [errorCmd, eval, mov]

theorem output_eq (x : Word) : (eval reductionCmd (init x)).outr.reverse = reduction x := by
  rw [reductionCmd, eval_seq, eval_seq, eval_scanCmd, eval_ifZ]
  by_cases h : ∃ φ, encCNF φ = x
  · have hφ : encCNF h.choose = x := h.choose_spec
    have hs : x.foldl scanStep ScanState.start =
        ⟨x.length, 0, 0, 0, 0, 0, h.choose.length, (codeList h.choose).reverse⟩ := by
      conv_lhs => rw [← hφ]
      rw [scan_encCNF h.choose, hφ]
    rw [hs, scan_toSt_valid, eval_errorCmd_start]
    split_ifs with hz
    · rw [eval_patternCmd, finalState_out, reduction, dite_eq_left h, List.reverse_reverse,
        ← two_mul, emitRows_cover]
      simp [encInstance]
    · exact absurd rfl hz
  · split_ifs with hz
    · rw [errorCmd_error] at hz
      change (x.foldl scanStep ScanState.start).failure +
        (x.foldl scanStep ScanState.start).parity + (x.foldl scanStep ScanState.start).index +
        (x.foldl scanStep ScanState.start).nonempty = 0 at hz
      exact absurd (scan_sound x (by omega) (by omega) (by omega) (by omega)) h
    · rw [reduction, dite_eq_right h]
      simp [eval, errorCmd_outr, ScanState.toSt, encInstance, List.finRange_succ]

end B0104
