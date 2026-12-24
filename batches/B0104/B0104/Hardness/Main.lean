module

public import B0104.Hardness.Output
public import B0104.Hardness.ScanCost
public import B0104.Hardness.PatternCost
public import B0001.CookLevin.Theorem

@[expose] public section

namespace B0104

open B0016.Poly B0016.Poly.Cmd B0001.Statements.Logic B0001.Statements.PNP Statements
open B0016.Statements (encNats)

theorem wrapCost_le (s : St Register Store) (M N : ℕ) (hM : ∀ r, s.regs r ≤ M)
    (hN : ∀ q, (encNats (s.lists q)).length ≤ N) :
    wrapCost s ≤ 2 * s.inp.length + 2 * s.outr.length + Fintype.card Register * (2 * M + 1) +
      Fintype.card Store * (2 * N + 1) + 3 := by
  unfold wrapCost
  have h1 : ((Finset.univ : Finset Register).toList.map fun r => 2 * s.regs r + 1).sum ≤
      Fintype.card Register * (2 * M + 1) := by
    have h := List.sum_le_length_nsmul ((Finset.univ : Finset Register).toList.map
      fun r => 2 * s.regs r + 1) (2 * M + 1) (by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨r, -, rfl⟩ := hy
        have := hM r
        omega)
    simpa [Finset.length_toList, Finset.card_univ] using h
  have h2 : ((Finset.univ : Finset Store).toList.map
      fun q => 2 * (encNats (s.lists q)).length + 1).sum ≤ Fintype.card Store * (2 * N + 1) := by
    have h := List.sum_le_length_nsmul ((Finset.univ : Finset Store).toList.map
      fun q => 2 * (encNats (s.lists q)).length + 1) (2 * N + 1) (by
        intro y hy
        simp only [List.mem_map] at hy
        obtain ⟨q, -, rfl⟩ := hy
        have := hN q
        omega)
    simpa [Finset.length_toList, Finset.card_univ] using h
  omega

theorem card_register : Fintype.card Register = 19 := rfl

theorem card_store : Fintype.card Store = 4 := rfl

theorem memberBits_length (cur : List ℕ) : ∀ c k : ℕ, (memberBits cur c k).length = k
  | _, 0 => rfl
  | c, k + 1 => by rw [memberBits, List.length_cons, memberBits_length cur (c + 1) k]

theorem emitRows_length (C : ℕ) : ∀ cur l : List ℕ, (emitRows C cur l).length ≤ C * l.length
  | _, [] => by simp [emitRows]
  | cur, 0 :: ns => by
    have := emitRows_length C [] ns
    rw [emitRows, List.length_append, memberBits_length, List.length_cons, Nat.mul_succ]
    omega
  | cur, (n + 1) :: ns => by
    have := emitRows_length C ((n + 1) :: cur) ns
    rw [emitRows, List.length_cons, Nat.mul_succ]
    omega

theorem restCurrent_length : ∀ cur l : List ℕ,
    (encNats (restCurrent cur l)).length ≤ (encNats cur).length + (encNats l).length
  | _, [] => by simp [restCurrent, encNats_nil]
  | cur, 0 :: ns => by
    have := restCurrent_length [] ns
    rw [restCurrent, encNats_cons_length]
    simp only [encNats_nil, List.length_nil] at this
    omega
  | cur, (n + 1) :: ns => by
    have := restCurrent_length ((n + 1) :: cur) ns
    rw [restCurrent, encNats_cons_length]
    rw [encNats_cons_length] at this
    omega

theorem wrapCost_final (N m : ℕ) (S : List ℕ) (M : ℕ) (hN : 2 * N + 2 ≤ M) (hm : m ≤ N)
    (hS : (encNats (varRows N)).length + (encNats S).length ≤ M) :
    wrapCost (finalState N m S).toSt ≤ 4 * N * M + 100 * M + 100 := by
  have hL : (encNats (varRows N ++ S.reverse)).length ≤ M := by
    rw [encNats_append, List.length_append, encNats_length S.reverse, List.sum_reverse,
      List.length_reverse, ← encNats_length]
    exact hS
  have hR := restCurrent_length [] (varRows N ++ S.reverse)
  simp only [encNats_nil, List.length_nil, Nat.zero_add] at hR
  have hE := emitRows_length (N + N) [] (varRows N ++ S.reverse)
  have hl := length_le_encNats_length (varRows N ++ S.reverse)
  have hEM : (N + N) * (varRows N ++ S.reverse).length ≤ (N + N) * M :=
    Nat.mul_le_mul_left _ (le_trans hl hL)
  have hW := wrapCost_le (finalState N m S).toSt M M (fun r => by
      cases r <;> simp [finalState, PatternState.toSt, PatternState.registers] <;> omega)
    (fun q => by
      cases q <;> simp [finalState, PatternState.toSt, PatternState.stores, encNats_nil] <;>
        omega)
  rw [card_register, card_store] at hW
  have hout : (finalState N m S).toSt.outr.length ≤ (N + N) * M + 5 * N + 4 := by
    simp only [finalState, PatternState.toSt, List.length_append, List.length_reverse,
      List.length_cons, List.length_replicate]
    omega
  have hinp : (finalState N m S).toSt.inp.length = 0 := rfl
  have e : 2 * ((N + N) * M) = 4 * N * M := by ring
  omega

theorem cost_bound (x : Word) :
    cost reductionCmd (init x) + wrapCost (eval reductionCmd (init x)) ≤
      10 ^ 8 * (x.length + 1) ^ 8 := by
  set n := x.length with hn
  have hqB := foldl_scanBound x ScanState.start scanBound_start
  have hql : (x.foldl scanStep ScanState.start).length = n := by
    rw [foldl_scan_length]
    show 0 + x.length = n
    omega
  have hscan := cost_scanCmd x
  rw [← hn] at hscan
  have herr := cost_errorCmd _ hqB
  rw [hql] at herr
  set M := 2 * n * n + 6 * n + 2 with hM
  have hpoly : n * (20 * n + 42) + 1 + (2 * n + 30) +
      ((M * (80 * (M + 1) ^ 3 + 1) + M * (16 * M + 31) + 8 * (M + 1) ^ 2 + 60 * M + 40) + 1) +
      (4 * n * M + 100 * M + 100) + 100 * n + 100 ≤ 10 ^ 8 * (n + 1) ^ 8 := by
    rw [hM]
    ring_nf
    omega
  rw [reductionCmd, cost_seq, cost_seq, eval_seq, eval_seq, eval_scanCmd, cost_ifZ, eval_ifZ]
  by_cases h : ∃ φ, encCNF φ = x
  · have hφ : encCNF h.choose = x := h.choose_spec
    have hs : x.foldl scanStep ScanState.start =
        ⟨n, 0, 0, 0, 0, 0, h.choose.length, (codeList h.choose).reverse⟩ := by
      conv_lhs => rw [← hφ]
      rw [scan_encCNF h.choose, hφ]
    rw [hs] at hqB herr ⊢
    simp only [ScanBound] at hqB
    obtain ⟨-, -, -, -, hcl, hst⟩ := hqB
    have hV := encNats_varRows n
    rw [scan_toSt_valid] at herr ⊢
    rw [eval_errorCmd_start]
    split_ifs with hz
    · rw [eval_patternCmd]
      have h1 := cost_patternCmd n h.choose.length (codeList h.choose).reverse M
        (by rw [hM]; nlinarith) (by omega) (by rw [hV, hM]; omega)
      have h2 := wrapCost_final n h.choose.length (codeList h.choose).reverse M
        (by rw [hM]; nlinarith) (by omega) (by rw [hV, hM]; omega)
      omega
    · exact absurd rfl hz
  · have hzero : (eval errorCmd ((x.foldl scanStep ScanState.start).toSt [])).regs .error ≠ 0 := by
      intro hz
      rw [errorCmd_error] at hz
      change (x.foldl scanStep ScanState.start).failure +
        (x.foldl scanStep ScanState.start).parity + (x.foldl scanStep ScanState.start).index +
        (x.foldl scanStep ScanState.start).nonempty = 0 at hz
      exact h (scan_sound x (by omega) (by omega) (by omega) (by omega))
    rw [ite_eq_right hzero, ite_eq_right hzero]
    generalize hq : x.foldl scanStep ScanState.start = q at hqB hql herr ⊢
    obtain ⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ := q
    simp only [ScanBound] at hqB
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hqB
    simp only at hql
    have hW := wrapCost_le (eval (.emit [true, false, false, false, false] : Program)
      (eval errorCmd ((⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ :
        ScanState).toSt []))) (4 * n + 4) (2 * n) (fun r => by
          cases r <;> simp [errorCmd, eval, mov, ScanState.toSt,
            ScanState.registers] <;> omega)
      (fun q => by
        cases q <;> simp [errorCmd, eval, mov, ScanState.toSt, ScanState.stores, encNats_nil]
        omega)
    rw [card_register, card_store] at hW
    have hout : (eval (.emit [true, false, false, false, false] : Program)
        (eval errorCmd ((⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ :
          ScanState).toSt []))).outr.length = 5 := by
      simp [eval, errorCmd_outr, ScanState.toSt]
    have hinp : (eval (.emit [true, false, false, false, false] : Program)
        (eval errorCmd ((⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ :
          ScanState).toSt []))).inp.length = 0 := by
      simp [eval, errorCmd, mov, ScanState.toSt]
    have hc : cost (.emit [true, false, false, false, false] : Program)
        (eval errorCmd ((⟨length, parity, pending, index, failure, nonempty, clauses, stack⟩ :
          ScanState).toSt [])) = 1 := rfl
    omega

theorem reduction_polyTime : PolyTimeFun reduction :=
  prog_poly reductionCmd reductionCmd_WF reduction output_eq
    (Polynomial.C (10 ^ 8) * (Polynomial.X + 1) ^ 8) (fun x => by
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_C] using cost_bound x)

theorem karpReduces_sat (S : Set ℕ) (hS : 0 ∈ S) :
    KarpReduces SATLang (SupportRestrictedLang S) :=
  ⟨reduction, reduction_polyTime, satLang_iff_reduction S hS⟩

theorem supportRestrictedLang_npHard (S : Set ℕ) (hS : 0 ∈ S) :
    NPHard (SupportRestrictedLang S) := fun L hL =>
  B0001.karpTrans L SATLang _ (B0001.satNPHard L hL) (karpReduces_sat S hS)

theorem supportRestrictedNPHard_holds : SupportRestrictedNPHard :=
  supportRestrictedLang_npHard

end B0104
