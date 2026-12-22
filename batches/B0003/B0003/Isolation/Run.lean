import B0003.Isolation.Compile

namespace B0003

open Statements

theorem run_shift {α : Type} (p : Prog α) (O : Oracle) (L : List QueryAnswer) :
    ∀ L' : List QueryAnswer, p.run O (L ++ L') =
      ((p.run (fun h => O (L ++ h)) L').1, L ++ (p.run (fun h => O (L ++ h)) L').2) := by
  induction p with
  | ret a => intro L'; rfl
  | ask N G k ih =>
    intro L'
    have e := ih (O (L ++ L') N G) (L' ++ [⟨N, G, O (L ++ L') N G⟩])
    rw [← List.append_assoc] at e
    exact e

theorem run_shift0 {α : Type} (p : Prog α) (O : Oracle) (L : List QueryAnswer) :
    p.run O L = ((p.run (fun h => O (L ++ h)) []).1, L ++ (p.run (fun h => O (L ++ h)) []).2) := by
  simpa using run_shift p O L []

theorem exact3_unitC {N z u v : ℕ} {b : Bool}
    (h : z ≠ u ∧ z ≠ v ∧ u ≠ v ∧ z < N ∧ u < N ∧ v < N) : Exact3 N (unitC z b u v) := by
  simp [Exact3, unitC, or_imp, forall_and]; omega

theorem compile_exact3 {n : ℕ} (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) (hn : 2 ≤ n)
    (hF : Exact3 n F) : Exact3 (n + eqs.length * (n + 1)) (compileTests n F eqs) := by
  simp only [compileTests]
  apply exact3_append (exact3_mono hF (by omega))
  apply exact3_flatMap
  intro t ht
  rw [List.mem_range] at ht
  have hb : t * (n + 1) + (n + 1) ≤ eqs.length * (n + 1) := by
    nlinarith [Nat.mul_le_mul_right (n + 1) (show t + 1 ≤ eqs.length by omega)]
  simp only [chainC]
  refine exact3_append (exact3_append ?_ (exact3_flatMap ?_)) ?_
  · exact exact3_unitC (by omega)
  · intro j hj
    rw [List.mem_range] at hj
    split
    · exact exact3_xorC (by omega)
    · exact exact3_eqC (by omega)
  · exact exact3_unitC (by omega)

theorem chainC_length (n : ℕ) (c : Fin n → Bool) (b : Bool) (o : ℕ) :
    (chainC n c b o).length = 4 * n + 8 := by
  simp only [chainC, List.length_append]
  rw [length_flatMap_const (List.range n)
    (fun j => if ext c j then xorC (o + j) j (o + j + 1) else eqC (o + j + 1) (o + j) 0) 4
    (fun j _ => by split <;> rfl)]
  simp only [unitC, List.length_cons, List.length_nil, List.length_range]
  omega

theorem compile_length {n : ℕ} (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) :
    (compileTests n F eqs).length = F.length + eqs.length * (4 * n + 8) := by
  simp only [compileTests, List.length_append]
  rw [length_flatMap_const (List.range eqs.length)
    (fun t => chainC n (eqs.getD t ((fun _ => false), false)).1
      (eqs.getD t ((fun _ => false), false)).2 (n + t * (n + 1))) (4 * n + 8)
    (fun t _ => chainC_length _ _ _ _), List.length_range]

def testBound (n : ℕ) (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) : ℕ :=
  256 * (n + eqs.length * (n + 1)) *
    gadgetSize (n + eqs.length * (n + 1)) (F.length + eqs.length * (4 * n + 8)) ^ 4

def Isolates (n : ℕ) (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) : Prop :=
  ∃ x, Solution n F x ∧ Satisfies eqs x ∧ ∀ y, Solution n F y → Satisfies eqs y → y = x

theorem compile_unique {n : ℕ} (F : CNF) (eqs : List ((Fin n → Bool) × Bool)) (hn : 2 ≤ n)
    (hF : Exact3 n F) (x : Fin n → Bool) (hx : Solution n F x) (hsat : Satisfies eqs x)
    (huniq : ∀ y, Solution n F y → Satisfies eqs y → y = x) :
    UniqueSolution (n + eqs.length * (n + 1)) (compileTests n F eqs)
      (fun j => liftC n eqs x j.val) := by
  have hF' := compile_exact3 F eqs hn hF
  have hext : ext (fun j : Fin (n + eqs.length * (n + 1)) => liftC n eqs x j.val) =
      fun k => if k < n + eqs.length * (n + 1) then liftC n eqs x k else false := by
    funext k
    simp only [ext]
    split_ifs <;> rfl
  refine ⟨?_, fun z hz => ?_⟩
  · show holds (ext _) (compileTests n F eqs) = true
    rw [holds_congr (a' := liftC n eqs x)]
    · exact compile_sound F eqs x hF hx hsat
    · intro c hc l hl
      rw [hext]
      simp only [if_pos ((hF' c hc).2.2 l hl)]
  · obtain ⟨h1, h2, h3⟩ := compile_complete F eqs hF (ext z) hz
    have hxz : (fun i : Fin n => ext z i.val) = x := huniq _ h1 h2
    funext j
    have := h3 j.val j.isLt
    rw [ext_val, hxz] at this
    exact this

theorem isolate_spec (n : ℕ) (F : CNF) (hn : 2 ≤ n) (hF : Exact3 n F) (O : Oracle) :
    ∀ (tests : List (List ((Fin n → Bool) × Bool))) (L : List QueryAnswer),
      (∃ e, ((isolateRun n F tests).run O L).2 = L ++ e ∧
        e.length ≤ (tests.map (testBound n F)).sum) ∧
      (∀ y, ((isolateRun n F tests).run O L).1 = some y → holds (ext y) F = true) ∧
      ((∃ eqs ∈ tests, Isolates n F eqs) →
        (∀ ex ∈ ((isolateRun n F tests).run O L).2, HalfRadiusAnswer ex) →
        ∃ y, ((isolateRun n F tests).run O L).1 = some y) := by
  intro tests
  induction tests with
  | nil =>
    intro L
    refine ⟨⟨[], by simp [isolateRun, Prog.run], by simp⟩, by simp [isolateRun, Prog.run], ?_⟩
    rintro ⟨eqs, h, -⟩
    simp at h
  | cons eqs rest ih =>
    intro L
    have hF' := compile_exact3 F eqs hn hF
    obtain ⟨hcalls, -, hsol, hcor⟩ :=
      halfRadiusDecoder (n + eqs.length * (n + 1)) (compileTests n F eqs) hF'
    have hc := hcalls (fun h => O (L ++ h))
    have hs := hsol (fun h => O (L ++ h))
    have hk := hcor (fun h => O (L ++ h))
    rw [compile_length] at hc
    simp only [isolateRun]
    rw [run_bind, run_shift0 (decoder (n + eqs.length * (n + 1)) (compileTests n F eqs)) O L]
    generalize (decoder (n + eqs.length * (n + 1)) (compileTests n F eqs)).run
      (fun h => O (L ++ h)) [] = res at hc hs hk ⊢
    obtain ⟨r, lg⟩ := res
    dsimp only at hc hs hk ⊢
    have hbound : lg.length ≤ testBound n F eqs := hc
    have hnext : ((∃ eqs' ∈ eqs :: rest, Isolates n F eqs') →
          (∀ ex ∈ ((isolateRun n F rest).run O (L ++ lg)).2, HalfRadiusAnswer ex) →
          ∃ y, ((isolateRun n F rest).run O (L ++ lg)).1 = some y) →
        (∃ e, ((isolateRun n F rest).run O (L ++ lg)).2 = L ++ e ∧
          e.length ≤ ((eqs :: rest).map (testBound n F)).sum) ∧
        (∀ y, ((isolateRun n F rest).run O (L ++ lg)).1 = some y → holds (ext y) F = true) ∧
        ((∃ eqs' ∈ eqs :: rest, Isolates n F eqs') →
          (∀ ex ∈ ((isolateRun n F rest).run O (L ++ lg)).2, HalfRadiusAnswer ex) →
          ∃ y, ((isolateRun n F rest).run O (L ++ lg)).1 = some y) := by
      intro hP
      obtain ⟨⟨e2, he2, hl2⟩, ho2, -⟩ := ih (L ++ lg)
      refine ⟨⟨lg ++ e2, by rw [he2, List.append_assoc], ?_⟩, ho2, hP⟩
      rw [List.length_append, List.map_cons, List.sum_cons]
      omega
    have hsub : ∀ ex ∈ lg, ex ∈ ((isolateRun n F rest).run O (L ++ lg)).2 := by
      intro ex hex
      obtain ⟨⟨e2, he2, -⟩, -, -⟩ := ih (L ++ lg)
      rw [he2]
      exact List.mem_append_left _ (List.mem_append_right _ hex)
    cases r with
    | none =>
      simp only
      refine hnext ?_
      intro hiso hlog
      rcases hiso with ⟨eqs', h', hi⟩
      rcases List.mem_cons.mp h' with he | h'
      · rw [he] at hi
        obtain ⟨x, hx, hsat, hu⟩ := hi
        have := hk (fun j => liftC n eqs x j.val) (compile_unique F eqs hn hF x hx hsat hu)
          (fun ex hex => hlog ex (hsub ex hex))
        simp at this
      · exact (ih (L ++ lg)).2.2 ⟨eqs', h', hi⟩ hlog
    | some z =>
      simp only
      by_cases hz : holds (ext (fun i : Fin n => ext z i.val)) F = true
      · rw [if_pos hz]
        refine ⟨⟨lg, rfl, ?_⟩, ?_, fun _ _ => ⟨_, rfl⟩⟩
        · rw [List.map_cons, List.sum_cons]
          omega
        · intro y hy
          simp only [Prog.run, Option.some.injEq] at hy
          rw [← hy]
          exact hz
      · rw [if_neg hz]
        refine hnext ?_
        intro hiso hlog
        rcases hiso with ⟨eqs', h', hi⟩
        rcases List.mem_cons.mp h' with he | h'
        · rw [he] at hi
          obtain ⟨x, hx, hsat, hu⟩ := hi
          have hzz := hk (fun j => liftC n eqs x j.val) (compile_unique F eqs hn hF x hx hsat hu)
            (fun ex hex => hlog ex (hsub ex hex))
          simp only [Option.some.injEq] at hzz
          exfalso
          apply hz
          have hxe : (fun i : Fin n => ext z i.val) = x := by
            funext i
            have hi := i.isLt
            rw [hzz, ext_of_lt _ (show i.val < n + eqs.length * (n + 1) by omega)]
            simp only [liftC_low eqs x i.isLt, ext_val]
          rw [hxe]
          exact hx
        · exact (ih (L ++ lg)).2.2 ⟨eqs', h', hi⟩ hlog

end B0003
