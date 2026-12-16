import B0001.Machine.Spec
import B0001.TM2.RegDSL

noncomputable section

namespace B0001.Univ

open Turing B0001.FragLib

theorem us_st_aux : UK.st ≠ UK.aux := by decide
theorem us_aux_st : UK.aux ≠ UK.st := by decide
theorem us_st_sk : UK.st ≠ UK.sk := by decide
theorem us_sk_st : UK.sk ≠ UK.st := by decide
theorem us_st_sv : UK.st ≠ UK.sv := by decide
theorem us_sv_st : UK.sv ≠ UK.st := by decide
theorem us_st_sflag : UK.st ≠ UK.sflag := by decide
theorem us_sflag_st : UK.sflag ≠ UK.st := by decide
theorem us_aux_sk : UK.aux ≠ UK.sk := by decide
theorem us_sk_aux : UK.sk ≠ UK.aux := by decide
theorem us_aux_sv : UK.aux ≠ UK.sv := by decide
theorem us_sv_aux : UK.sv ≠ UK.aux := by decide
theorem us_aux_sflag : UK.aux ≠ UK.sflag := by decide
theorem us_sflag_aux : UK.sflag ≠ UK.aux := by decide
theorem us_sk_sv : UK.sk ≠ UK.sv := by decide
theorem us_sv_sk : UK.sv ≠ UK.sk := by decide
theorem us_sk_sflag : UK.sk ≠ UK.sflag := by decide
theorem us_sflag_sk : UK.sflag ≠ UK.sk := by decide
theorem us_sv_sflag : UK.sv ≠ UK.sflag := by decide
theorem us_sflag_sv : UK.sflag ≠ UK.sv := by decide

attribute [local simp] us_st_aux us_aux_st us_st_sk us_sk_st us_st_sv us_sv_st us_st_sflag
  us_sflag_st us_aux_sk us_sk_aux us_aux_sv us_sv_aux us_aux_sflag us_sflag_aux us_sk_sv us_sv_sk
  us_sk_sflag us_sflag_sk us_sv_sflag us_sflag_sv

theorem us_ext {S₁ S₂ : ∀ k, List (BΓ UK k)} (h1 : S₁ UK.st = S₂ UK.st)
    (h2 : S₁ UK.aux = S₂ UK.aux) (h3 : S₁ UK.sk = S₂ UK.sk) (h4 : S₁ UK.sv = S₂ UK.sv)
    (h5 : S₁ UK.sflag = S₂ UK.sflag)
    (h6 : ∀ j, j ≠ UK.st → j ≠ UK.aux → j ≠ UK.sk → j ≠ UK.sv → j ≠ UK.sflag → S₁ j = S₂ j) :
    S₁ = S₂ := by grind

def us_segs (s : ℕ → List ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | a, n + 1 => encSeg (s a) ++ us_segs s (a + 1) n

theorem us_segs_zero (s : ℕ → List ℕ) (a : ℕ) : us_segs s a 0 = [] := rfl

theorem us_segs_succ (s : ℕ → List ℕ) (a n : ℕ) :
    us_segs s a (n + 1) = encSeg (s a) ++ us_segs s (a + 1) n := rfl

theorem us_segs_range' (s : ℕ → List ℕ) : ∀ (n a : ℕ),
    (List.range' a n).flatMap (fun j => encSeg (s j)) = us_segs s a n
  | 0, _ => rfl
  | n + 1, a => by
      rw [List.range'_succ, List.flatMap_cons, us_segs_range' s n (a + 1), us_segs_succ]

theorem us_encStore (s : ℕ → List ℕ) (m : ℕ) : encStore s m = us_segs s 0 m := by
  rw [encStore, List.range_eq_range', us_segs_range']

theorem us_segs_add (s : ℕ → List ℕ) : ∀ (n₁ a n₂ : ℕ),
    us_segs s a (n₁ + n₂) = us_segs s a n₁ ++ us_segs s (a + n₁) n₂
  | 0, a, n₂ => by simp [us_segs_zero]
  | n₁ + 1, a, n₂ => by
      rw [show n₁ + 1 + n₂ = (n₁ + n₂) + 1 by omega, us_segs_succ, us_segs_succ,
        us_segs_add s n₁ (a + 1) n₂, show a + 1 + n₁ = a + (n₁ + 1) by omega, List.append_assoc]

theorem us_segs_congr (s t : ℕ → List ℕ) : ∀ (n a : ℕ),
    (∀ j, a ≤ j → j < a + n → s j = t j) → us_segs s a n = us_segs t a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
      rw [us_segs_succ, us_segs_succ, h a le_rfl (by omega),
        us_segs_congr s t n (a + 1) (fun j h1 h2 => h j (by omega) (by omega))]

theorem us_segs_nil (s : ℕ → List ℕ) : ∀ (n a : ℕ), (∀ j, a ≤ j → s j = []) →
    us_segs s a n = List.replicate n false
  | 0, _, _ => rfl
  | n + 1, a, h => by
      rw [us_segs_succ, h a le_rfl, us_segs_nil s n (a + 1) (fun j hj => h j (by omega))]
      simp [encSeg, List.replicate_succ]

theorem us_segs_split (t : ℕ → List ℕ) (k n : ℕ) :
    us_segs t 0 (k + 1 + n) = us_segs t 0 k ++ (encSeg (t k) ++ us_segs t (k + 1) n) := by
  rw [show k + 1 + n = k + (n + 1) by omega, us_segs_add t k 0 (n + 1), Nat.zero_add,
    us_segs_succ]

theorem us_segs_len (s : ℕ → List ℕ) (m N : ℕ) (hz : ∀ j, m ≤ j → s j = []) (hN : m ≤ N) :
    (us_segs s 0 N).length = (us_segs s 0 m).length + (N - m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [us_segs_add s m 0 d, us_segs_nil s d (0 + m) (fun j hj => hz j (by omega))]
  simp

theorem us_segs_len_le (s : ℕ → List ℕ) (m N : ℕ) (hz : ∀ j, m ≤ j → s j = []) :
    (us_segs s 0 N).length ≤ (us_segs s 0 m).length + N := by
  rcases le_total m N with h | h
  · rw [us_segs_len s m N hz h]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [us_segs_add s N 0 d, List.length_append]
    omega

theorem us_segs_head (s : ℕ → List ℕ) (a n : ℕ) (hz : ∀ j, a + n ≤ j → s j = []) :
    ∃ r, us_segs s a n = (s a).flatMap encSym ++ r ∧ r.head?.getD false = false ∧
      r.tail = us_segs s (a + 1) (n - 1) := by
  cases n with
  | zero => exact ⟨[], by simp [us_segs_zero, hz a (by omega)], rfl, rfl⟩
  | succ n =>
      exact ⟨false :: us_segs s (a + 1) n, by simp [us_segs_succ, encSeg], rfl, by simp⟩

theorem us_top (s : ℕ → List ℕ) (m k : ℕ) (hz : ∀ j, m ≤ j → s j = []) :
    (us_segs s k (m - k) = [] ∧ s k = [] ∧ us_segs s (k + 1) (m - k - 1) = []) ∨
      us_segs s k (m - k) = encSeg (s k) ++ us_segs s (k + 1) (m - k - 1) := by
  rcases Nat.lt_or_ge k m with h | h
  · right
    obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
    rw [hd, us_segs_succ, Nat.add_sub_cancel]
  aesop

theorem us_encSym_len (s : ℕ) : (encSym s).length = s + 2 := by
  simp [encSym]

theorem us_encSeg_len (l : List ℕ) : (encSeg l).length = (l.flatMap encSym).length + 1 := by
  simp [encSeg]

theorem us_encSeg_cons_len (c : ℕ) (l : List ℕ) :
    (encSeg (c :: l)).length = (encSeg l).length + c + 2 := by
  simp only [encSeg, List.flatMap_cons, List.length_append, us_encSym_len,
    List.length_singleton]
  omega

theorem us_encSeg_app_ne (l : List ℕ) (r : List Bool) : encSeg l ++ r ≠ [] := by
  simp [encSeg]

abbrev us_symTest : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.st (fun _ o => o) (.push UK.aux (fun o => o.getD false)
    (.branch (fun o => o.getD false) (.goto fun _ => ()) (.load (fun _ => none) .halt)))

abbrev us_moveSym : Frag UK (Option Bool) := loop us_symTest (blk (.load (fun _ => none) .halt))

theorem us_symTest_t (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (r : List Bool)
    (h : S UK.st = true :: r) :
    TM2.stepAux us_symTest v S =
      ⟨some (), some true, Function.update (Function.update S UK.st r) UK.aux
        (true :: S UK.aux)⟩ := by simp_all

theorem us_symTest_f (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (r : List Bool)
    (h : S UK.st = false :: r) :
    TM2.stepAux us_symTest v S =
      ⟨none, none, Function.update (Function.update S UK.st r) UK.aux (false :: S UK.aux)⟩ := by
  simp_all

theorem us_moveSym_run : ∀ (n : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (r : List Bool), S UK.st = u n ++ false :: r →
    RunsLe us_moveSym v S none
      (Function.update (Function.update S UK.st r) UK.aux (false :: (u n ++ S UK.aux)))
      (2 * n + 1)
  | 0, v, S, r, h => by
      have e := us_symTest_f v S r (by simpa using h)
      refine ((RunsLe.exit e).stk ?_).mono (by omega)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
  | n + 1, v, S, r, h => by
      have e := us_symTest_t v S (u n ++ false :: r) (by simpa [List.replicate_succ] using h)
      have hb : TM2.stepAux (.load (fun _ => none) .halt : TM2.Stmt (BΓ UK) Unit (Option Bool))
          (some true) (Function.update (Function.update S UK.st (u n ++ false :: r)) UK.aux
            (true :: S UK.aux)) =
          ⟨none, none, Function.update (Function.update S UK.st (u n ++ false :: r)) UK.aux
            (true :: S UK.aux)⟩ := rfl
      have ih := us_moveSym_run n none
        (Function.update (Function.update S UK.st (u n ++ false :: r)) UK.aux (true :: S UK.aux))
        r (by simp)
      refine ((RunsLe.iter e (RunsLe.blk hb) ih).stk ?_).mono (by omega)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [List.replicate_succ']

abbrev us_peekTest : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .peek UK.st (fun _ o => o) (.branch (fun o => o.getD false) (.goto fun _ => ())
    (.load (fun _ => none) .halt))

abbrev us_moveSyms : Frag UK (Option Bool) := loop us_peekTest us_moveSym

theorem us_moveSyms_run : ∀ (l : List ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (r : List Bool), S UK.st = l.flatMap encSym ++ r → r.head?.getD false = false →
    RunsLe us_moveSyms v S none
      (Function.update (Function.update S UK.st r) UK.aux
        ((l.flatMap encSym).reverse ++ S UK.aux))
      (2 * (l.flatMap encSym).length + 1)
  | [], v, S, r, h, hr => by
      have h' : S UK.st = r := by simpa using h
      have e : TM2.stepAux us_peekTest v S = ⟨none, none, S⟩ := by simp_all
      refine ((RunsLe.exit e).stk ?_).mono (by simp)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [h']
  | s :: l, v, S, r, h, hr => by
      have h' : S UK.st = u (s + 1) ++ false :: (l.flatMap encSym ++ r) := by
        rw [h]; simp [encSym]
      have e : TM2.stepAux us_peekTest v S = ⟨some (), some true, S⟩ := by aesop
      have hb := us_moveSym_run (s + 1) (some true) S (l.flatMap encSym ++ r) h'
      have ih := us_moveSyms_run l none
        (Function.update (Function.update S UK.st (l.flatMap encSym ++ r)) UK.aux
          (false :: (u (s + 1) ++ S UK.aux))) r (by simp) hr
      refine ((RunsLe.iter e hb ih).stk ?_).mono ?_
      · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [encSym]
      · simp only [List.flatMap_cons, List.length_append, us_encSym_len]; omega

abbrev us_closeStmt : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.st (fun _ _ => none) (.push UK.aux (fun _ => false) .halt)

abbrev us_moveSeg : Frag UK (Option Bool) := seq us_moveSyms (blk us_closeStmt)

theorem us_close_run (v : Option Bool) (S : ∀ k, List (BΓ UK k)) :
    TM2.stepAux us_closeStmt v S = ⟨none, none, Function.update
      (Function.update S UK.st (S UK.st).tail) UK.aux (false :: S UK.aux)⟩ := by rfl

theorem us_moveSeg_run (l : List ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (r : List Bool) (h : S UK.st = l.flatMap encSym ++ r) (hr : r.head?.getD false = false) :
    RunsLe us_moveSeg v S none
      (Function.update (Function.update S UK.st r.tail) UK.aux ((encSeg l).reverse ++ S UK.aux))
      (2 * (encSeg l).length) := by
  have h1 := us_moveSyms_run l v S r h hr
  have h2 := RunsLe.blk (us_close_run none (Function.update (Function.update S UK.st r) UK.aux
    ((l.flatMap encSym).reverse ++ S UK.aux)))
  refine ((h1.seq h2).stk ?_).mono ?_
  · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [encSeg]
  · rw [us_encSeg_len]; omega

abbrev us_seek : Frag UK (Option Bool) := loop (popTest UK.sk) us_moveSeg

theorem us_seek_run (s : ℕ → List ℕ) : ∀ (k a n : ℕ) (v : Option Bool)
    (S : ∀ k, List (BΓ UK k)), S UK.st = us_segs s a n → (∀ j, a + n ≤ j → s j = []) →
    S UK.sk = u k →
    RunsLe us_seek v S none
      (Function.update (Function.update (Function.update S UK.sk []) UK.st
        (us_segs s (a + k) (n - k))) UK.aux ((us_segs s a k).reverse ++ S UK.aux))
      (2 * (us_segs s a k).length + k + 1)
  | 0, a, n, v, S, hst, _, hsk => by
      refine ((RunsLe.exit (popTest_none UK.sk v S (by simpa using hsk))).stk ?_).mono
        (by omega)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [hst, hsk, us_segs_zero]
  | k + 1, a, n, v, S, hst, hz, hsk => by
      obtain ⟨r, hr, hrh, hrt⟩ := us_segs_head s a n hz
      have e := popTest_some UK.sk v S true (u k) (by simpa [List.replicate_succ] using hsk)
      have hb := us_moveSeg_run (s a) (some true) (Function.update S UK.sk (u k)) r
        (by simp [hst, hr]) hrh
      have ih := us_seek_run s k (a + 1) (n - 1) none
        (Function.update (Function.update (Function.update S UK.sk (u k)) UK.st r.tail) UK.aux
          ((encSeg (s a)).reverse ++ Function.update S UK.sk (u k) UK.aux))
        (by simp [hrt]) (fun j hj => hz j (by omega)) (by simp)
      refine ((RunsLe.iter e hb ih).stk ?_).mono ?_
      · rw [show a + (k + 1) = a + 1 + k by omega, show n - (k + 1) = n - 1 - k by omega,
          us_segs_succ]
        refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [List.append_assoc]
      · rw [us_segs_succ, List.length_append]; omega

theorem us_seek0 (s : ℕ → List ℕ) (m k : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (hst : S UK.st = us_segs s 0 m) (hz : ∀ j, m ≤ j → s j = []) (hsk : S UK.sk = u k) :
    RunsLe us_seek v S none
      (Function.update (Function.update (Function.update S UK.sk []) UK.st
        (us_segs s k (m - k))) UK.aux ((us_segs s 0 k).reverse ++ S UK.aux))
      (2 * (us_segs s 0 k).length + k + 1) := by
  have h := us_seek_run s k 0 m v S hst (fun j hj => hz j (by omega)) hsk
  rwa [Nat.zero_add] at h

abbrev us_headStmt : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .peek UK.st (fun _ o => o) (.branch (fun o => o.isNone)
    (.push UK.st (fun _ => false) (.push UK.st (fun _ => false) (.push UK.st (fun _ => true)
      (.load (fun _ => none) .halt))))
    (.push UK.st (fun _ => false) (.push UK.st (fun _ => true) (.load (fun _ => none) .halt))))

theorem us_head_nil (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (h : S UK.st = []) :
    TM2.stepAux us_headStmt v S =
      ⟨none, none, Function.update S UK.st [true, false, false]⟩ := by simp_all

theorem us_head_ne (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (h : S UK.st ≠ []) :
    TM2.stepAux us_headStmt v S =
      ⟨none, none, Function.update S UK.st (true :: false :: S UK.st)⟩ := by
  obtain ⟨b, r, hbr⟩ := List.exists_cons_of_ne_nil h
  simp [TM2.stepAux, hbr]

theorem us_head_run (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (s : ℕ → List ℕ) (m k : ℕ)
    (hz : ∀ j, m ≤ j → s j = []) (h : S UK.st = us_segs s k (m - k)) :
    TM2.stepAux us_headStmt v S = ⟨none, none, Function.update S UK.st
      (true :: false :: (encSeg (s k) ++ us_segs s (k + 1) (m - k - 1)))⟩ := by
  rcases us_top s m k hz with ⟨h1, h2, h3⟩ | h1
  · aesop
  · rw [us_head_ne v S (by rw [h, h1]; exact us_encSeg_app_ne _ _), h, h1]

def us_push : Frag UK (Option Bool) :=
  seq us_seek (seq (blk us_headStmt) (seq (mv UK.sv UK.st) (mvBits UK.aux UK.st)))

theorem us_push_run (S : ∀ k, List (BΓ UK k)) (s : ℕ → List ℕ) (m k c : ℕ)
    (hst : S UK.st = us_segs s 0 m) (hz : ∀ j, m ≤ j → s j = []) (haux : S UK.aux = [])
    (hsk : S UK.sk = u k) (hsv : S UK.sv = u c) :
    RunsLe us_push none S none
      (Function.update (Function.update (Function.update S UK.sk []) UK.sv []) UK.st
        (us_segs s 0 k ++ (encSeg (c :: s k) ++ us_segs s (k + 1) (m - k - 1))))
      (4 * (us_segs s 0 k).length + k + 2 * c + 4) := by
  have h1 := us_seek0 s m k none S hst hz hsk
  refine ((h1.seq ((RunsLe.blk (us_head_run none _ s m k hz ?_)).seq
    ((runs_mv us_sv_st c none _ ?_).seq
      (runs_mvBits us_aux_st (us_segs s 0 k).reverse none _ ?_)))).stk ?_).mono ?_
  · simp
  · simp [hsv]
  · simp [haux]
  · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [encSeg, encSym, List.replicate_succ', haux]
  · simp only [List.length_reverse]; omega

abbrev us_peekB : Frag UK (Option Bool) :=
  blk (.peek UK.st (fun _ o => some (o.getD false)) .halt)

abbrev us_onesTest : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.st (fun _ o => o) (.branch (fun o => o.getD false) (.goto fun _ => ())
    (.load (fun _ => none) .halt))

abbrev us_popOnes : Frag UK (Option Bool) := loop us_onesTest (blk (push1 UK.sv))

abbrev us_popNo : Frag UK (Option Bool) :=
  blk (.push UK.sflag (fun _ => false) (.load (fun _ => none) .halt))

abbrev us_dropStmt : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.st (fun _ _ => none) (.push UK.sflag (fun _ => true) .halt)

abbrev us_popYes : Frag UK (Option Bool) := seq (blk us_dropStmt) us_popOnes

def us_pop : Frag UK (Option Bool) :=
  seq us_seek (seq us_peekB (seq (br us_popNo us_popYes) (mvBits UK.aux UK.st)))

theorem us_peekB_run (v : Option Bool) (S : ∀ k, List (BΓ UK k)) (b : Bool)
    (h : (S UK.st).head?.getD false = b) : RunsLe us_peekB v S (some b) S 1 := by
  subst h; exact RunsLe.blk rfl

theorem us_popOnes_run : ∀ (n : ℕ) (v : Option Bool) (S : ∀ k, List (BΓ UK k))
    (r : List Bool), S UK.st = u n ++ false :: r →
    RunsLe us_popOnes v S none
      (Function.update (Function.update S UK.st r) UK.sv (u n ++ S UK.sv)) (2 * n + 1)
  | 0, v, S, r, h => by
      have h' : S UK.st = false :: r := by simpa using h
      have e : TM2.stepAux us_onesTest v S = ⟨none, none, Function.update S UK.st r⟩ := by simp_all
      refine ((RunsLe.exit e).stk ?_).mono (by omega)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
  | n + 1, v, S, r, h => by
      have h' : S UK.st = true :: (u n ++ false :: r) := by simpa [List.replicate_succ] using h
      have e : TM2.stepAux us_onesTest v S =
          ⟨some (), some true, Function.update S UK.st (u n ++ false :: r)⟩ := by aesop
      have hb := stepAux_push1 UK.sv (some true) (Function.update S UK.st (u n ++ false :: r))
      have ih := us_popOnes_run n none
        (Function.update (Function.update S UK.st (u n ++ false :: r)) UK.sv
          (true :: Function.update S UK.st (u n ++ false :: r) UK.sv)) r (by simp)
      refine ((RunsLe.iter e (RunsLe.blk hb) ih).stk ?_).mono (by omega)
      refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [List.replicate_succ']

theorem us_drop_run (v : Option Bool) (S : ∀ k, List (BΓ UK k)) :
    TM2.stepAux us_dropStmt v S = ⟨none, none, Function.update
      (Function.update S UK.st (S UK.st).tail) UK.sflag (true :: S UK.sflag)⟩ := by rfl

theorem us_no_run (v : Option Bool) (S : ∀ k, List (BΓ UK k)) :
    TM2.stepAux (.push UK.sflag (fun _ => false) (.load (fun _ => none) .halt) :
      TM2.Stmt (BΓ UK) Unit (Option Bool)) v S =
      ⟨none, none, Function.update S UK.sflag (false :: S UK.sflag)⟩ := rfl

theorem us_pop_cons_run (S : ∀ k, List (BΓ UK k)) (s : ℕ → List ℕ) (m k s0 : ℕ)
    (rest : List ℕ) (hst : S UK.st = us_segs s 0 m) (hz : ∀ j, m ≤ j → s j = [])
    (haux : S UK.aux = []) (hsk : S UK.sk = u k) (hsv : S UK.sv = []) (hfl : S UK.sflag = [])
    (hk : s k = s0 :: rest) :
    RunsLe us_pop none S none
      (Function.update (Function.update (Function.update (Function.update S UK.sk [])
        UK.sv (u s0)) UK.sflag [true]) UK.st
        (us_segs s 0 k ++ (encSeg rest ++ us_segs s (k + 1) (m - k - 1))))
      (4 * (us_segs s 0 k).length + k + 2 * s0 + 6) := by
  have hT : us_segs s k (m - k) =
      true :: (u s0 ++ false :: (encSeg rest ++ us_segs s (k + 1) (m - k - 1))) := by
    rcases us_top s m k hz with ⟨_, h2, _⟩ | h2
    · rw [hk] at h2; exact absurd h2 (List.cons_ne_nil _ _)
    · rw [h2, hk]
      simp [encSeg, encSym, List.replicate_succ]
  have h1 := us_seek0 s m k none S hst hz hsk
  refine ((h1.seq ((us_peekB_run none _ true ?_).seq
    ((RunsLe.brT (F₀ := us_popNo) ((RunsLe.blk (us_drop_run (some true) _)).seq
      (us_popOnes_run s0 none _ (encSeg rest ++ us_segs s (k + 1) (m - k - 1)) ?_))).seq
      (runs_mvBits us_aux_st (us_segs s 0 k).reverse none _ ?_)))).stk ?_).mono ?_
  · simp [hT]
  · simp [hT]
  · simp [haux]
  · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [hsv, hfl, haux]
  · simp only [List.length_reverse]; omega

theorem us_pop_nil_run (S : ∀ k, List (BΓ UK k)) (s : ℕ → List ℕ) (m k : ℕ)
    (hst : S UK.st = us_segs s 0 m) (hz : ∀ j, m ≤ j → s j = [])
    (haux : S UK.aux = []) (hsk : S UK.sk = u k) (hfl : S UK.sflag = []) (hk : s k = []) :
    RunsLe us_pop none S none
      (Function.update (Function.update (Function.update S UK.sk []) UK.sflag [false]) UK.st
        (us_segs s 0 k ++ us_segs s k (m - k)))
      (4 * (us_segs s 0 k).length + k + 5) := by
  have hT : (us_segs s k (m - k)).head?.getD false = false := by
    rcases us_top s m k hz with ⟨h2, _, _⟩ | h2
    all_goals aesop
  have h1 := us_seek0 s m k none S hst hz hsk
  refine ((h1.seq ((us_peekB_run none _ false ?_).seq
    ((RunsLe.brF (F₁ := us_popYes) (RunsLe.blk (us_no_run (some false) _))).seq
      (runs_mvBits us_aux_st (us_segs s 0 k).reverse none _ ?_)))).stk ?_).mono ?_
  · simpa using hT
  · simp [haux]
  · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [hfl, haux]
  · simp only [List.length_reverse]; omega

theorem us_rep_upd (s : ℕ → List ℕ) (m k : ℕ) (l : List ℕ) (hz : ∀ j, m ≤ j → s j = []) :
    StoreRep (Function.update s k l)
      (us_segs s 0 k ++ (encSeg l ++ us_segs s (k + 1) (m - k - 1))) := by
  refine ⟨k + 1 + (m - k - 1), fun j hj => ?_, ?_⟩
  · grind
  · rw [us_encStore, us_segs_split, Function.update_self,
      us_segs_congr (Function.update s k l) s k 0
        (fun j _ h2 => Function.update_of_ne (show j ≠ k by omega) _ _),
      us_segs_congr (Function.update s k l) s (m - k - 1) (k + 1)
        (fun j h1 _ => Function.update_of_ne (show j ≠ k by omega) _ _)]

theorem us_rep_same (s : ℕ → List ℕ) (m k : ℕ) (hz : ∀ j, m ≤ j → s j = []) :
    StoreRep s (us_segs s 0 k ++ us_segs s k (m - k)) := by
  refine ⟨k + (m - k), fun j hj => hz j (by omega), ?_⟩
  rw [us_encStore, us_segs_add s k 0 (m - k), Nat.zero_add]

def store : Store where
  push := us_push
  pop := us_pop
  a := 8
  d := 1
  push_spec := by
    intro S s k c hrep haux hsk hsv _
    obtain ⟨m, hz, hw⟩ := hrep
    rw [us_encStore] at hw
    have hP := us_segs_len_le s m k hz
    refine ⟨us_segs s 0 k ++ (encSeg (c :: s k) ++ us_segs s (k + 1) (m - k - 1)),
      us_rep_upd s m k (c :: s k) hz, ?_, ?_⟩
    · have e1 := us_segs_split s k (m - k - 1)
      have e2 := us_segs_len s m (k + 1 + (m - k - 1)) hz (by omega)
      have e3 := us_encSeg_cons_len c (s k)
      grind
    · refine ((us_push_run S s m k c hw hz haux hsk hsv).stk ?_).mono ?_
      all_goals grind
  pop_spec := by
    intro S s k hrep haux hsk hsv hfl _
    obtain ⟨m, hz, hw⟩ := hrep
    rw [us_encStore] at hw
    have hP := us_segs_len_le s m k hz
    cases hk : s k with
    | nil =>
      refine ⟨us_segs s 0 k ++ us_segs s k (m - k), ?_, ?_, ?_⟩
      · have e : Function.update s k ([] : List ℕ).tail = s := by simp_all
        rw [e]
        exact us_rep_same s m k hz
      · have e1 := us_segs_add s k 0 (m - k)
        grind
      · refine ((us_pop_nil_run S s m k hw hz haux hsk hfl hk).stk ?_).mono ?_
        · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual [hsv]
        · rw [hw, pow_one]; omega
    | cons s0 rest =>
      have hkm : k < m := by grind
      have e1 := us_segs_split s k (m - k - 1)
      have e2 := us_segs_len s m (k + 1 + (m - k - 1)) hz (by omega)
      have e3 := us_encSeg_cons_len s0 rest
      rw [e1, hk] at e2
      simp only [List.length_append] at e2
      refine ⟨us_segs s 0 k ++ (encSeg rest ++ us_segs s (k + 1) (m - k - 1)),
        us_rep_upd s m k rest hz, ?_, ?_⟩
      · grind
      · refine ((us_pop_cons_run S s m k s0 rest hw hz haux hsk hsv hfl hk).stk ?_).mono ?_
        · refine us_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp +contextual
        · rw [hw, pow_one]; omega

end B0001.Univ
