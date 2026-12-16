import B0001.Machine.Spec
import B0001.TM2.RegDSL
import B0001.Search.Ctl

noncomputable section

namespace B0001.Univ

open Turing B0001.FragLib

def ls_np {K Λ σ : Type} : TM2.Stmt (BΓ K) Λ σ → ℕ
  | .push _ _ q => ls_np q + 1
  | .peek _ _ q => ls_np q
  | .pop _ _ q => ls_np q
  | .load _ q => ls_np q
  | .branch _ q₁ q₂ => max (ls_np q₁) (ls_np q₂)
  | .goto _ => 0
  | .halt => 0

def ls_mp {K σ : Type} (F : Frag K σ) : ℕ := Finset.univ.sup fun l => ls_np (F.code l)

theorem ls_np_stepAux {K Λ σ : Type} [DecidableEq K] :
    ∀ (q : TM2.Stmt (BΓ K) Λ σ) (v : σ) (S : ∀ k, List (BΓ K k)) (j : K),
      ((TM2.stepAux q v S).stk j).length ≤ (S j).length + ls_np q
  | .push k f q, v, S, j => by
      have ih := ls_np_stepAux q v (Function.update S k (f v :: S k)) j
      have h : (Function.update S k (f v :: S k) j).length ≤ (S j).length + 1 := by grind
      simp only [TM2.stepAux, ls_np]
      omega
  | .peek k f q, v, S, j => by
      simp only [TM2.stepAux, ls_np]; exact ls_np_stepAux q _ S j
  | .pop k f q, v, S, j => by
      have ih := ls_np_stepAux q (f v (S k).head?) (Function.update S k (S k).tail) j
      have h : (Function.update S k (S k).tail j).length ≤ (S j).length := by grind
      simp only [TM2.stepAux, ls_np]
      omega
  | .load f q, v, S, j => by
      simp only [TM2.stepAux, ls_np]; exact ls_np_stepAux q _ S j
  | .branch f q₁ q₂, v, S, j => by
      have h1 := ls_np_stepAux q₁ v S j
      have h2 := ls_np_stepAux q₂ v S j
      have m1 := le_max_left (ls_np q₁) (ls_np q₂)
      have m2 := le_max_right (ls_np q₁) (ls_np q₂)
      simp only [TM2.stepAux, ls_np]
      grind
  | .goto f, v, S, j => by simp [TM2.stepAux, ls_np]
  | .halt, v, S, j => by simp [TM2.stepAux, ls_np]

theorem ls_iter_len {K σ : Type} [DecidableEq K] (F : Frag K σ) :
    ∀ (t : ℕ) (c c' : TM2.Cfg (BΓ K) F.L σ),
      (flip bind (TM2.step F.code))^[t] (some c) = some c' →
        ∀ j, (c'.stk j).length ≤ (c.stk j).length + t * ls_mp F
  | 0, c, c', h, j => by simp_all
  | t + 1, c, c', h, j => by
      rw [Function.iterate_succ_apply'] at h
      cases hr : (flip bind (TM2.step F.code))^[t] (some c) with
      | none => rw [hr] at h; simp [flip] at h
      | some c'' =>
          rw [hr] at h
          have ih := ls_iter_len F t c c'' hr j
          obtain ⟨l, v, S⟩ := c''
          cases l with
          | none => simp [flip, TM2.step] at h
          | some l =>
              have h' : TM2.stepAux (F.code l) v S = c' := by simpa [flip, TM2.step] using h
              subst h'
              have hs := ls_np_stepAux (F.code l) v S j
              have hm : ls_np (F.code l) ≤ ls_mp F :=
                Finset.le_sup (f := fun l => ls_np (F.code l)) (Finset.mem_univ l)
              grind

theorem ls_runs_len {K σ : Type} [DecidableEq K] {F : Frag K σ} {v v' : σ}
    {S S' : ∀ k, List (BΓ K k)} {t : ℕ} (h : Runs F v S v' S' t) (j : K) :
    (S' j).length ≤ (S j).length + t * ls_mp F :=
  ls_iter_len F t _ _ h j

theorem ls_iter_none {K σ L : Type} [DecidableEq K] (M : L → TM2.Stmt (BΓ K) L σ) :
    ∀ n, (flip bind (TM2.step M))^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact ls_iter_none M n

theorem ls_iter_halt {K σ L : Type} [DecidableEq K] (M : L → TM2.Stmt (BΓ K) L σ) (v : σ)
    (S : ∀ k, List (BΓ K k)) (n : ℕ) :
    (flip bind (TM2.step M))^[n + 1] (some ⟨none, v, S⟩) = none := by
  rw [Function.iterate_succ_apply]; exact ls_iter_none M n

theorem ls_iter_le {K σ L : Type} [DecidableEq K] {M : L → TM2.Stmt (BΓ K) L σ}
    {c c₂ : TM2.Cfg (BΓ K) L σ} {a b : ℕ} {v : σ} {S : ∀ k, List (BΓ K k)}
    (h₁ : (flip bind (TM2.step M))^[a] (some c) = some ⟨none, v, S⟩)
    (h₂ : (flip bind (TM2.step M))^[b] (some c) = some c₂) : b ≤ a := by
  by_contra hlt
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 + a := ⟨b - a - 1, by omega⟩
  rw [Function.iterate_add_apply, h₁, ls_iter_halt] at h₂
  exact absurd h₂ (by simp)

theorem ls_brN {K : Type} [DecidableEq K] {F₀ F₁ : Frag K (Option Bool)}
    {S S' : ∀ k, List (BΓ K k)} {v' : Option Bool} {B : ℕ}
    (h : RunsLe F₀ none S v' S' B) : RunsLe (br F₀ F₁) none S v' S' (B + 1) := by
  obtain ⟨t, ht, hr⟩ := h
  refine ⟨t + 1, by omega, ?_⟩
  unfold Runs at *
  rw [Function.iterate_succ_apply]
  have e1 : flip bind (TM2.step (br F₀ F₁).code) (some ⟨some (br F₀ F₁).start, none, S⟩) =
      some (embCfg (fun l => (Sum.inr (Sum.inl l) : (br F₀ F₁).L)) ⟨some F₀.start, none, S⟩) :=
    rfl
  rw [e1, iter_emb (F := F₀) (fun l => (Sum.inr (Sum.inl l) : (br F₀ F₁).L)) (br F₀ F₁).code
    (fun _ => rfl) t, hr]
  rfl

theorem ls_loop_step {K σ : Type} [DecidableEq K] {test : TM2.Stmt (BΓ K) Unit σ}
    {body : Frag K σ} {v w v₁ : σ} {S U S₁ : ∀ k, List (BΓ K k)} {t : ℕ}
    (h : TM2.stepAux test v S = ⟨some (), w, U⟩) (hb : Runs body w U v₁ S₁ t) :
    (flip bind (TM2.step (loop test body).code))^[t + 1]
        (some ⟨some (loop test body).start, v, S⟩) =
      some ⟨some (loop test body).start, v₁, S₁⟩ := by
  rw [Function.iterate_add_apply]
  have e0 : (flip bind (TM2.step (loop test body).code))^[1]
      (some ⟨some (loop test body).start, v, S⟩) =
        some (liftB test body ⟨some body.start, w, U⟩) := by
    show some (TM2.stepAux (relab _ _ test) v S) = _
    rw [stepAux_relab, h]; rfl
  rw [e0, iter_liftB test body t _ _ hb]
  rfl

theorem ls_ulist_cons (n : ℕ) (l : List ℕ) : ulist (n :: l) = wNum n ++ ulist l := by rfl

theorem ls_ulist_append (l₁ l₂ : List ℕ) : ulist (l₁ ++ l₂) = ulist l₁ ++ ulist l₂ := by
  simp [ulist]

theorem ls_ulist_len : ∀ l : List ℕ, (ulist l).length = l.sum + l.length
  | [] => by simp [ulist]
  | n :: l => by
      rw [ls_ulist_cons, List.length_append, ls_ulist_len l]
      simp only [wNum, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, List.sum_cons]
      omega

theorem ls_len_le_ulist (l : List ℕ) : l.length ≤ (ulist l).length := by
  rw [ls_ulist_len]; omega

theorem ls_wNum_rev (n : ℕ) : (false :: u n).reverse = wNum n := by aesop

theorem ls_ulist_bits_len (x : List Bool) :
    x.length ≤ (ulist (x.map bitCode)).length ∧ (ulist (x.map bitCode)).length ≤ 2 * x.length := by
  induction x with
  | nil => simp [ulist]
  | cons b x ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hb : (wNum (bitCode b)).length ≤ 2 ∧ 1 ≤ (wNum (bitCode b)).length := by
        cases b <;> simp [wNum, bitCode]
      obtain ⟨hb1, hb2⟩ := hb
      rw [List.map_cons, ls_ulist_cons, List.length_append, List.length_cons]
      omega

theorem ls_ulist_out_len (y : List Bool) :
    (ulist (y.map fun b => 2 + bitCode b)).length ≤ 4 * y.length := by
  induction y with
  | nil => simp [ulist]
  | cons b y ih =>
      have hb : (wNum (2 + bitCode b)).length ≤ 4 := by cases b <;> simp [wNum, bitCode]
      rw [List.map_cons, ls_ulist_cons, List.length_append, List.length_cons]
      omega

section Frags

variable {K : Type} [DecidableEq K]

abbrev ls_codeB (o k : K) (g : Bool → ℕ) (b : Bool) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .push k (fun _ => b) (pushBits o (false :: u (g b)))

abbrev ls_encK (a o k : K) (g : Bool → ℕ) : Frag K (Option Bool) :=
  loop (popTest a) (br (blk (ls_codeB o k g false)) (blk (ls_codeB o k g true)))

theorem ls_stepAux_codeB {o k : K} (hok : o ≠ k) (g : Bool → ℕ) (b : Bool) (v : Option Bool)
    (S : ∀ j, List (BΓ K j)) :
    TM2.stepAux (ls_codeB o k g b) v S =
      ⟨none, none, Function.update (Function.update S k (b :: S k)) o (wNum (g b) ++ S o)⟩ := by
  simp only [TM2.stepAux]
  rw [stepAux_pushBits, Function.update_of_ne hok, ls_wNum_rev]

theorem ls_runs_encK {a o k : K} (hao : a ≠ o) (hak : a ≠ k) (hok : o ≠ k) (g : Bool → ℕ) :
    ∀ (l : List Bool) (v : Option Bool) (S : ∀ j, List (BΓ K j)), S a = l →
    RunsLe (ls_encK a o k g) v S none
      (Function.update (Function.update (Function.update S a []) o
        (ulist (l.reverse.map g) ++ S o)) k (l.reverse ++ S k))
      (3 * l.length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none a v S h)).stk ?_
      funext j
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all [ulist]
  | b :: l, v, S, h => by
      have h1 := popTest_some a v S b l h
      have hb : RunsLe (br (blk (ls_codeB o k g false)) (blk (ls_codeB o k g true))) (some b)
          (Function.update S a l) none
          (Function.update (Function.update (Function.update S a l) k (b :: S k)) o
            (wNum (g b) ++ S o)) 2 := by
        have e := ls_stepAux_codeB hok g b (some b) (Function.update S a l)
        rw [Function.update_of_ne (Ne.symm hak), Function.update_of_ne (Ne.symm hao)] at e
        cases b
        · exact RunsLe.brF (RunsLe.blk e)
        · exact RunsLe.brT (RunsLe.blk e)
      have ih := ls_runs_encK hao hak hok g l none
        (Function.update (Function.update (Function.update S a l) k (b :: S k)) o
          (wNum (g b) ++ S o))
        (by rw [Function.update_of_ne hao, Function.update_of_ne hak, Function.update_self])
      refine ((RunsLe.iter h1 hb ih).stk ?_).mono (by simp only [List.length_cons]; omega)
      funext j
      simp only [upd_apply']
      split_ifs <;> subst_vars <;>
        simp_all [List.reverse_cons, List.map_append, ulist]

abbrev ls_skipN (a : K) : Frag K (Option Bool) :=
  loop (Search.SC.onesTest a) (blk (.load (fun _ => none) .halt))

theorem ls_runs_skipN (a : K) : ∀ (m : ℕ) (r : List Bool) (v : Option Bool)
    (S : ∀ j, List (BΓ K j)), S a = u m ++ false :: r →
    RunsLe (ls_skipN a) v S none (Function.update S a r) (2 * m + 1)
  | 0, r, v, S, h => by
      have e : TM2.stepAux (Search.SC.onesTest a) v S = ⟨none, none, Function.update S a r⟩ := by
        simp_all
      exact RunsLe.exit e
  | m + 1, r, v, S, h => by
      have e : TM2.stepAux (Search.SC.onesTest a) v S =
          ⟨some (), some true, Function.update S a (u m ++ false :: r)⟩ := by aesop
      have hb : TM2.stepAux (.load (fun _ => none) .halt : TM2.Stmt (BΓ K) Unit (Option Bool))
          (some true) (Function.update S a (u m ++ false :: r)) =
          ⟨none, none, Function.update S a (u m ++ false :: r)⟩ := rfl
      have ih := ls_runs_skipN a m r none (Function.update S a (u m ++ false :: r)) (by simp)
      refine ((RunsLe.iter e (RunsLe.blk hb) ih).stk ?_).mono (by omega)
      rw [Function.update_idem]

abbrev ls_dec (a y : K) : Frag K (Option Bool) :=
  loop (popTest a) (br (blk (.push y (fun _ => false) (.load (fun _ => none) .halt)))
    (seq (ls_skipN a) (blk (.push y (fun _ => true) (.load (fun _ => none) .halt)))))

theorem ls_runs_dec {a y : K} (hay : a ≠ y) : ∀ (o : List ℕ) (v : Option Bool)
    (S : ∀ j, List (BΓ K j)), S a = ulist o →
    RunsLe (ls_dec a y) v S none
      (Function.update (Function.update S a []) y ((decodeBits o).reverse ++ S y))
      (3 * (ulist o).length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none a v S h)).stk ?_
      funext j
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all [decodeBits, ulist]
  | 0 :: o, v, S, h => by
      have h1 := popTest_some a v S false (ulist o) (by rw [h, ls_ulist_cons]; rfl)
      have hb : RunsLe (br (blk (.push y (fun _ => false) (.load (fun _ => none) .halt)))
          (seq (ls_skipN a) (blk (.push y (fun _ => true) (.load (fun _ => none) .halt)))))
          (some false) (Function.update S a (ulist o)) none
          (Function.update (Function.update S a (ulist o)) y (false :: S y)) 2 := by
        refine RunsLe.brF (RunsLe.blk ?_)
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hay)]
      have ih := ls_runs_dec hay o none
        (Function.update (Function.update S a (ulist o)) y (false :: S y))
        (by rw [Function.update_of_ne hay, Function.update_self])
      refine ((RunsLe.iter h1 hb ih).stk ?_).mono ?_
      · funext j
        simp only [upd_apply']
        split_ifs <;> subst_vars <;> simp_all [decodeBits]
      rfl
  | (m + 1) :: o, v, S, h => by
      have h1 := popTest_some a v S true (u m ++ false :: ulist o)
        (by rw [h, ls_ulist_cons]; simp [wNum, List.replicate_succ])
      have hs := ls_runs_skipN a m (ulist o) (some true)
        (Function.update S a (u m ++ false :: ulist o)) (by simp)
      rw [Function.update_idem] at hs
      have hp : RunsLe (blk (.push y (fun _ => true) (.load (fun _ => none) .halt)) :
          Frag K (Option Bool)) none (Function.update S a (ulist o)) none
          (Function.update (Function.update S a (ulist o)) y (true :: S y)) 1 := by
        refine RunsLe.blk ?_
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hay)]
      have hb : RunsLe (br (blk (.push y (fun _ => false) (.load (fun _ => none) .halt)))
          (seq (ls_skipN a) (blk (.push y (fun _ => true) (.load (fun _ => none) .halt)))))
          (some true) (Function.update S a (u m ++ false :: ulist o)) none
          (Function.update (Function.update S a (ulist o)) y (true :: S y)) (2 * m + 1 + 1 + 1) :=
        RunsLe.brT (hs.seq hp)
      have ih := ls_runs_dec hay o none
        (Function.update (Function.update S a (ulist o)) y (true :: S y))
        (by rw [Function.update_of_ne hay, Function.update_self])
      refine ((RunsLe.iter h1 hb ih).stk ?_).mono ?_
      · funext j
        simp only [upd_apply']
        split_ifs <;> subst_vars <;> simp_all [decodeBits]
      · have hw : (wNum (m + 1)).length = m + 2 := by simp [wNum]
        rw [ls_ulist_cons, List.length_append]; omega

abbrev ls_carryT (w : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop w (fun _ o => o) (.branch (fun s => s.getD false) (.goto fun _ => ()) .halt)

abbrev ls_succW (w t : K) : Frag K (Option Bool) :=
  seq (loop (ls_carryT w) (blk (.push t (fun _ => false) (.load (fun _ => none) .halt))))
    (seq (blk (.push w (fun s => s.isSome) (.load (fun _ => none) .halt))) (mvBits t w))

theorem ls_runs_carry {w t : K} (hwt : w ≠ t) : ∀ (m : ℕ) (rest : List Bool) (v : Option Bool)
    (S : ∀ j, List (BΓ K j)), S w = u m ++ rest → rest.head? ≠ some true →
    RunsLe (loop (ls_carryT w) (blk (.push t (fun _ => false) (.load (fun _ => none) .halt))))
      v S rest.head?
      (Function.update (Function.update S w rest.tail) t (List.replicate m false ++ S t))
      (2 * m + 1)
  | 0, rest, v, S, h, hr => by
      have e : TM2.stepAux (ls_carryT w) v S =
          ⟨none, rest.head?, Function.update S w rest.tail⟩ := by
        cases rest with
        | nil => simp [TM2.stepAux, h]
        | cons b r =>
            simp_all
      refine (RunsLe.exit e).stk ?_
      grind
  | m + 1, rest, v, S, h, hr => by
      have e : TM2.stepAux (ls_carryT w) v S =
          ⟨some (), some true, Function.update S w (u m ++ rest)⟩ := by aesop
      have hb : TM2.stepAux (.push t (fun _ => false) (.load (fun _ => none) .halt) :
          TM2.Stmt (BΓ K) Unit (Option Bool)) (some true) (Function.update S w (u m ++ rest)) =
          ⟨none, none, Function.update (Function.update S w (u m ++ rest)) t (false :: S t)⟩ := by
        simp [TM2.stepAux, Function.update_of_ne (Ne.symm hwt)]
      have ih := ls_runs_carry hwt m rest none
        (Function.update (Function.update S w (u m ++ rest)) t (false :: S t))
        (by rw [Function.update_of_ne hwt, Function.update_self]) hr
      refine ((RunsLe.iter e (RunsLe.blk hb) ih).stk ?_).mono (by omega)
      funext j
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all [List.replicate_succ']

theorem ls_split : ∀ W : List Bool, ∃ m rest, W = u m ++ rest ∧ rest.head? ≠ some true
  | [] => ⟨0, [], rfl, by simp⟩
  | false :: r => ⟨0, false :: r, rfl, by simp⟩
  | true :: r => by
      obtain ⟨m, rest, h, hr⟩ := ls_split r
      exact ⟨m + 1, rest, by rw [h]; simp [List.replicate_succ], hr⟩

def ls_succ : List Bool → List Bool
  | [] => [false]
  | false :: r => true :: r
  | true :: r => false :: ls_succ r

theorem ls_succ_split : ∀ (m : ℕ) (rest : List Bool), rest.head? ≠ some true →
    ls_succ (u m ++ rest) = List.replicate m false ++ (rest.head?.isSome :: rest.tail)
  | 0, [], _ => rfl
  | 0, false :: r, _ => rfl
  | 0, true :: r, h => by simp at h
  | m + 1, rest, h => by
      simp only [List.replicate_succ, List.cons_append]
      rw [ls_succ, ls_succ_split m rest h]

theorem ls_runs_succW {w t : K} (hwt : w ≠ t) (W : List Bool) (v : Option Bool)
    (S : ∀ j, List (BΓ K j)) (hw : S w = W) (ht : S t = []) :
    RunsLe (ls_succW w t) v S none (Function.update S w (ls_succ W)) (4 * W.length + 4) := by
  obtain ⟨m, rest, hW, hr⟩ := ls_split W
  have h1 := ls_runs_carry hwt m rest v S (hw.trans hW) hr
  have h2 : RunsLe (blk (.push w (fun s => s.isSome) (.load (fun _ => none) .halt))) rest.head?
      (Function.update (Function.update S w rest.tail) t (List.replicate m false ++ S t)) none
      (Function.update (Function.update (Function.update S w rest.tail) t
        (List.replicate m false ++ S t)) w (rest.head?.isSome :: rest.tail)) 1 := by
    refine RunsLe.blk ?_
    simp [TM2.stepAux, Function.update_of_ne hwt]
  have h3 := runs_mvBits (Ne.symm hwt) (List.replicate m false) none
    (Function.update (Function.update (Function.update S w rest.tail) t
      (List.replicate m false ++ S t)) w (rest.head?.isSome :: rest.tail))
    (by rw [Function.update_of_ne (Ne.symm hwt), Function.update_self, ht, List.append_nil])
  have hlen : m ≤ W.length := by rw [hW]; simp
  refine ((h1.seq (h2.seq h3)).stk ?_).mono (by simp only [List.length_replicate]; omega)
  rw [hW, ls_succ_split m rest hr]
  grind

end Frags

def ls_wd (n : ℕ) : List Bool := ls_succ^[n] []

def ls_num : List Bool → ℕ
  | [] => 0
  | false :: r => 2 * ls_num r + 1
  | true :: r => 2 * ls_num r + 2

theorem ls_num_succ : ∀ w, ls_num (ls_succ w) = ls_num w + 1
  | [] => rfl
  | false :: r => by simp only [ls_succ, ls_num]
  | true :: r => by simp only [ls_succ, ls_num, ls_num_succ r]; omega

theorem ls_num_wd : ∀ n, ls_num (ls_wd n) = n
  | 0 => rfl
  | n + 1 => by
      show ls_num (ls_succ^[n + 1] []) = n + 1
      rw [Function.iterate_succ_apply', ls_num_succ]
      exact congrArg (· + 1) (ls_num_wd n)

theorem ls_num_inj : ∀ w w' : List Bool, ls_num w = ls_num w' → w = w'
  | [], [], _ => rfl
  | [], false :: r, h => by simp only [ls_num] at h; omega
  | [], true :: r, h => by simp only [ls_num] at h; omega
  | false :: r, [], h => by simp only [ls_num] at h; omega
  | true :: r, [], h => by simp only [ls_num] at h; omega
  | false :: r, false :: r', h => by
      simp only [ls_num] at h; rw [ls_num_inj r r' (by omega)]
  | false :: r, true :: r', h => by simp only [ls_num] at h; omega
  | true :: r, false :: r', h => by simp only [ls_num] at h; omega
  | true :: r, true :: r', h => by
      simp only [ls_num] at h; rw [ls_num_inj r r' (by omega)]

theorem ls_wd_num (w : List Bool) : ls_wd (ls_num w) = w := ls_num_inj _ _ (ls_num_wd _)

theorem ls_num_lt : ∀ w : List Bool, ls_num w + 2 ≤ 2 ^ (w.length + 1)
  | [] => by simp [ls_num]
  | false :: r => by
      have := ls_num_lt r
      simp only [ls_num, List.length_cons, pow_succ] at this ⊢
      omega
  | true :: r => by
      have := ls_num_lt r
      simp only [ls_num, List.length_cons, pow_succ] at this ⊢
      omega

theorem ls_len_le_num : ∀ w : List Bool, w.length ≤ ls_num w
  | [] => le_refl _
  | false :: r => by have := ls_len_le_num r; simp only [ls_num, List.length_cons]; omega
  | true :: r => by have := ls_len_le_num r; simp only [ls_num, List.length_cons]; omega

theorem ls_wd_len (n : ℕ) : (ls_wd n).length ≤ n := by
  have := ls_len_le_num (ls_wd n); rwa [ls_num_wd] at this

theorem ls_step_len (P : Prog) (c : Cfg) (j : ℕ) :
    ((step P c).stk j).length ≤ (c.stk j).length + 1 := by
  obtain ⟨pc, S⟩ := c
  cases pc with
  | none => simp [step]
  | some n =>
      cases hI : P.getD n .halt with
      | halt => simp only [step, hI]; omega
      | jump m => simp only [step, hI]; omega
      | push k s m =>
          simp only [step, hI]
          grind
      | pop k e tbl =>
          cases hS : S k with
          | nil => simp only [step, hI, hS]; omega
          | cons s r =>
              simp only [step, hI, hS]
              grind

theorem ls_runFor_len (P : Prog) (e : List ℕ) : ∀ f, ((runFor P e f).stk 1).length ≤ f
  | 0 => by simp [runFor, init]
  | f + 1 => by
      rw [runFor_succ]
      have h1 := ls_step_len P (runFor P e f) 1
      have h2 := ls_runFor_len P e f
      omega

def ls_acc (V : List Bool × List Bool → Bool) (x p : List Bool) (f : ℕ) : Option (List Bool) :=
  if (runFor (ofWord p) (x.map bitCode) f).pc = none ∧
      V (x, decodeBits ((runFor (ofWord p) (x.map bitCode) f).stk 1)) = true then
    some (decodeBits ((runFor (ofWord p) (x.map bitCode) f).stk 1))
  else none

theorem ls_acc_sound {V : List Bool × List Bool → Bool} {x p : List Bool} {f : ℕ}
    {y : List Bool} (h : ls_acc V x p f = some y) : V (x, y) = true ∧ y.length ≤ f := by
  unfold ls_acc at h
  by_cases hc : (runFor (ofWord p) (x.map bitCode) f).pc = none ∧
      V (x, decodeBits ((runFor (ofWord p) (x.map bitCode) f).stk 1)) = true
  · rw [if_pos hc, Option.some.injEq] at h
    subst h
    refine ⟨hc.2, ?_⟩
    simp only [decodeBits, List.length_map]
    exact ls_runFor_len _ _ _
  · rw [if_neg hc] at h; cases h

theorem ls_acc_of {V : List Bool × List Bool → Bool} {x p : List Bool} {f F : ℕ}
    {o : List ℕ} (h : HaltsWithin (ofWord p) (x.map bitCode) f o)
    (hv : V (x, decodeBits o) = true) (hF : f ≤ F) : ls_acc V x p F = some (decodeBits o) := by
  obtain ⟨h1, h2⟩ := h.mono hF
  unfold ls_acc
  rw [h2, if_pos ⟨h1, hv⟩]

def ls_stp (V : List Bool × List Bool → Bool) (x : List Bool) (st : Option (List Bool))
    (c : List Bool × ℕ) : Option (List Bool) :=
  st.or (ls_acc V x c.1 c.2)

theorem ls_fold_sound (V : List Bool × List Bool → Bool) (x : List Bool) (P : List Bool → Prop) :
    ∀ (cs : List (List Bool × ℕ)) (st : Option (List Bool)), (∀ y, st = some y → P y) →
      (∀ c ∈ cs, ∀ y, ls_acc V x c.1 c.2 = some y → P y) →
        ∀ y, cs.foldl (ls_stp V x) st = some y → P y
  | [], st, hs, _, y, h => hs y h
  | c :: cs, st, hs, hc, y, h => by
      refine ls_fold_sound V x P cs _ ?_ (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')) y h
      intro y' hy'
      cases st with
      | some z =>
          simp only [ls_stp, Option.some_or, Option.some.injEq] at hy'
          exact hs _ (by rw [hy'])
      | none =>
          aesop

theorem ls_fold_some (V : List Bool × List Bool → Bool) (x : List Bool) :
    ∀ (cs : List (List Bool × ℕ)) (st : Option (List Bool)),
      (st.isSome ∨ ∃ c ∈ cs, (ls_acc V x c.1 c.2).isSome) → (cs.foldl (ls_stp V x) st).isSome
  | [], st, h => by simp_all
  | c :: cs, st, h => by
      rw [List.foldl_cons]
      apply ls_fold_some V x cs
      rcases h with h | ⟨c', hc', hacc⟩
      · left; cases st <;> simp_all [ls_stp]
      · rcases List.mem_cons.1 hc' with rfl | hc''
        · left; cases st <;> simp_all [ls_stp]
        · right; exact ⟨c', hc'', hacc⟩

def ls_PB (g : ℕ → ℕ) : Prop := ∃ c D : ℕ, ∀ n, g n ≤ c * (n + 1) ^ D

theorem ls_pow_mono (n : ℕ) {D D' : ℕ} (h : D ≤ D') : (n + 1) ^ D ≤ (n + 1) ^ D' :=
  Nat.pow_le_pow_right (Nat.succ_pos n) h

theorem ls_PB_const (k : ℕ) : ls_PB fun _ => k := ⟨k, 0, fun n => by simp⟩

theorem ls_PB_id : ls_PB fun n => n := ⟨1, 1, fun n => by simp⟩

theorem ls_PB_add {f g h : ℕ → ℕ} (hf : ls_PB f) (hg : ls_PB g) (hh : ∀ n, h n ≤ f n + g n) :
    ls_PB h := by
  obtain ⟨c₁, D₁, h₁⟩ := hf
  obtain ⟨c₂, D₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, D₁ + D₂, fun n => ?_⟩
  have e1 := Nat.mul_le_mul_left c₁ (ls_pow_mono n (Nat.le_add_right D₁ D₂))
  have e2 := Nat.mul_le_mul_left c₂ (ls_pow_mono n (Nat.le_add_left D₂ D₁))
  grind

theorem ls_PB_mul {f g h : ℕ → ℕ} (hf : ls_PB f) (hg : ls_PB g) (hh : ∀ n, h n ≤ f n * g n) :
    ls_PB h := by
  obtain ⟨c₁, D₁, h₁⟩ := hf
  obtain ⟨c₂, D₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, D₁ + D₂, fun n => ?_⟩
  calc h n ≤ f n * g n := hh n
    _ ≤ (c₁ * (n + 1) ^ D₁) * (c₂ * (n + 1) ^ D₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = c₁ * c₂ * (n + 1) ^ (D₁ + D₂) := by ring

theorem ls_PB_comp {f g h : ℕ → ℕ} (hf : ls_PB f) (hg : ls_PB g) (hh : ∀ n, h n ≤ g (f n)) :
    ls_PB h := by
  obtain ⟨c₁, D₁, h₁⟩ := hf
  obtain ⟨c₂, D₂, h₂⟩ := hg
  refine ⟨c₂ * (c₁ + 1) ^ D₂, D₁ * D₂, fun n => ?_⟩
  have hp := Nat.one_le_pow' D₁ n
  have e : f n + 1 ≤ (c₁ + 1) * (n + 1) ^ D₁ := by grind
  calc h n ≤ g (f n) := hh n
    _ ≤ c₂ * (f n + 1) ^ D₂ := h₂ (f n)
    _ ≤ c₂ * ((c₁ + 1) * (n + 1) ^ D₁) ^ D₂ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
    _ = c₂ * (c₁ + 1) ^ D₂ * (n + 1) ^ (D₁ * D₂) := by rw [mul_pow, ← pow_mul]; ring

theorem ls_PB_pow {f h : ℕ → ℕ} (e : ℕ) (hf : ls_PB f) (hh : ∀ n, h n ≤ f n ^ e) : ls_PB h :=
  ls_PB_comp hf (g := fun n => n ^ e) ⟨1, e, fun n => by
    simpa using Nat.pow_le_pow_left (Nat.le_succ n) e⟩ hh

end B0001.Univ
