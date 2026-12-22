import B0001.Machine.BoundedHalting
import B0001.Machine.LevinBasic
import B0001.Reductions.SimulationBasic

noncomputable section

namespace B0001.BoundedHalting

open Turing Computability B0001.TM2Block B0001.Univ

section Generic

variable {K : Type} [DecidableEq K]

def bh_takeB (a d f : K) : TM2.Stmt (BΓ K) Unit (Option Bool) :=
  .pop a (fun _ o => o) (.branch (fun s => s.isSome)
    (.push d (fun s => s.getD false) (.load (fun _ => none) .halt))
    (.push f (fun _ => true) (.load (fun _ => none) .halt)))

abbrev bh_take (c a d f : K) : Block K (Option Bool) := loop (popTest c) (blk (bh_takeB a d f))

theorem bh_take_run {c a d f : K} (hca : c ≠ a) (hcd : c ≠ d) (hcf : c ≠ f) (had : a ≠ d)
    (haf : a ≠ f) (hdf : d ≠ f) : ∀ (n : List Bool) (v : Option Bool) (S : ∀ k, List (BΓ K k)),
    S c = n →
    RunsLe (bh_take c a d f) v S none
      (Function.update (Function.update (Function.update (Function.update S c [])
        a ((S a).drop n.length)) d (((S a).take n.length).reverse ++ S d))
        f (u (n.length - (S a).length) ++ S f))
      (2 * n.length + 1)
  | [], v, S, h => by
      refine (RunsLe.exit (popTest_none c v S h)).stk ?_
      funext k
      simp only [upd_apply']
      split_ifs <;> subst_vars <;> simp_all
  | b :: n, v, S, h => by
      have h1 := popTest_some c v S b n h
      cases hA : S a with
      | nil =>
          have hb : TM2.stepAux (bh_takeB a d f) (some b) (Function.update S c n) =
              ⟨none, none, Function.update (Function.update (Function.update S c n) a [])
                f (true :: S f)⟩ := by
            simp [bh_takeB, TM2.stepAux, hA, Function.update_of_ne (Ne.symm hca),
              Function.update_of_ne (Ne.symm hcf), Function.update_of_ne (Ne.symm haf)]
          have ih := bh_take_run hca hcd hcf had haf hdf n none
            (Function.update (Function.update (Function.update S c n) a []) f (true :: S f))
            (by simp [Function.update_of_ne hcf, Function.update_of_ne hca])
          refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono
            (by simp only [List.length_cons]; omega)
          funext k
          simp only [upd_apply']
          split_ifs <;> subst_vars <;> simp_all [List.replicate_succ']
      | cons e r =>
          have hb : TM2.stepAux (bh_takeB a d f) (some b) (Function.update S c n) =
              ⟨none, none, Function.update (Function.update (Function.update S c n) a r)
                d (e :: S d)⟩ := by
            simp [bh_takeB, TM2.stepAux, hA, Function.update_of_ne (Ne.symm hca),
              Function.update_of_ne (Ne.symm hcd), Function.update_of_ne (Ne.symm had)]
          have ih := bh_take_run hca hcd hcf had haf hdf n none
            (Function.update (Function.update (Function.update S c n) a r) d (e :: S d))
            (by simp [Function.update_of_ne hcd, Function.update_of_ne hca])
          refine ((RunsLe.iter h1 (RunsLe.blk hb) ih).stk ?_).mono
            (by simp only [List.length_cons]; omega)
          grind

end Generic

def bh_v1 (o : Option Bool) : Option Bool := some (o == some true)

def bh_v2 (s o : Option Bool) : Option Bool := some (s == some true && o == some true)

def bh_v3 (s o : Option Bool) : Option Bool := some (s == some true && o == some false)

def bh_v4 (s o : Option Bool) : Option Bool := some (s == some true && o.isNone)

def bh_acc (R f : List Bool) : Bool :=
  bh_v4 (bh_v4 (bh_v3 (bh_v2 (bh_v1 R.head?) R.tail.head?) R.tail.tail.head?)
    R.tail.tail.tail.head?) f.head? == some true

def bh_accept : TM2.Stmt (BΓ UK) Unit (Option Bool) :=
  .pop UK.res (fun _ o => bh_v1 o)
    (.pop UK.res bh_v2
      (.pop UK.res bh_v3
        (.pop UK.res bh_v4
          (.pop ud_W4 bh_v4
            (.push UK.out (fun s => s == some true) (.load (fun _ => none) .halt))))))

theorem bh_accept_step (v : Option Bool) (s : ud_St) :
    TM2.stepAux bh_accept v s.toS =
      ⟨none, none, { s with
        res := s.res.tail.tail.tail.tail, w4 := s.w4.tail,
        out := bh_acc s.res s.w4 :: s.out }.toS⟩ := by
  simp [bh_accept, TM2.stepAux, bh_acc]

theorem bh_acc_iff (R f : List Bool) : bh_acc R f = true ↔ R = [true, true, false] ∧ f = [] := by
  rcases R with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, R⟩⟩⟩⟩ <;> rcases f with _ | ⟨e, f⟩ <;>
    simp [bh_acc, bh_v1, bh_v2, bh_v3, bh_v4, and_assoc]

def bh_fin (I : Simulator) : Block UK (Option Bool) :=
  seq I.F (seq (blk bh_accept) (seq (clr UK.res) (seq (clr ud_W4) (clr UK.desc))))

theorem bh_fin_run (I : Simulator) (p : List Bool) (e : List ℕ) (t : ℕ) (F : List Bool) :
    RunsLe (bh_fin I) none
      (⟨[], [], p, ulist e, u t, [], [], [], [], [], F, [], [], []⟩ : ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], [], [], [], [], [], [], [], [], [], [],
        [], []⟩ : ud_St).toS
      (I.a * (p.length + (ulist e).length + t + 1) ^ I.d +
        (1 + ((2 * (ud_mp I.F * (I.a * (p.length + (ulist e).length + t + 1) ^ I.d)) + 1) +
          ((2 * F.length + 1) + (2 * p.length + 1))))) := by
  have r1 : RunsLe I.F none
      (⟨[], [], p, ulist e, u t, [], [], [], [], [], F, [], [], []⟩ : ud_St).toS none
      (⟨[], [], p, [], [], resBits (runFor (ofWord p) e t), [], [], [], [], F, [], [], []⟩ :
        ud_St).toS
      (I.a * (p.length + (ulist e).length + t + 1) ^ I.d) := by
    have h := I.F_spec (⟨[], [], p, ulist e, u t, [], [], [], [], [], F, [], [], []⟩ : ud_St).toS
      p e t (by simp) (by simp) (by simp) (by simp) (ud_free _)
    rw [ud_simOut] at h
    exact h
  have hres := ud_runsLe_len r1 UK.res
  simp only [ud_g_res, List.length_nil, zero_add] at hres
  have r2 : RunsLe (blk bh_accept) none
      (⟨[], [], p, [], [], resBits (runFor (ofWord p) e t), [], [], [], [], F, [], [], []⟩ :
        ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [],
        (resBits (runFor (ofWord p) e t)).tail.tail.tail.tail, [], [], [], [], F.tail, [], [],
        []⟩ : ud_St).toS 1 :=
    RunsLe.blk (bh_accept_step none _)
  have r3 : RunsLe (clr UK.res) none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [],
        (resBits (runFor (ofWord p) e t)).tail.tail.tail.tail, [], [], [], [], F.tail, [], [],
        []⟩ : ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [], [], [], [], [], [], F.tail,
        [], [], []⟩ : ud_St).toS
      (2 * (resBits (runFor (ofWord p) e t)).tail.tail.tail.tail.length + 1) := by
    refine (runs_clr UK.res _ none _ (by simp)).stk ?_
    simp
  have r4 : RunsLe (clr ud_W4) none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [], [], [], [], [], [], F.tail,
        [], [], []⟩ : ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [], [], [], [], [], [], [], [],
        [], []⟩ : ud_St).toS (2 * F.tail.length + 1) := by
    refine (runs_clr ud_W4 _ none _ (by simp)).stk ?_
    simp
  have r5 : RunsLe (clr UK.desc) none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], p, [], [], [], [], [], [], [], [], [],
        [], []⟩ : ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord p) e t)) F], [], [], [], [], [], [], [], [], [], [],
        [], []⟩ : ud_St).toS (2 * p.length + 1) := by
    refine (runs_clr UK.desc _ none _ (by simp)).stk ?_
    simp
  refine (r1.seq (r2.seq (r3.seq (r4.seq r5)))).mono ?_
  grind

def bh_load : Block UK (Option Bool) :=
  seq (Search.SC.dup ud_W3 ud_W6 ud_W7)
  (seq (ud_mvb UK.inp ud_W1)
  (seq (ls_encK ud_W1 UK.ext ud_W0 (fun b => 2 + bitCode b))
  (seq (bh_take ud_W0 ud_W7 ud_W2 ud_W4)
  (seq (clr ud_W7)
  (seq (clr ud_W2)
  (seq (Search.SC.popOnes ud_W6 UK.clock)
  (seq (Search.SC.popOnes ud_W6 ud_W5)
  (seq (bh_take ud_W5 ud_W6 ud_W0 ud_W4)
  (seq (ud_mvb ud_W0 UK.desc)
  (seq (ud_mvb ud_W6 ud_W1)
  (seq (ls_encK ud_W1 UK.ext ud_W0 bitCode) (clr ud_W0))))))))))))

theorem bh_load_run (z w r1 r2 : List Bool) (t k : ℕ) (h1 : Search.onesR z = (t, r1))
    (h2 : Search.onesR r1 = (k, r2)) :
    RunsLe bh_load none
      (⟨w, [], [], [], [], [], [], [], [], z.reverse, [], [], [], []⟩ : ud_St).toS none
      (⟨[], [], r2.take k, ulist (pairCode (r2.drop k) w), u t, [], [], [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], [], []⟩ : ud_St).toS
      (21 * (z.length + w.length) + 13) := by
  have a1 : RunsLe (Search.SC.dup ud_W3 ud_W6 ud_W7) none
      (⟨w, [], [], [], [], [], [], [], [], z.reverse, [], [], [], []⟩ : ud_St).toS none
      (⟨w, [], [], [], [], [], [], [], [], [], [], [], z, z⟩ : ud_St).toS (2 * z.length + 1) := by
    refine ((Search.SC.runs_dup (a := ud_W3) (b := ud_W6) (c := ud_W7) (by decide) (by decide)
      (by decide) z.reverse none _ (by simp)).stk ?_).mono (by simp)
    simp
  have a2 : RunsLe (ud_mvb UK.inp ud_W1) none
      (⟨w, [], [], [], [], [], [], [], [], [], [], [], z, z⟩ : ud_St).toS none
      (⟨[], [], [], [], [], [], [], w.reverse, [], [], [], [], z, z⟩ : ud_St).toS
      (2 * w.length + 1) := by
    refine (ud_mvb_run (a := UK.inp) (b := ud_W1) (by decide) w none _ (by simp)).stk ?_
    simp
  have a3 : RunsLe (ls_encK ud_W1 UK.ext ud_W0 (fun b => 2 + bitCode b)) none
      (⟨[], [], [], [], [], [], [], w.reverse, [], [], [], [], z, z⟩ : ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], w, [], [], [], [], [], z, z⟩ :
        ud_St).toS (3 * w.length + 1) := by
    refine ((ls_runs_encK (a := ud_W1) (o := UK.ext) (k := ud_W0) (by decide) (by decide)
      (by decide) (fun b => 2 + bitCode b) w.reverse none _ (by simp)).stk ?_).mono (by simp)
    simp
  have a4 : RunsLe (bh_take ud_W0 ud_W7 ud_W2 ud_W4) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], w, [], [], [], [], [], z, z⟩ :
        ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [],
        (z.take w.length).reverse, [], u (w.length - z.length), [], z, z.drop w.length⟩ :
        ud_St).toS (2 * w.length + 1) := by
    refine (bh_take_run (c := ud_W0) (a := ud_W7) (d := ud_W2) (f := ud_W4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) w none _ (by simp)).stk ?_
    simp
  have a5 : RunsLe (clr ud_W7) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [],
        (z.take w.length).reverse, [], u (w.length - z.length), [], z, z.drop w.length⟩ :
        ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [],
        (z.take w.length).reverse, [], u (w.length - z.length), [], z, []⟩ : ud_St).toS
      (2 * (z.drop w.length).length + 1) := by
    refine (runs_clr ud_W7 _ none _ (by simp)).stk ?_
    simp
  have a6 : RunsLe (clr ud_W2) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [],
        (z.take w.length).reverse, [], u (w.length - z.length), [], z, []⟩ : ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [], [], [],
        u (w.length - z.length), [], z, []⟩ : ud_St).toS
      (2 * (z.take w.length).reverse.length + 1) := by
    refine (runs_clr ud_W2 _ none _ (by simp)).stk ?_
    simp
  have a7 : RunsLe (Search.SC.popOnes ud_W6 UK.clock) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), [], [], [], [], [], [],
        u (w.length - z.length), [], z, []⟩ : ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (w.length - z.length), [], r1, []⟩ : ud_St).toS (2 * t + 1) := by
    refine ((Search.SC.runs_popOnes (a := ud_W6) (b := UK.clock) (by decide) z none _
      (by simp)).stk ?_).mono (by simp [h1])
    simp [h1]
  have a8 : RunsLe (Search.SC.popOnes ud_W6 ud_W5) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (w.length - z.length), [], r1, []⟩ : ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (w.length - z.length), u k, r2, []⟩ : ud_St).toS (2 * k + 1) := by
    refine ((Search.SC.runs_popOnes (a := ud_W6) (b := ud_W5) (by decide) r1 none _
      (by simp)).stk ?_).mono (by simp [h2])
    simp [h2]
  have a9 : RunsLe (bh_take ud_W5 ud_W6 ud_W0 ud_W4) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (w.length - z.length), u k, r2, []⟩ : ud_St).toS none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], (r2.take k).reverse, [], [],
        [], u (k - r2.length) ++ u (w.length - z.length), [], r2.drop k, []⟩ : ud_St).toS
      (2 * k + 1) := by
    refine ((bh_take_run (c := ud_W5) (a := ud_W6) (d := ud_W0) (f := ud_W4) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (u k) none _
      (by simp)).stk ?_).mono (by simp)
    simp
  have a10 : RunsLe (ud_mvb ud_W0 UK.desc) none
      (⟨[], [], [], ulist (w.map fun b => 2 + bitCode b), u t, [], (r2.take k).reverse, [], [],
        [], u (k - r2.length) ++ u (w.length - z.length), [], r2.drop k, []⟩ : ud_St).toS none
      (⟨[], [], r2.take k, ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], r2.drop k, []⟩ : ud_St).toS
      (2 * (r2.take k).reverse.length + 1) := by
    refine (ud_mvb_run (a := ud_W0) (b := UK.desc) (by decide) (r2.take k).reverse none _
      (by simp)).stk ?_
    simp
  have a11 : RunsLe (ud_mvb ud_W6 ud_W1) none
      (⟨[], [], r2.take k, ulist (w.map fun b => 2 + bitCode b), u t, [], [], [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], r2.drop k, []⟩ : ud_St).toS none
      (⟨[], [], r2.take k, ulist (w.map fun b => 2 + bitCode b), u t, [], [],
        (r2.drop k).reverse, [], [], u (k - r2.length) ++ u (w.length - z.length), [], [],
        []⟩ : ud_St).toS
      (2 * (r2.drop k).length + 1) := by
    refine (ud_mvb_run (a := ud_W6) (b := ud_W1) (by decide) (r2.drop k) none _
      (by simp)).stk ?_
    simp
  have a12 : RunsLe (ls_encK ud_W1 UK.ext ud_W0 bitCode) none
      (⟨[], [], r2.take k, ulist (w.map fun b => 2 + bitCode b), u t, [], [],
        (r2.drop k).reverse, [], [], u (k - r2.length) ++ u (w.length - z.length), [], [],
        []⟩ : ud_St).toS none
      (⟨[], [], r2.take k, ulist (pairCode (r2.drop k) w), u t, [], r2.drop k, [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], [], []⟩ : ud_St).toS
      (3 * (r2.drop k).reverse.length + 1) := by
    refine (ls_runs_encK (a := ud_W1) (o := UK.ext) (k := ud_W0) (by decide) (by decide)
      (by decide) bitCode (r2.drop k).reverse none _ (by simp)).stk ?_
    simp [ud_ulist_pair, ud_zx]
  have a13 : RunsLe (clr ud_W0) none
      (⟨[], [], r2.take k, ulist (pairCode (r2.drop k) w), u t, [], r2.drop k, [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], [], []⟩ : ud_St).toS none
      (⟨[], [], r2.take k, ulist (pairCode (r2.drop k) w), u t, [], [], [], [], [],
        u (k - r2.length) ++ u (w.length - z.length), [], [], []⟩ : ud_St).toS
      (2 * (r2.drop k).length + 1) := by
    refine (runs_clr ud_W0 _ none _ (by simp)).stk ?_
    simp
  refine (a1.seq (a2.seq (a3.seq (a4.seq (a5.seq (a6.seq (a7.seq (a8.seq (a9.seq (a10.seq
    (a11.seq (a12.seq a13)))))))))))).mono ?_
  have hz : t + r1.length ≤ z.length := by
    have h := Search.SC.onesR_le z
    simp_all
  have hr : k + r2.length ≤ r1.length := by
    have h := Search.SC.onesR_le r1
    simp_all
  grind

def bh_ans (z w : List Bool) : Bool :=
  bh_acc
    (resBits (runFor
      (ofWord ((Search.onesR (Search.onesR z).2).2.take (Search.onesR (Search.onesR z).2).1))
      (pairCode ((Search.onesR (Search.onesR z).2).2.drop (Search.onesR (Search.onesR z).2).1) w)
      (Search.onesR z).1))
    (u ((Search.onesR (Search.onesR z).2).1 - (Search.onesR (Search.onesR z).2).2.length) ++
      u (w.length - z.length))

def bh_Q (a d n : ℕ) : ℕ := a * (8 * n + 1) ^ d

theorem bh_tail_run (I : Simulator) (z w r1 r2 : List Bool) (t k : ℕ)
    (h1 : Search.onesR z = (t, r1)) (h2 : Search.onesR r1 = (k, r2)) :
    RunsLe (seq bh_load (bh_fin I)) none
      (⟨w, [], [], [], [], [], [], [], [], z.reverse, [], [], [], []⟩ : ud_St).toS none
      (⟨[], [bh_acc (resBits (runFor (ofWord (r2.take k)) (pairCode (r2.drop k) w) t))
        (u (k - r2.length) ++ u (w.length - z.length))], [], [], [], [], [], [], [], [], [], [],
        [], []⟩ : ud_St).toS
      ((21 * (z.length + w.length) + 13) + (bh_Q I.a I.d (z.length + w.length) +
        (1 + ((2 * (ud_mp I.F * bh_Q I.a I.d (z.length + w.length)) + 1) +
          ((2 * (z.length + w.length) + 1) + (2 * (z.length + w.length) + 1)))))) := by
  have hz : t + r1.length ≤ z.length := by
    have h := Search.SC.onesR_le z
    simp_all
  have hr : k + r2.length ≤ r1.length := by
    have h := Search.SC.onesR_le r1
    simp_all
  have a := bh_load_run z w r1 r2 t k h1 h2
  have b := bh_fin_run I (r2.take k) (pairCode (r2.drop k) w) t
    (u (k - r2.length) ++ u (w.length - z.length))
  refine (a.seq b).mono ?_
  have hp : (r2.take k).length ≤ z.length := by grind
  have hpair := B0001.Concat.lh_len_pair (r2.drop k) w
  have hQ : I.a * ((r2.take k).length + (ulist (pairCode (r2.drop k) w)).length + t + 1) ^ I.d ≤
      bh_Q I.a I.d (z.length + w.length) := by
    unfold bh_Q
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
    grind
  have hM := Nat.mul_le_mul_left (ud_mp I.F) hQ
  grind

def bh_dec (I : Simulator) : Block UK (Option Bool) :=
  seq (ud_mvb UK.inp ud_W3) (seq bh_load (bh_fin I))

def bh_B (a d mp n : ℕ) : ℕ :=
  (2 * n + 1) + ((21 * n + 13) + (bh_Q a d n + (1 + ((2 * (mp * bh_Q a d n) + 1) +
    ((2 * n + 1) + (2 * n + 1))))))

theorem bh_dec_run (I : Simulator) (x : List Bool) :
    RunsLe (bh_dec I) none (fun k => if k = UK.inp then x else []) none
      (fun k => if k = UK.out then [bh_ans x []] else [])
      (bh_B I.a I.d (ud_mp I.F) x.length) := by
  rw [ud_init]
  have r1 : RunsLe (ud_mvb UK.inp ud_W3) none ({ ud_St.nil with inp := x }).toS none
      (⟨[], [], [], [], [], [], [], [], [], x.reverse, [], [], [], []⟩ : ud_St).toS
      (2 * x.length + 1) := by
    refine (ud_mvb_run (a := UK.inp) (b := ud_W3) (by decide) x none _ (by simp)).stk ?_
    simp [ud_St.nil]
  have r2 := bh_tail_run I x [] (Search.onesR x).2 (Search.onesR (Search.onesR x).2).2
    (Search.onesR x).1 (Search.onesR (Search.onesR x).2).1 rfl rfl
  refine ((r1.seq r2).stk (ud_fin _).symm).mono ?_
  rfl

open Polynomial in
def bh_P (a d mp : ℕ) : Polynomial ℕ :=
  (2 * X + 1) + ((21 * X + 13) + (C a * (8 * X + 1) ^ d +
    (1 + ((2 * (C mp * (C a * (8 * X + 1) ^ d)) + 1) + ((2 * X + 1) + (2 * X + 1))))))

theorem bh_P_eval (a d mp n : ℕ) : (bh_P a d mp).eval n = bh_B a d mp n := by
  simp only [bh_P, bh_B, bh_Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]

def bh_decF (x : List Bool) : Bool := bh_ans x []

def bh_decPoly (I : Simulator) :
    TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode bh_decF :=
  ud_polyTM (bh_dec I) bh_decF (bh_P I.a I.d (ud_mp I.F)) (fun x => by
    rw [bh_P_eval]
    exact bh_dec_run I x)

theorem bh_ulist_nil : ∀ o : List ℕ, ulist o = [] → o = []
  | [], _ => rfl
  | n :: o, h => by
      rw [ud_ulist_cons] at h
      simp [wNum] at h

theorem bh_ulist_one (o : List ℕ) : ulist o = [true, false] ↔ o = [1] := by
  constructor
  · intro h
    match o, h with
    | [], h => simp [ulist] at h
    | 0 :: o, h =>
        rw [ud_ulist_cons, ud_wNum0] at h
        simp at h
    | 1 :: o, h =>
        rw [ud_ulist_cons, ud_wNum1] at h
        have h' : ulist o = [] := by simpa using h
        rw [bh_ulist_nil o h']
    | (n + 2) :: o, h =>
        rw [ud_ulist_cons] at h
        simp [wNum, List.replicate_succ] at h
  aesop

theorem bh_resBits_iff (c : Cfg) :
    resBits c = [true, true, false] ↔ c.pc = none ∧ c.stk 1 = [1] := by
  cases hc : c.pc with
  | none => simp [resBits, hc, bh_ulist_one]
  | some n => simp [resBits, hc]

theorem bh_halts_unique' {P : Prog} {e : List ℕ} {f g : ℕ} {o o' : List ℕ}
    (h : HaltsWithin P e f o) (h' : HaltsWithin P e g o') : o = o' := by
  have h1 := h.mono (le_max_left f g)
  have h2 := h'.mono (le_max_right f g)
  exact h1.2.symm.trans h2.2

theorem bh_nil_no {e : List ℕ} {t : ℕ} (h : HaltsWithin (ofWord []) e t [1]) : False := by
  have h' := bh_halts_unique' h (B0001.Concat.lh_nil_halts e)
  simp at h'

theorem bh_onesR_spec : ∀ (l r : List Bool) (n : ℕ), Search.onesR l = (n, r) →
    l = u n ++ false :: r ∨ (l = u n ∧ r = [])
  | [], r, n, h => by
      simp only [Search.onesR, Prod.mk.injEq] at h
      simp_all
  | false :: l, r, n, h => by
      simp only [Search.onesR, Prod.mk.injEq] at h
      simp_all
  | true :: l, r, n, h => by
      simp only [Search.onesR, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e : u ((Search.onesR l).1 + 1) = true :: u (Search.onesR l).1 := List.replicate_succ
      rw [e]
      rcases bh_onesR_spec l (Search.onesR l).2 (Search.onesR l).1 rfl with h' | ⟨h', h''⟩
      all_goals grind

theorem bh_ans_core (z w r1 r2 : List Bool) (t k : ℕ) (h1 : Search.onesR z = (t, r1))
    (h2 : Search.onesR r1 = (k, r2)) :
    (HaltsWithin (ofWord (r2.take k)) (pairCode (r2.drop k) w) t [1] ∧ k ≤ r2.length ∧
      w.length ≤ z.length) ↔ B0001.BoundedHalting.bhVerify (z, w) = true := by
  rw [bh_progVerify_iff]
  constructor
  · rintro ⟨hh, hk, hw⟩
    rcases bh_onesR_spec z r1 t h1 with hz | ⟨hz, hz'⟩
    · rcases bh_onesR_spec r1 r2 k h2 with hr | ⟨hr, hr'⟩
      · refine ⟨hw, r2.take k, r2.drop k, t, ?_, (haltsWithin_iff _ _ _ _).2 hh⟩
        rw [hz, hr]
        unfold B0001.BoundedHalting.bhInst B0001.Statements.LevinReduction.tagWord
        rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk]
      · exfalso
        subst hr'
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        exact bh_nil_no hh
    · exfalso
      subst hz'
      simp only [Search.onesR, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact bh_nil_no hh
  · rintro ⟨hw, p, x, t0, rfl, hh⟩
    have e1 : Search.onesR (B0001.BoundedHalting.bhInst p x t0) =
        (t0, B0001.Statements.LevinReduction.tagWord p.length (p ++ x)) := Search.ssat_onesR t0 _
    have e1' := h1.symm.trans e1
    simp only [Prod.mk.injEq] at e1'
    obtain ⟨rfl, rfl⟩ := e1'
    have e2 : Search.onesR (Statements.LevinReduction.tagWord p.length (p ++ x)) =
        (p.length, p ++ x) :=
      Search.ssat_onesR _ _
    have e2' := h2.symm.trans e2
    simp only [Prod.mk.injEq] at e2'
    obtain ⟨rfl, rfl⟩ := e2'
    have e3 : (p ++ x).take p.length = p := by simp
    have e4 : (p ++ x).drop p.length = x := by simp
    rw [e3, e4]
    exact ⟨(haltsWithin_iff _ _ _ _).1 hh, by simp, hw⟩

theorem bh_ans_eq (z w : List Bool) : bh_ans z w = B0001.BoundedHalting.bhVerify (z, w) := by
  apply Bool.eq_iff_iff.2
  rw [← bh_ans_core z w (Search.onesR z).2 (Search.onesR (Search.onesR z).2).2 (Search.onesR z).1
    (Search.onesR (Search.onesR z).2).1 rfl rfl]
  unfold bh_ans
  rw [bh_acc_iff, bh_resBits_iff]
  constructor
  · rintro ⟨hh, hf⟩
    have hl := congrArg List.length hf
    simp only [List.length_append, List.length_replicate, List.length_nil] at hl
    exact ⟨hh, by omega, by omega⟩
  aesop

end B0001.BoundedHalting

end
