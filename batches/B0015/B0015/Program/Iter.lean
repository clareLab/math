module

public import B0015.Registers.Decode

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015 Cmd

def twoLists (l st : List ℕ) : ℕ → List ℕ := fun q => if q = 0 then l else if q = 1 then st else []

def iterG (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) : ℕ → List ℕ
  | 0 => z
  | k + 1 => g.sem (twoLists l (iterG g l c z k)) [k, c]

theorem iterG_iterate (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) (F : List ℕ → List ℕ)
    (hF : ∀ i st, g.sem (twoLists l st) [i, c] = F st) : ∀ k, iterG g l c z k = F^[k] z
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply', ← iterG_iterate g l c z F hF k]
      exact hF k _

def runG (n p : Ex) (z g o : Gen) (l : List ℕ) : List ℕ :=
  o.sem (twoLists l (iterG g l (p.sem (inL l) []) (z.sem (inL l) []) (n.sem (inL l) [])))
    [p.sem (inL l) []]

def frame (l : List ℕ) (c a i : ℕ) (st : List ℕ) : St ℕ ℕ :=
  ⟨fun r => if r = 0 then a else if r = 1 then i else if r = 2 then c else 0,
    fun q => if q = 2 then l else if q = 3 then st else [], [], []⟩

def stepC (g : Gen) : Cmd ℕ ℕ :=
  .seq (g.comp 3 [1, 2]) (.seq (.wipe 3) (.seq (.app 1 3) (.addC 1 1)))

def startC (n p : Ex) (z : Gen) : Cmd ℕ ℕ :=
  .seq (n.comp 0 []) (.seq (p.comp 2 []) (.seq (z.comp 3 []) (.app 1 3)))

def iterC (n p : Ex) (z g o : Gen) : Cmd ℕ ℕ :=
  .seq (startC n p z) (.seq (.rep 0 (stepC g)) (.seq (o.comp 3 [2]) (Cmd.emitL 1 0)))

local macro "frame_eq" : tactic =>
  `(tactic| (refine B0015.Poly.St.eq_of (fun x => ?_) (fun x => ?_) rfl rfl <;>
    simp only [B0015.Poly.frame, B0015.Poly.Cmd.load, B0015.Poly.Cmd.eval, Function.update_apply,
      B0015.Poly.parse_encNats] <;>
    (try split_ifs) <;> (try subst_vars) <;>
    first | rfl | omega | (simp_all; done) | (simp_all; omega)))

theorem twoLists_nil (l : List ℕ) : twoLists l [] = inL l := by
  funext q
  simp only [twoLists, inL]
  split_ifs <;> rfl

theorem twoLists_one (l st : List ℕ) : twoLists l st 1 = st := by
  simp [twoLists]

theorem listEnv_frame (l : List ℕ) (c a i : ℕ) (st : List ℕ) :
    listEnv (frame l c a i st) = twoLists l st := by
  funext q
  simp only [listEnv, frame, twoLists]
  split_ifs <;> first | rfl | omega

theorem frame_zero (l : List ℕ) (c a i : ℕ) (st : List ℕ) (j : ℕ) (hj : 3 ≤ j) :
    (frame l c a i st).regs j = 0 := by
  simp only [frame]
  split_ifs <;> first | rfl | omega

theorem frame_l0 (l : List ℕ) (c a i : ℕ) (st : List ℕ) : (frame l c a i st).lists 0 = [] := by
  simp [frame]

theorem frame_l1 (l : List ℕ) (c a i : ℕ) (st : List ℕ) : (frame l c a i st).lists 1 = [] := by
  simp [frame]

theorem frame_l3 (l : List ℕ) (c a i : ℕ) (st : List ℕ) : (frame l c a i st).lists 3 = st := by
  simp [frame]

theorem frame_regInv (l : List ℕ) (c a i : ℕ) (st : List ℕ) :
    RegInv 3 [1, 2] [i, c] (frame l c a i st) :=
  ⟨.cons ⟨by omega, by simp [frame]⟩ (.cons ⟨by omega, by simp [frame]⟩ .nil),
    frame_zero l c a i st, frame_l0 l c a i st⟩

theorem frame_regInv1 (l : List ℕ) (c a i : ℕ) (st : List ℕ) :
    RegInv 3 [2] [c] (frame l c a i st) :=
  ⟨.cons ⟨by omega, by simp [frame]⟩ .nil, frame_zero l c a i st, frame_l0 l c a i st⟩

theorem frame_regInv0 (l : List ℕ) (c a i : ℕ) (st : List ℕ) :
    RegInv 3 [] [] (frame l c a i st) :=
  ⟨.nil, frame_zero l c a i st, frame_l0 l c a i st⟩

theorem frame_regInv2 (l : List ℕ) (a : ℕ) (st : List ℕ) : RegInv 2 [] [] (frame l 0 a 0 st) := by
  refine ⟨.nil, fun j hj => ?_, frame_l0 l 0 a 0 st⟩
  simp only [frame]
  split_ifs <;> first | rfl | omega

theorem envBound_nil (V : ℕ) : EnvBound [] V := fun _ h => by simp at h

theorem envBound_two {a b V : ℕ} (ha : a ≤ V) (hb : b ≤ V) : EnvBound [a, b] V :=
  ((envBound_nil V).cons hb).cons ha

theorem listBound_inL (l : List ℕ) : ListBound (inL l) (encNats l).length := by
  intro q
  simp only [inL]
  split_ifs
  · exact le_rfl
  · simp [encNats_nil]

theorem listBound_twoLists {l st : List ℕ} {V : ℕ} (h1 : (encNats l).length ≤ V)
    (h2 : (encNats st).length ≤ V) : ListBound (twoLists l st) V := by
  intro q
  simp only [twoLists]
  split_ifs
  · exact h1
  · exact h2
  · simp [encNats_nil]

theorem gen_out (g : Gen) (k : ℕ) (bs β : List ℕ) (s : St ℕ ℕ) (X : ℕ) (h : RegInv k bs β s)
    (hk : ∀ r ∈ bs, r < k) (h1 : s.lists 1 = []) (hb : g.Bd (listEnv s) X β) :
    (encNats (g.sem (listEnv s) β)).length ≤ g.A * (X + 1) ^ g.D := by
  have e := Cmd.lists_le_cost 1 (g.comp k bs) (Gen.comp_wf g k bs hk) s
  rw [Gen.comp_eval g k bs β s h] at e
  simp only [Function.update_self, h1, List.append_nil, encNats_nil, List.length_nil,
    zero_add] at e
  exact le_trans e (Gen.comp_cost g k bs β s X h hb)

theorem step_out (g : Gen) (l : List ℕ) (c i : ℕ) (st : List ℕ) (X : ℕ)
    (hb : g.Bd (twoLists l st) X [i, c]) :
    (encNats (g.sem (twoLists l st) [i, c])).length ≤ g.A * (X + 1) ^ g.D := by
  have := gen_out g 3 [1, 2] [i, c] (frame l c 0 i st) X (frame_regInv l c 0 i st) (by simp)
    (frame_l1 l c 0 i st) (by rw [listEnv_frame]; exact hb)
  rwa [listEnv_frame] at this

theorem start_out (z : Gen) (l : List ℕ) (X : ℕ) (hb : z.Bd (inL l) X []) :
    (encNats (z.sem (inL l) [])).length ≤ z.A * (X + 1) ^ z.D := by
  have := gen_out z 3 [] [] (frame l 0 0 0 []) X (frame_regInv0 l 0 0 0 []) (by simp)
    (frame_l1 l 0 0 0 []) (by rw [listEnv_frame, twoLists_nil]; exact hb)
  rwa [listEnv_frame, twoLists_nil] at this

theorem step_eval (g : Gen) (l : List ℕ) (c a i : ℕ) (st : List ℕ) :
    eval (stepC g) (frame l c a i st) = frame l c a (i + 1) (g.sem (twoLists l st) [i, c]) := by
  simp only [stepC, eval_seq]
  rw [Gen.comp_eval g 3 [1, 2] [i, c] _ (frame_regInv l c a i st), listEnv_frame]
  frame_eq

theorem start1_eval (n : Ex) (l : List ℕ) :
    eval (n.comp 0 []) (Cmd.load 2 (encNats l)) = frame l 0 (n.sem (inL l) []) 0 [] := by
  rw [Ex.comp_eval n 0 [] [] _ (load_regInv l), listEnv_load]
  frame_eq

theorem start2_eval (p : Ex) (l : List ℕ) (a : ℕ) :
    eval (p.comp 2 []) (frame l 0 a 0 []) = frame l (p.sem (inL l) []) a 0 [] := by
  rw [Ex.comp_eval p 2 [] [] _ (frame_regInv2 l a []), listEnv_frame, twoLists_nil]
  frame_eq

theorem start3_eval (z : Gen) (l : List ℕ) (c a : ℕ) :
    eval (.seq (z.comp 3 []) (.app 1 3)) (frame l c a 0 []) = frame l c a 0 (z.sem (inL l) []) := by
  rw [eval_seq, Gen.comp_eval z 3 [] [] _ (frame_regInv0 l c a 0 []), listEnv_frame, twoLists_nil]
  frame_eq

theorem start_eval (n p : Ex) (z : Gen) (l : List ℕ) :
    eval (startC n p z) (Cmd.load 2 (encNats l)) =
      frame l (p.sem (inL l) []) (n.sem (inL l) []) 0 (z.sem (inL l) []) := by
  rw [startC, eval_seq, start1_eval, eval_seq, start2_eval, start3_eval]

def Inv (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) (j : ℕ) (s : St ℕ ℕ) : Prop :=
  ∃ a, s = frame l c a j (iterG g l c z j)

theorem inv_set (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) (j : ℕ) (s : St ℕ ℕ) (k : ℕ)
    (h : Inv g l c z j s) : Inv g l c z j { s with regs := Function.update s.regs 0 k } := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨k, by frame_eq⟩

theorem inv_step (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) (j : ℕ) (s : St ℕ ℕ)
    (h : Inv g l c z j s) : Inv g l c z (j + 1) (eval (stepC g) s) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [step_eval]; rfl⟩

theorem rep_eval (g : Gen) (l : List ℕ) (c : ℕ) (z : List ℕ) (N : ℕ) :
    ∃ a, eval (.rep 0 (stepC g)) (frame l c N 0 z) = frame l c a N (iterG g l c z N) := by
  have key := Cmd.rep_iter (stepC g) 0 N (Inv g l c z) (inv_set g l c z)
    (fun j s hs _ => inv_step g l c z j s hs) N 0 (frame l c N 0 z) ⟨N, rfl⟩ (by omega)
  have hr : (frame l c N 0 z).regs 0 = N := by simp [frame]
  rw [eval_rep, hr]
  exact key

theorem iter_out (n p : Ex) (z g o : Gen) (l : List ℕ) :
    Cmd.out (eval (iterC n p z g o) (Cmd.load 2 (encNats l))) = encNats (runG n p z g o l) := by
  obtain ⟨a, ha⟩ := rep_eval g l (p.sem (inL l) []) (z.sem (inL l) []) (n.sem (inL l) [])
  rw [iterC, eval_seq, start_eval, eval_seq, ha, eval_seq,
    Gen.comp_eval o 3 [2] _ _ (frame_regInv1 _ _ _ _ _), listEnv_frame, Cmd.eval_emitL (by omega)]
  simp [Cmd.out, frame, runG]

theorem stepC_quiet (g : Gen) : ¬ touches 0 (stepC g) := by
  have h : ¬ touches 0 (g.comp 3 [1, 2]) := fun h => by
    rcases Gen.comp_touch g 3 [1, 2] 0 h with h | h <;> simp at h
  simp [stepC, touches, h]

theorem iterC_wf (n p : Ex) (z g o : Gen) : WF (iterC n p z g o) :=
  ⟨⟨Ex.comp_wf n 0 [] (by simp), Ex.comp_wf p 2 [] (by simp), Gen.comp_wf z 3 [] (by simp),
    show (1 : ℕ) ≠ 3 by omega⟩,
    ⟨⟨Gen.comp_wf g 3 [1, 2] (by simp), trivial, show (1 : ℕ) ≠ 3 by omega, trivial⟩,
      stepC_quiet g⟩,
    Gen.comp_wf o 3 [2] (by simp), Cmd.WF_emitL (show (1 : ℕ) ≠ 0 by omega)⟩

theorem move_cost (s : St ℕ ℕ) :
    cost (.seq (.wipe 3) (.seq (.app 1 3) (.addC 1 1)) : Cmd ℕ ℕ) s =
      2 * (encNats (s.lists 3)).length + 4 * (encNats (s.lists 1)).length + 4 := by
  have e : (eval (.wipe 3 : Cmd ℕ ℕ) s).lists 1 = s.lists 1 := by
    simp [eval]
  rw [cost_seq, cost_seq]
  simp only [cost, e]
  omega

theorem step_cost (g : Gen) (l : List ℕ) (c a i : ℕ) (st : List ℕ) (X : ℕ)
    (hb : g.Bd (twoLists l st) X [i, c]) :
    cost (stepC g) (frame l c a i st) ≤
      5 * (g.A * (X + 1) ^ g.D) + 2 * (encNats st).length + 4 := by
  have hc := Gen.comp_cost g 3 [1, 2] [i, c] _ X (frame_regInv l c a i st)
    (by rw [listEnv_frame]; exact hb)
  have ho := step_out g l c i st X hb
  rw [stepC, cost_seq, move_cost, Gen.comp_eval g 3 [1, 2] [i, c] _ (frame_regInv l c a i st),
    listEnv_frame]
  simp only [Function.update_self, Function.update_of_ne (show (3 : ℕ) ≠ 1 by omega),
    frame_l1, frame_l3, List.append_nil]
  omega

theorem start_cost (n p : Ex) (z : Gen) (l : List ℕ) (Xn Xp Xz : ℕ)
    (hn : n.Bd (inL l) Xn []) (hp : p.Bd (inL l) Xp []) (hz : z.Bd (inL l) Xz []) :
    cost (startC n p z) (Cmd.load 2 (encNats l)) ≤
      n.A * (Xn + 1) ^ n.D + p.A * (Xp + 1) ^ p.D + 5 * (z.A * (Xz + 1) ^ z.D) + 2 := by
  have c1 := Ex.comp_cost n 0 [] [] _ Xn (load_regInv l) (by rw [listEnv_load]; exact hn)
  have c2 := Ex.comp_cost p 2 [] [] _ Xp (frame_regInv2 l (n.sem (inL l) []) [])
    (by rw [listEnv_frame, twoLists_nil]; exact hp)
  have c3 := Gen.comp_cost z 3 [] [] _ Xz
    (frame_regInv0 l (p.sem (inL l) []) (n.sem (inL l) []) 0 [])
    (by rw [listEnv_frame, twoLists_nil]; exact hz)
  have o3 := start_out z l Xz hz
  rw [startC, cost_seq, start1_eval, cost_seq, start2_eval, cost_seq,
    Gen.comp_eval z 3 [] [] _ (frame_regInv0 _ _ _ _ _), listEnv_frame, twoLists_nil]
  simp only [cost, Function.update_self, frame_l1, List.append_nil]
  omega

noncomputable def initPoly (z : Gen) (pz : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C z.A * (pz + 1) ^ z.D

noncomputable def stepPoly (g : Gen) (pn pp pg S : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C g.A * (pg.comp (Polynomial.X + S + pn + pp) + 1) ^ g.D

noncomputable def outPoly (z g o : Gen) (pn pp pz pg po S : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C o.A * (po.comp (Polynomial.X + initPoly z pz + stepPoly g pn pp pg S + pp) + 1) ^ o.D

noncomputable def totalPoly (n p : Ex) (z g o : Gen) (pn pp pz pg po S : Polynomial ℕ) :
    Polynomial ℕ :=
  Polynomial.C n.A * (pn + 1) ^ n.D + Polynomial.C p.A * (pp + 1) ^ p.D +
    Polynomial.C 5 * initPoly z pz + Polynomial.C 2 +
    (pn * (Polynomial.C 5 * stepPoly g pn pp pg S + Polynomial.C 2 * S + Polynomial.C 5) + 1) +
    Polynomial.C 7 * outPoly z g o pn pp pz pg po S + Polynomial.C 4

theorem iter_cost (n p : Ex) (z g o : Gen) (pn pp pz pg po S : Polynomial ℕ)
    (hn : n.Good pn) (hp : p.Good pp) (hz : z.Good pz) (hg : g.Good pg) (ho : o.Good po)
    (l : List ℕ)
    (hS : ∀ k, k < n.sem (inL l) [] →
      (encNats (iterG g l (p.sem (inL l) []) (z.sem (inL l) []) k)).length ≤
        S.eval (encNats l).length) :
    cost (iterC n p z g o) (Cmd.load 2 (encNats l)) ≤
      (totalPoly n p z g o pn pp pz pg po S).eval (encNats l).length := by
  obtain ⟨a, ha⟩ := rep_eval g l (p.sem (inL l) []) (z.sem (inL l) []) (n.sem (inL l) [])
  have hr : (frame l (p.sem (inL l) []) (n.sem (inL l) []) 0 (z.sem (inL l) [])).regs 0 =
      n.sem (inL l) [] := by simp [frame]
  rw [iterC, cost_seq, start_eval, cost_seq, cost_rep, hr, ha, cost_seq,
    Gen.comp_eval o 3 [2] _ _ (frame_regInv1 _ _ _ _ _), listEnv_frame, Cmd.cost_emitL (by omega)]
  simp only [Function.update_self, Function.update_of_ne (show (0 : ℕ) ≠ 1 by omega),
    frame_l0, frame_l1, List.append_nil, encNats_nil, List.length_nil]
  simp only [totalPoly, outPoly, stepPoly, initPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_X]
  set v := (encNats l).length with hv
  set N := n.sem (inL l) [] with hN
  set P := p.sem (inL l) [] with hP
  set z0 := z.sem (inL l) [] with hz0
  set V := v + S.eval v + pn.eval v + pp.eval v with hV
  set Gc := g.A * (pg.eval V + 1) ^ g.D with hGc
  set Zc := z.A * (pz.eval v + 1) ^ z.D with hZc
  set Vo := v + Zc + Gc + pp.eval v with hVo
  set stN := iterG g l P z0 N with hstN
  set Oc := o.A * (po.eval Vo + 1) ^ o.D with hOc
  have hNv : N ≤ pn.eval v := hn.sem_le (envBound_nil v) (listBound_inL l)
  have hPv : P ≤ pp.eval v := hp.sem_le (envBound_nil v) (listBound_inL l)
  have hnb : n.Bd (inL l) (pn.eval v) [] := hn v (inL l) [] (envBound_nil v) (listBound_inL l)
  have hpb : p.Bd (inL l) (pp.eval v) [] := hp v (inL l) [] (envBound_nil v) (listBound_inL l)
  have hzb : z.Bd (inL l) (pz.eval v) [] := hz v (inL l) [] (envBound_nil v) (listBound_inL l)
  have cs : cost (startC n p z) (Cmd.load 2 (encNats l)) ≤
      n.A * (pn.eval v + 1) ^ n.D + p.A * (pp.eval v + 1) ^ p.D + 5 * Zc + 2 :=
    start_cost n p z l _ _ _ hnb hpb hzb
  have oz : (encNats z0).length ≤ Zc := start_out z l _ hzb
  have hsz : ∀ j, j < N → (encNats (iterG g l P z0 j)).length ≤ S.eval v := fun j hj => hS j hj
  have hstep : ∀ j, j < N → g.Bd (twoLists l (iterG g l P z0 j)) (pg.eval V) [j, P] := by
    intro j hj
    have := hsz j hj
    exact hg V _ _ (envBound_two (by omega) (by omega)) (listBound_twoLists (by omega) (by omega))
  have hrep : repCost (eval (stepC g)) (cost (stepC g)) 0 N (frame l P N 0 z0) ≤
      N * (5 * Gc + 2 * S.eval v + 4 + 1) + 1 := by
    refine Cmd.rep_iter_cost (stepC g) 0 N (5 * Gc + 2 * S.eval v + 4) (Inv g l P z0)
      (inv_set g l P z0) (fun j s hs _ => inv_step g l P z0 j s hs) (fun j s hs hj => ?_) N 0
      (frame l P N 0 z0) ⟨N, rfl⟩ (by omega)
    obtain ⟨a, rfl⟩ := hs
    have h1 : cost (stepC g) (frame l P a j (iterG g l P z0 j)) ≤
        5 * Gc + 2 * (encNats (iterG g l P z0 j)).length + 4 :=
      step_cost g l P a j _ _ (hstep j hj)
    have h2 := hsz j hj
    omega
  have hfin : (encNats stN).length ≤ Zc + Gc := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [hstN, h0]
      simp only [iterG]
      omega
    · obtain ⟨j, hj⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      have h1 : (encNats (g.sem (twoLists l (iterG g l P z0 j)) [j, P])).length ≤ Gc :=
        step_out g l P j _ _ (hstep j (by omega))
      rw [hstN, hj]
      simp only [iterG]
      omega
  have hob : o.Bd (twoLists l stN) (po.eval Vo) [P] :=
    ho Vo (twoLists l stN) [P] ((envBound_nil Vo).cons (by omega)) (listBound_twoLists (by omega)
        (by omega))
  have co : cost (o.comp 3 [2]) (frame l P a N stN) ≤ Oc :=
    Gen.comp_cost o 3 [2] [P] _ _ (frame_regInv1 l P a N stN) (by rw [listEnv_frame]; exact hob)
  have oo : (encNats (o.sem (twoLists l stN) [P])).length ≤ Oc := by
    have := gen_out o 3 [2] [P] _ _ (frame_regInv1 l P a N stN) (by simp) (frame_l1 l P a N stN)
      (by rw [listEnv_frame]; exact hob)
    rwa [listEnv_frame] at this
  have hm : N * (5 * Gc + 2 * S.eval v + 4 + 1) ≤ pn.eval v * (5 * Gc + 2 * S.eval v + 5) :=
    Nat.mul_le_mul hNv (by omega)
  omega

theorem PolyMap.of_iter {X Y : Type} {sx : X → List ℕ} {sy : Y → List ℕ} {f : X → Y}
    (n p : Ex) (z g o : Gen) (hn : n.PolyBounded) (hp : p.PolyBounded) (hz : z.PolyBounded)
    (hg : g.PolyBounded) (ho : o.PolyBounded)
    (S : Polynomial ℕ)
    (hS : ∀ l k, k < n.sem (inL l) [] →
      (encNats (iterG g l (p.sem (inL l) []) (z.sem (inL l) []) k)).length ≤
        S.eval (encNats l).length)
    (hf : ∀ x, runG n p z g o (sx x) = sy (f x)) : PolyMap sx sy f := by
  obtain ⟨pn, hn⟩ := hn
  obtain ⟨pp, hp⟩ := hp
  obtain ⟨pz, hz⟩ := hz
  obtain ⟨pg, hg⟩ := hg
  obtain ⟨po, ho⟩ := ho
  exact PolyMap.of_nat (iterC n p z g o) (iterC_wf n p z g o) (totalPoly n p z g o pn pp pz pg po S)
    (fun l => iter_cost n p z g o pn pp pz pg po S hn hp hz hg ho l (hS l))
    (fun x => by rw [iter_out, hf])

end B0015.Poly
