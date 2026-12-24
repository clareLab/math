module

public import B0015.Registers.Loops
public import B0015.Registers.Bits
public import B0015.Statements.Main

@[expose] public section

namespace B0015.Poly

open B0015.Statements B0015

macro "poly_tac" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | exact poly_num _
    | exact poly_bv _
    | exact poly_len _
    | apply poly_addE
    | apply poly_subE
    | apply poly_mulE
    | apply poly_pairE
    | apply poly_leE
    | apply poly_ltE
    | apply poly_eqE
    | apply poly_minE
    | apply poly_notE
    | apply poly_divE
    | apply poly_modE
    | apply poly_cpowE
    | apply poly_bitE
    | apply poly_lift
    | apply poly_get
    | apply poly_idx
    | apply poly_ifz
    | apply poly_bin
    | apply_assumption))

theorem getD_at (A B C : List ℕ) (i : ℕ) (h : i < B.length) :
    (A ++ B ++ C).getD (A.length + i) 0 = B.getD i 0 := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem dfold_const (g : ℕ → ℕ) : ∀ c z, dfold (fun _ a => g a) c z = g^[c] z
  | 0, _ => rfl
  | c + 1, z => by rw [dfold, dfold_const g c, Function.iterate_succ_apply]

theorem lits_getD : ∀ (c : Clause) (j : ℕ), j < c.length →
    (c.flatMap fun l => [l.1, bitNat l.2]).getD (2 * j) 0 = (c.getD j (0, true)).1 ∧
      (c.flatMap fun l => [l.1, bitNat l.2]).getD (2 * j + 1) 0 = bitNat (c.getD j (0, true)).2
  | [], _, h => by simp at h
  | l :: c, 0, _ => by simp
  | l :: c, j + 1, h => by
      have := lits_getD c j (by simp at h; omega)
      simpa [show 2 * (j + 1) = 2 * j + 1 + 1 by omega] using this

theorem serClause_length (c : Clause) : (serClause c).length = 1 + 2 * c.length := by
  simp only [serClause, List.length_cons]
  have := pairs_length c
  omega

theorem take_succ_flat (G : CNF) (c : ℕ) (hc : c < G.length) :
    ((G.take (c + 1)).flatMap serClause).length =
      ((G.take c).flatMap serClause).length + 1 + 2 * G[c].length := by
  rw [List.take_add_one, List.getElem?_eq_getElem hc, Option.toList_some, List.flatMap_append,
    List.length_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, serClause_length]
  omega

theorem one_testBit (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k => simp [Nat.testBit_succ]

theorem mem_le_sum (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h
        omega

theorem le_foldl_max : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun x hx => by simp at hx⟩
  | b :: l, a => by
      obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
      refine ⟨le_trans (le_max_left a b) h1, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (le_max_right a x) h1
      · exact h2 x hx

theorem foldl_max_le : ∀ (l : List ℕ) (a B : ℕ), a ≤ B → (∀ x ∈ l, x ≤ B) → l.foldl max a ≤ B
  | [], _, _, ha, _ => ha
  | b :: l, a, B, ha, hl => foldl_max_le l (max a b) B (max_le ha (hl b (by simp)))
      (fun x hx => hl x (by simp [hx]))

theorem var_lt (G : CNF) (c : Clause) (hc : c ∈ G) (l : Lit) (hl : l ∈ c) : l.1 < varCount G := by
  have := (le_foldl_max (G.flatMap fun c => c.map fun l => l.1 + 1) 0).2 (l.1 + 1)
    (by simp only [List.mem_flatMap, List.mem_map]; exact ⟨c, hc, l, hl, rfl⟩)
  simp only [varCount]
  omega

theorem varCount_le_enc (G : CNF) : varCount G ≤ (encCNF G).length := by
  apply foldl_max_le _ 0 _ (Nat.zero_le _)
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨c, hc, l, hl, rfl⟩ := hx
  have hm : l.1 ∈ serCNF G := by
    simp only [serCNF, serClause, List.mem_cons, List.mem_flatMap]
    right
    exact ⟨c, hc, Or.inr ⟨l, hl, by simp⟩⟩
  rw [encCNF, encNats_length]
  have := mem_le_sum _ _ hm
  have : 0 < (serCNF G).length := List.length_pos_of_mem hm
  omega

theorem holds_congr (a b : ℕ → Bool) (G : CNF) (h : ∀ c ∈ G, ∀ l ∈ c, a l.1 = b l.1) :
    holds a G = holds b G := by
  apply Bool.eq_iff_iff.mpr
  simp only [holds, List.all_eq_true, List.any_eq_true, litVal, beq_iff_eq]
  constructor
  · intro H c hc
    obtain ⟨l, hl, hv⟩ := H c hc
    exact ⟨l, hl, by rw [← h c hc l hl]; exact hv⟩
  · intro H c hc
    obtain ⟨l, hl, hv⟩ := H c hc
    exact ⟨l, hl, by rw [h c hc l hl]; exact hv⟩

section Reads

def Ex.rd : Ex → ℕ
  | .num _ => 0
  | .bv _ => 0
  | .bin _ a b => max a.rd b.rd
  | .ifz c a b => max c.rd (max a.rd b.rd)
  | .get q a => max (q + 1) a.rd
  | .idx q a => max (q + 1) a.rd
  | .len q => q + 1
  | .fold n z f => max n.rd (max z.rd f.rd)

def Gen.rd : Gen → ℕ
  | .nil => 0
  | .push a => a.rd
  | .app g h => max g.rd h.rd
  | .loop n g => max n.rd g.rd
  | .ifz c g h => max c.rd (max g.rd h.rd)
  | .lett a g => max a.rd g.rd

def Agree (L L' : ℕ → List ℕ) (k : ℕ) : Prop := ∀ q < k, L q = L' q

theorem Agree.mono {L L' : ℕ → List ℕ} {k k' : ℕ} (h : Agree L L' k) (hk : k' ≤ k) :
    Agree L L' k' := fun q hq => h q (by omega)

theorem Ex.sem_rd : ∀ (e : Ex) (L L' : ℕ → List ℕ), Agree L L' e.rd →
    ∀ β, e.sem L β = e.sem L' β
  | .num _, _, _, _, _ => rfl
  | .bv _, _, _, _, _ => rfl
  | .bin _ a b, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd b L L' (h.mono (by simp [Ex.rd])) β]
  | .ifz c a b, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd c L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd b L L' (h.mono (by simp [Ex.rd])) β]
  | .get q a, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β, h q (by simp [Ex.rd])]
  | .idx q a, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Ex.rd])) β, h q (by simp [Ex.rd])]
  | .len q, L, L', h, β => by
      simp only [Ex.sem]
      rw [h q (by simp [Ex.rd])]
  | .fold n z f, L, L', h, β => by
      simp only [Ex.sem]
      rw [Ex.sem_rd n L L' (h.mono (by simp [Ex.rd])) β,
        Ex.sem_rd z L L' (h.mono (by simp [Ex.rd])) β]
      have e : (fun i a => f.sem L (i :: a :: β)) = (fun i a => f.sem L' (i :: a :: β)) := by
        funext i a
        exact Ex.sem_rd f L L' (h.mono (by simp [Ex.rd])) _
      rw [e]

theorem Gen.sem_rd : ∀ (g : Gen) (L L' : ℕ → List ℕ), Agree L L' g.rd →
    ∀ β, g.sem L β = g.sem L' β
  | .nil, _, _, _, _ => rfl
  | .push a, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Gen.rd])) β]
  | .app g k, L, L', h, β => by
      simp only [Gen.sem]
      rw [Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd k L L' (h.mono (by simp [Gen.rd])) β]
  | .loop n g, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd n L L' (h.mono (by simp [Gen.rd])) β]
      have e : (fun i => g.sem L (i :: β)) = (fun i => g.sem L' (i :: β)) := by
        funext i
        exact Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) _
      rw [e]
  | .ifz c g k, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd c L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd k L L' (h.mono (by simp [Gen.rd])) β]
  | .lett a g, L, L', h, β => by
      simp only [Gen.sem]
      rw [Ex.sem_rd a L L' (h.mono (by simp [Gen.rd])) β,
        Gen.sem_rd g L L' (h.mono (by simp [Gen.rd])) _]

theorem Gen.sem_inL (g : Gen) (hg : g.rd ≤ 1) (L : ℕ → List ℕ) (β : List ℕ) :
    g.sem L β = g.sem (inL (L 0)) β :=
  Gen.sem_rd g L _ (fun q hq => by
    obtain rfl : q = 0 := by omega
    rfl) β

end Reads

section Stage

open Cmd

def runTo (g : Gen) (bs : List ℕ) (dst : ℕ) : Cmd ℕ ℕ :=
  .seq (g.comp 2 bs) (.seq (.wipe dst) (.app 1 dst))

def outG (g : Gen) (bs : List ℕ) : Cmd ℕ ℕ := .seq (g.comp 2 bs) (.outL 1)

theorem WF_runTo (g : Gen) (bs : List ℕ) (dst : ℕ) (hb : ∀ r ∈ bs, r < 2) (hd : dst ≠ 1) :
    WF (runTo g bs dst) :=
  ⟨Gen.comp_wf g 2 bs hb, trivial, fun h => hd h.symm⟩

theorem WF_outG (g : Gen) (bs : List ℕ) (hb : ∀ r ∈ bs, r < 2) : WF (outG g bs) :=
  ⟨Gen.comp_wf g 2 bs hb, trivial⟩

theorem eval_runTo (g : Gen) (bs β : List ℕ) (dst : ℕ) (s : St ℕ ℕ) (h : RegInv 2 bs β s)
    (h1 : s.lists 1 = []) (hd : dst ≠ 1) :
    eval (runTo g bs dst) s =
      { s with lists := Function.update s.lists dst (g.sem (listEnv s) β) } := by
  rw [runTo, eval_seq, Gen.comp_eval g 2 bs β s h, eval_seq]
  simp only [eval, h1, List.append_nil]
  refine St.ext rfl (funext fun x => ?_) rfl rfl
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem cost_runTo (g : Gen) (bs β : List ℕ) (dst : ℕ) (s : St ℕ ℕ) (h : RegInv 2 bs β s)
    (h1 : s.lists 1 = []) (hd : dst ≠ 1) :
    cost (runTo g bs dst) s = cost (g.comp 2 bs) s + 2 * (encNats (s.lists dst)).length +
      4 * (encNats (g.sem (listEnv s) β)).length + 3 := by
  rw [runTo, cost_seq, cost_seq, Gen.comp_eval g 2 bs β s h]
  simp [cost, eval, h1, hd, Ne.symm hd]
  omega

theorem size_comp (g : Gen) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv 2 bs β s) (hb : ∀ r ∈ bs,
    r < 2)
    (h1 : s.lists 1 = []) :
    (encNats (g.sem (listEnv s) β)).length ≤ cost (g.comp 2 bs) s := by
  have := Cmd.lists_le_cost 1 (g.comp 2 bs) (Gen.comp_wf g 2 bs hb) s
  rw [Gen.comp_eval g 2 bs β s h] at this
  simpa [h1, encNats_nil] using this

theorem eval_outG (g : Gen) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv 2 bs β s)
    (h1 : s.lists 1 = []) :
    eval (outG g bs) s = { s with outr := (encNats (g.sem (listEnv s) β)).reverse ++ s.outr } := by
  rw [outG, eval_seq, Gen.comp_eval g 2 bs β s h]
  simp only [eval, h1, List.append_nil]
  refine St.ext rfl (funext fun x => ?_) rfl ?_
  · simp only [Function.update_apply]
    split_ifs <;> simp_all
  · simp

theorem cost_outG (g : Gen) (bs β : List ℕ) (s : St ℕ ℕ) (h : RegInv 2 bs β s)
    (h1 : s.lists 1 = []) :
    cost (outG g bs) s = cost (g.comp 2 bs) s + 2 * (encNats (g.sem (listEnv s) β)).length + 1 := by
  rw [outG, cost_seq, Gen.comp_eval g 2 bs β s h]
  simp [cost, h1]
  omega

theorem cost_comp_good (g : Gen) (p : Polynomial ℕ) (hg : g.Good p) (bs β : List ℕ)
    (s : St ℕ ℕ) (h : RegInv 2 bs β s) (V : ℕ) (hβ : EnvBound β V) (hL : ListBound (listEnv s) V) :
    cost (g.comp 2 bs) s ≤ g.A * (p.eval V + 1) ^ g.D :=
  Gen.comp_cost g 2 bs β s _ h (hg V (listEnv s) β hβ hL)

end Stage

section Decode

open Cmd

def decBody : Cmd Unit (Fin 3) := .ifZ () (.emit [false]) (.emit [true])

def decProg : Cmd Unit (Fin 3) := .each () 2 decBody

theorem WF_decProg : WF decProg := by
  simp [decProg, decBody, WF, touchesL]

theorem dec_sem : ∀ (l : List ℕ) (s : St Unit (Fin 3)),
    (eachSem (eval decBody) () 2 l s).outr = (l.map fun v => decide (v ≠ 0)).reverse ++ s.outr
  | [], _ => rfl
  | n :: ns, s => by
      simp only [eachSem]
      rw [dec_sem ns]
      by_cases hn : n = 0 <;> simp [decBody, eval, hn]

theorem dec_cost (M : ℕ) : ∀ (l : List ℕ) (s : St Unit (Fin 3)), s.regs () ≤ M →
    (∀ e ∈ l, e ≤ M) → eachCost (eval decBody) (cost decBody) () 2 l s ≤
      l.length * (4 * M + 5) + 1 := by
  intro l s hs hl
  have := eachCost_le (eval decBody) (cost decBody) () 2
    (fun l s => s.regs () ≤ M ∧ ∀ e ∈ l, e ≤ M) (4 * M + 4) (fun n ns s h => by
      refine ⟨⟨?_, fun e he => h.2 e (by simp [he])⟩, ?_⟩
      · have : n ≤ M := h.2 n (by simp)
        by_cases hn : n = 0 <;> simp [decBody, eval, hn, this]
      · have : n ≤ M := h.2 n (by simp)
        have h0 := h.1
        have hc : cost decBody { s with
            regs := Function.update s.regs () n
            lists := Function.update s.lists 2 ns } ≤ 2 := by
          simp only [decBody, cost]
          split_ifs <;> simp
        omega) l s ⟨hs, hl⟩
  omega

theorem decode_poly : ∃ D : Word → Word, PolyTimeFun D ∧ ∀ w, D (encNats (w.map bitNat)) = w := by
  refine ⟨fun x => out (eval decProg (load (2 : Fin 3) x)),
    poly_of_cost decProg WF_decProg (q := 2) (t := 0) (by decide) ()
      (Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 5) + Polynomial.C 1)
      (fun l => ?_), fun w => ?_⟩
  · simp only [decProg, cost, load, Function.update_self, parse_encNats]
    refine le_trans (dec_cost (encNats l).length l _ ?_ (fun e he => le_encNats_length he)) ?_
    · simp
    have hl := length_le_encNats_length l
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    have : l.length * (4 * (encNats l).length + 5) ≤
        (encNats l).length * (4 * (encNats l).length + 5) := Nat.mul_le_mul_right _ hl
    omega
  · simp only [out, decProg, eval, load, Function.update_self, parse_encNats]
    rw [dec_sem]
    simp only [List.append_nil, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id w]
    apply List.map_congr_left
    intro b _
    cases b <;> simp [bitNat]

theorem word_of_polyMap {X : Type} {sx : X → List ℕ} {f : X → Word}
    (h : PolyMap sx (fun w : Word => w.map bitNat) f) :
    ∃ F : Word → Word, PolyTimeFun F ∧ ∀ x, F (encNats (sx x)) = f x := by
  obtain ⟨F, hF, e⟩ := h
  obtain ⟨D, hD, eD⟩ := decode_poly
  refine ⟨D ∘ F, polyTimeFun_comp hF hD, fun x => ?_⟩
  simp only [Function.comp, e, eD]

end Decode

section Folds

open Polynomial

theorem poly_fold_le {n z f : Ex} (hn : n.PolyBounded) (hz : z.PolyBounded) (hf : f.PolyBounded)
    (B : Polynomial ℕ)
    (hz' : ∀ V L β, EnvBound β V → ListBound L V → z.sem L β ≤ B.eval V)
    (hf' : ∀ V L β, EnvBound β V → ListBound L V → ∀ i < n.sem L β, ∀ a ≤ B.eval V,
      f.sem L (i :: a :: β) ≤ B.eval V) : (Ex.fold n z f).PolyBounded :=
  poly_fold hn hz hf ⟨B, fun V L β hβ hL => ⟨fun _ a => a ≤ B.eval V, hz' V L β hβ hL,
    fun _ _ h => h, fun i hi a ha => hf' V L β hβ hL i hi a ha⟩⟩

theorem poly_fold_add {n z f : Ex} (hn : n.PolyBounded) (hz : z.PolyBounded) (hf : f.PolyBounded)
    (G : Polynomial ℕ)
    (hf' : ∀ V L β, EnvBound β V → ListBound L V → ∀ i < n.sem L β, ∀ a,
      f.sem L (i :: a :: β) ≤ a + G.eval V) : (Ex.fold n z f).PolyBounded := by
  refine poly_fold hn hz hf ?_
  obtain ⟨pn, hpn⟩ := hn.bound
  obtain ⟨pz, hpz⟩ := hz.bound
  refine ⟨pz + pn * G, fun V L β hβ hL => ?_⟩
  have h1 := hpn V L β hβ hL
  have h2 := hpz V L β hβ hL
  generalize hn0 : n.sem L β = n0 at h1
  refine ⟨fun i a => a ≤ z.sem L β + (n0 - i) * G.eval V, by simp, fun i a h => ?_,
    fun i hi a ha => ?_⟩
  · have : (n0 - i) * G.eval V ≤ pn.eval V * G.eval V := Nat.mul_le_mul_right _ (by omega)
    simp only [eval_add, eval_mul]
    omega
  · have := hf' V L β hβ hL i (by omega) a
    dsimp only at ha ⊢
    have e1 : n0 - i = (n0 - (i + 1)) + 1 := by omega
    rw [e1, Nat.add_mul, one_mul]
    omega

end Folds

section Layout

open Polynomial

def stepE (q : ℕ) : Ex := addE (.bv 1) (addE (.num 1) (mulE (.num 2) (.get q (.bv 1))))

def cposE (q : ℕ) (b c : Ex) : Ex := .fold c (addE b (.num 1)) (stepE q)

theorem poly_stepE (q : ℕ) : (stepE q).PolyBounded := by unfold stepE; poly_tac

theorem poly_cposE (q : ℕ) {b c : Ex} (hb : b.PolyBounded) (hc : c.PolyBounded) :
    (cposE q b c).PolyBounded := by
  refine poly_fold_add hc (by poly_tac) (poly_stepE q) (1 + 2 * X) (fun V L β _ hL i _ a => ?_)
  simp only [stepE, sem_addE, sem_mulE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero,
    eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
  have hg : (L q).getD a 0 ≤ V := le_trans (getD_le_enc _ _) (hL q)
  omega

theorem serClauses_length_take_succ (G : CNF) (c : ℕ) (hc : c < G.length) :
    (serClauses (G.take (c + 1))).length =
      (serClauses (G.take c)).length + 1 + 2 * G[c].length := take_succ_flat G c hc

theorem lay_cl (pre post : List ℕ) (G : CNF) (c : ℕ) (hc : c < G.length) (i : ℕ)
    (hi : i < (serClause G[c]).length) :
    (pre ++ serCNF G ++ post).getD (pre.length + 1 + (serClauses (G.take c)).length + i) 0 =
      (serClause G[c]).getD i 0 := by
  have hf : serClauses G = serClauses (G.take c) ++ serClause G[c] ++
      serClauses (G.drop (c + 1)) := by
    unfold serClauses
    conv_lhs => rw [← List.take_append_drop c G]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hc, List.flatMap_cons, List.append_assoc]
  have e : pre ++ serCNF G ++ post = (pre ++ [G.length] ++ serClauses (G.take c)) ++
      serClause G[c] ++ (serClauses (G.drop (c + 1)) ++ post) := by
    have : serCNF G = G.length :: serClauses G := rfl
    rw [this, hf]
    simp
  rw [e, show pre.length + 1 + (serClauses (G.take c)).length + i =
    (pre ++ [G.length] ++ serClauses (G.take c)).length + i by simp; omega, getD_at _ _ _ _ hi]

theorem lay_count (pre post : List ℕ) (G : CNF) :
    (pre ++ serCNF G ++ post).getD pre.length 0 = G.length := by
  have : pre ++ serCNF G ++ post = pre ++ [G.length] ++ (serClauses G ++ post) := by
    simp [serCNF, serClauses]
  rw [this, show pre.length = pre.length + 0 by rfl, getD_at _ _ _ _ (by simp)]
  rfl

section Pos

variable {L : ℕ → List ℕ} {q : ℕ} {pre post : List ℕ} {G : CNF} {b : Ex}

theorem cposE_sem (hL : L q = pre ++ serCNF G ++ post) (c : Ex) (β : List ℕ)
    (hb : b.sem L β = pre.length) (hc : c.sem L β ≤ G.length) :
    (cposE q b c).sem L β = pre.length + 1 + (serClauses (G.take (c.sem L β))).length := by
  simp only [cposE, stepE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero,
    hb]
  rw [dfold_const (fun a => a + (1 + 2 * (L q).getD a 0))]
  generalize c.sem L β = k at hc
  induction k with
  | zero => simp [serClauses]
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        serClauses_length_take_succ _ _ (by omega)]
      have hl := lay_cl pre post G k (by omega) 0 (by simp [serClause_length])
      rw [hL]
      simp only [Nat.add_zero] at hl
      rw [hl]
      simp [serClause]
      omega

theorem cl_facts (hL : L q = pre ++ serCNF G ++ post) (c : Ex) (β : List ℕ)
    (hb : b.sem L β = pre.length) (hc : c.sem L β < G.length) :
    (L q).getD ((cposE q b c).sem L β) 0 = G[c.sem L β].length ∧
    (∀ j < G[c.sem L β].length,
      (L q).getD ((cposE q b c).sem L β + (1 + 2 * j)) 0 = (G[c.sem L β].getD j (0, true)).1) ∧
    (∀ j < G[c.sem L β].length,
      (L q).getD ((cposE q b c).sem L β + (2 + 2 * j)) 0 =
        bitNat (G[c.sem L β].getD j (0, true)).2) := by
  rw [cposE_sem hL c β hb hc.le, hL]
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hl := lay_cl pre post G _ hc 0 (by simp [serClause_length])
    rw [Nat.add_zero] at hl
    rw [hl]
    rfl
  · have hl := lay_cl pre post G _ hc (1 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 1 + 2 * j = 2 * j + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).1
  · have hl := lay_cl pre post G _ hc (2 + 2 * j) (by simp [serClause_length]; omega)
    rw [hl, show 2 + 2 * j = 2 * j + 1 + 1 by omega, serClause, List.getD_cons_succ]
    exact (lits_getD _ j hj).2

theorem cend_sem (hL : L q = pre ++ serCNF G ++ post) (β : List ℕ)
    (hb : b.sem L β = pre.length) :
    (cposE q b (.get q b)).sem L β = pre.length + (serCNF G).length := by
  have hcnt : (Ex.get q b).sem L β = G.length := by
    simp only [Ex.sem, hb, hL, lay_count]
  rw [cposE_sem hL _ β hb (by rw [hcnt]), hcnt, List.take_length]
  simp [serCNF, serClauses]
  omega

end Pos

end Layout

theorem cposE_le (q : ℕ) (b c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (V : ℕ) (hL : ListBound L V) :
    (cposE q b c).sem L β ≤ b.sem L β + 1 + c.sem L β * (1 + 2 * V) := by
  simp only [cposE, stepE, Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero]
  rw [dfold_const (fun a => a + (1 + 2 * (L q).getD a 0))]
  generalize c.sem L β = k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hg := le_trans (getD_le_enc (L q) (((fun a => a + (1 + 2 * (L q).getD a 0))^[k])
        (b.sem L β + 1))) (hL q)
      have e : (k + 1) * (1 + 2 * V) = k * (1 + 2 * V) + (1 + 2 * V) := Nat.succ_mul _ _
      omega

end B0015.Poly
