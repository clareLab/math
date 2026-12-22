module

public import B0016.Poly.Oracle.SumSem
public import B0016.Defs.Vec
public import B0016.Poly.Oracle.Basic

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Defs

def nMs : Ex := maxE (.get 0 (.num 0)) (.num 3)

def cpS (c : Ex) : Ex := cposE 0 (.num 1) c

def lnS (c : Ex) : Ex := .get 0 (cpS c)

def lvS (c j : Ex) : Ex := .get 0 (addE (addE (cpS c) (.num 1)) (mulE (.num 2) j))

def lsS (c j : Ex) : Ex := .get 0 (addE (addE (cpS c) (.num 2)) (mulE (.num 2) j))

def auxS (c : Ex) : Ex := subE (lnS c) (.num 3)

def offS (c : Ex) : Ex := addE nMs (sumE c (auxS (.bv 0)))

def wlS (l : Ex) : Ex :=
  .ifz l (.num 8) (.ifz (subE l (.num 1)) (.num 4) (.ifz (subE l (.num 2)) (.num 2)
    (.ifz (subE l (.num 3)) (.num 1) (subE l (.num 2)))))

def clG (x y z : Ex × Ex) : Gen :=
  genCat [.push (.num 3), .push x.1, .push x.2, .push y.1, .push y.2, .push z.1, .push z.2]

def e0S : Gen :=
  genCat [clG (.num 0, .num 1) (.num 1, .num 1) (.num 2, .num 1),
    clG (.num 0, .num 1) (.num 1, .num 1) (.num 2, .num 0),
    clG (.num 0, .num 1) (.num 1, .num 0) (.num 2, .num 1),
    clG (.num 0, .num 1) (.num 1, .num 0) (.num 2, .num 0),
    clG (.num 0, .num 0) (.num 1, .num 1) (.num 2, .num 1),
    clG (.num 0, .num 0) (.num 1, .num 1) (.num 2, .num 0),
    clG (.num 0, .num 0) (.num 1, .num 0) (.num 2, .num 1),
    clG (.num 0, .num 0) (.num 1, .num 0) (.num 2, .num 0)]

def ltS (c : Ex) (j : ℕ) : Ex × Ex := (lvS c (.num j), lsS c (.num j))

def sp1a (c : Ex) : Ex := .ifz (lvS c (.num 0)) (.num 1) (.num 0)

def sp1b (c : Ex) : Ex := .ifz (leE (lvS c (.num 0)) (.num 1)) (.num 1) (.num 2)

def e1S (c : Ex) : Gen :=
  genCat [clG (ltS c 0) (sp1a c, .num 1) (sp1b c, .num 1),
    clG (ltS c 0) (sp1a c, .num 1) (sp1b c, .num 0),
    clG (ltS c 0) (sp1a c, .num 0) (sp1b c, .num 1),
    clG (ltS c 0) (sp1a c, .num 0) (sp1b c, .num 0)]

def sp2 (c : Ex) : Ex :=
  .ifz (addE (eqE (lvS c (.num 0)) (.num 0)) (eqE (lvS c (.num 1)) (.num 0))) (.num 0)
    (.ifz (addE (eqE (lvS c (.num 0)) (.num 1)) (eqE (lvS c (.num 1)) (.num 1))) (.num 1)
      (.num 2))

def e2S (c : Ex) : Gen :=
  genCat [clG (ltS c 0) (ltS c 1) (sp2 c, .num 1), clG (ltS c 0) (ltS c 1) (sp2 c, .num 0)]

def e3S (c : Ex) : Gen := clG (ltS c 0) (ltS c 1) (ltS c 2)

def e4S (c : Ex) : Gen :=
  genCat [clG (ltS c 0) (ltS c 1) (offS c, .num 1),
    .loop (subE (lnS c) (.num 4))
      (clG (addE (lift 1 (offS c)) (.bv 0), .num 0)
        (lvS (lift 1 c) (addE (.bv 0) (.num 2)), lsS (lift 1 c) (addE (.bv 0) (.num 2)))
        (addE (addE (lift 1 (offS c)) (.bv 0)) (.num 1), .num 1)),
    clG (subE (addE (offS c) (lnS c)) (.num 4), .num 0)
      (lvS c (subE (lnS c) (.num 2)), lsS c (subE (lnS c) (.num 2)))
      (lvS c (subE (lnS c) (.num 1)), lsS c (subE (lnS c) (.num 1)))]

def emitS (c : Ex) : Gen :=
  .ifz (lnS c) e0S (.ifz (subE (lnS c) (.num 1)) (e1S c) (.ifz (subE (lnS c) (.num 2)) (e2S c)
    (.ifz (subE (lnS c) (.num 3)) (e3S c) (e4S c))))

def splitG : Gen :=
  genCat [.push (addE nMs (sumE (.get 0 (.num 1)) (auxS (.bv 0)))),
    .push (sumE (.get 0 (.num 1)) (wlS (lnS (.bv 0)))),
    .loop (.get 0 (.num 1)) (emitS (.bv 0))]

end Defs

section Gd

open Polynomial

theorem gd_cpS {c : Ex} (hc : c.Gd) : (cpS c).Gd := gd_cposE 0 (gd_num 1) hc

theorem gd_lnS {c : Ex} (hc : c.Gd) : (lnS c).Gd := by unfold lnS; have := gd_cpS hc; gdt

theorem gd_lvS {c j : Ex} (hc : c.Gd) (hj : j.Gd) : (lvS c j).Gd := by
  unfold lvS; have := gd_cpS hc; gdt

theorem gd_lsS {c j : Ex} (hc : c.Gd) (hj : j.Gd) : (lsS c j).Gd := by
  unfold lsS; have := gd_cpS hc; gdt

theorem gd_auxS {c : Ex} (hc : c.Gd) : (auxS c).Gd := by unfold auxS; have := gd_lnS hc; gdt

theorem gd_nMs : nMs.Gd := gd_maxE (by gdt) (gd_num 3)

theorem auxS_le (c : Ex) (L : ℕ → List ℕ) (β : List ℕ) (V : ℕ) (hL : LB L V) :
    (auxS c).sem L β ≤ V := by
  have := le_trans (getD_le_enc (L 0) ((cpS c).sem L β)) (hL 0)
  simp only [auxS, lnS, sem_subE, Ex.sem]
  omega

theorem gd_sumAux {n : Ex} (hn : n.Gd) : (sumE n (auxS (.bv 0))).Gd :=
  gd_sumE hn (gd_auxS (gd_bv 0)) X (fun V L β _ hL i _ a => by
    simpa using auxS_le (.bv 0) L (i :: a :: β) V hL)

theorem gd_offS {c : Ex} (hc : c.Gd) : (offS c).Gd := gd_addE gd_nMs (gd_sumAux hc)

theorem gd_wlS {l : Ex} (hl : l.Gd) : (wlS l).Gd := by unfold wlS; gdt

theorem gd_clG {x y z : Ex × Ex} (h1 : x.1.Gd) (h2 : x.2.Gd) (h3 : y.1.Gd) (h4 : y.2.Gd)
    (h5 : z.1.Gd) (h6 : z.2.Gd) : (clG x y z).Gd := by
  unfold clG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨ggd_push (gd_num 3), ggd_push h1, ggd_push h2, ggd_push h3, ggd_push h4, ggd_push h5,
    ggd_push h6⟩

theorem gd_e0S : e0S.Gd := by
  unfold e0S
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact gd_clG (gd_num _) (gd_num _) (gd_num _)
    (gd_num _) (gd_num _) (gd_num _)

theorem gd_ltS {c : Ex} (hc : c.Gd) (j : ℕ) : (ltS c j).1.Gd ∧ (ltS c j).2.Gd :=
  ⟨gd_lvS hc (gd_num j), gd_lsS hc (gd_num j)⟩

theorem gd_emitS {c : Ex} (hc : c.Gd) : (emitS c).Gd := by
  have l0 := gd_ltS hc 0
  have l1 := gd_ltS hc 1
  have l2 := gd_ltS hc 2
  have hln := gd_lnS hc
  have ha : (sp1a c).Gd := by unfold sp1a; have := gd_lvS hc (gd_num 0); gdt
  have hb : (sp1b c).Gd := by unfold sp1b; have := gd_lvS hc (gd_num 0); gdt
  have h2 : (sp2 c).Gd := by
    unfold sp2; have := gd_lvS hc (gd_num 0); have := gd_lvS hc (gd_num 1); gdt
  have ho := gd_offS hc
  have h1c := gd_lift hc 1
  have h1o := gd_lift ho 1
  have e1 : (e1S c).Gd := by
    unfold e1S
    refine gd_genCat _ ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact gd_clG l0.1 l0.2 ha (gd_num _) hb (gd_num _)
  have e2 : (e2S c).Gd := by
    unfold e2S
    refine gd_genCat _ ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨gd_clG l0.1 l0.2 l1.1 l1.2 h2 (gd_num _), gd_clG l0.1 l0.2 l1.1 l1.2 h2 (gd_num _)⟩
  have e3 : (e3S c).Gd := gd_clG l0.1 l0.2 l1.1 l1.2 l2.1 l2.2
  have e4 : (e4S c).Gd := by
    unfold e4S
    refine gd_genCat _ ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨gd_clG l0.1 l0.2 l1.1 l1.2 ho (gd_num _), ggd_loop (by gdt) (gd_clG (by gdt)
      (gd_num _) (gd_lvS h1c (by gdt)) (gd_lsS h1c (by gdt)) (by gdt) (gd_num _)),
      gd_clG (by gdt) (gd_num _) (gd_lvS hc (by gdt)) (gd_lsS hc (by gdt))
        (gd_lvS hc (by gdt)) (gd_lsS hc (by gdt))⟩
  unfold emitS
  exact ggd_ifz hln gd_e0S (ggd_ifz (by gdt) e1 (ggd_ifz (by gdt) e2 (ggd_ifz (by gdt) e3 e4)))

theorem wlS_le (l : Ex) (L : ℕ → List ℕ) (β : List ℕ) : (wlS l).sem L β ≤ l.sem L β + 8 := by
  simp only [wlS, Ex.sem, sem_subE]
  by_cases h0 : l.sem L β = 0 <;> by_cases h1 : l.sem L β - 1 = 0 <;>
    by_cases h2 : l.sem L β - 2 = 0 <;> by_cases h3 : l.sem L β - 3 = 0 <;>
    simp only [h0, h1, h2, h3, ite_true, ite_false] <;> omega

theorem gd_splitG : splitG.Gd := by
  unfold splitG
  refine gd_genCat _ ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨ggd_push (gd_addE gd_nMs (gd_sumAux (by gdt))), ggd_push (gd_sumE (by gdt)
    (gd_wlS (gd_lnS (gd_bv 0))) (X + 8) (fun V L β _ hL i _ a => ?_)),
    ggd_loop (by gdt) (gd_emitS (gd_bv 0))⟩
  have h1 := wlS_le (lnS (.bv 0)) L (i :: a :: β)
  have h3 : (lnS (.bv 0)).sem L (i :: a :: β) ≤ V := le_trans (getD_le_enc _ _) (hL 0)
  simp only [eval_add, eval_X, eval_ofNat]
  omega

end Gd

section Math

def ofs (m : ℕ) (cs : CNF) (c : ℕ) : ℕ := m + ((cs.take c).map auxCount).sum

theorem foldl_split (cs : CNF) : ∀ (m : ℕ) (A : CNF),
    cs.foldl (fun acc c => (acc.1 + auxCount c, acc.2 ++ splitWide acc.1 c)) (m, A) =
      (m + (cs.map auxCount).sum,
        A ++ (List.range cs.length).flatMap (fun c => splitWide (ofs m cs c) (cs.getD c []))) := by
  induction cs with
  | nil => intro m A; simp
  | cons c0 cs ih =>
      intro m A
      rw [List.foldl_cons, ih]
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map, List.getD_cons_zero, List.getD_cons_succ,
        Prod.mk.injEq]
      refine ⟨by omega, ?_⟩
      simp only [ofs, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
        List.append_assoc]
      congr 2
      apply List.flatMap_congr
      intro c _
      congr 1
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

def wl (k : ℕ) : ℕ := if k = 0 then 8 else if k = 1 then 4 else if k = 2 then 2
  else if k = 3 then 1 else k - 2

theorem splitWide_length (o : ℕ) (c : Clause) : (splitWide o c).length = wl c.length := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rcases rest with _ | ⟨w, rest⟩
    · rfl
    · simp only [splitWide, wl, List.length_cons]
      rw [ite_eq_right (by omega)]
      simp

theorem sum_take_getD {α : Type} (l : List α) (d : α) (f : α → ℕ) (c : ℕ) (hc : c ≤ l.length) :
    ((List.range c).map (fun i => f (l.getD i d))).sum = ((l.take c).map f).sum := by
  have := sum_range_getD (l.take c) d f
  rw [List.length_take, min_eq_left hc] at this
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [List.getD_eq_getElem _ _ (show i < l.length by omega),
    List.getD_eq_getElem _ _ (show i < (l.take c).length by rw [List.length_take]; omega)]
  simp [List.getElem_take]

end Math

section Sem

variable {L : ℕ → List ℕ} {n : ℕ} {cs : CNF}
variable (hL : L 0 = [n] ++ serCNF cs ++ [])
include hL

theorem sp_cnt (β : List ℕ) : (Ex.get 0 (.num 1)).sem L β = cs.length := by
  simp only [Ex.sem, hL]
  exact lay_count [n] [] cs

theorem sp_nM (β : List ℕ) : nMs.sem L β = max n 3 := by
  simp only [nMs, maxE, Ex.sem, sem_leE, hL]
  simp only [List.singleton_append]
  by_cases h : n ≤ 3
  · simp [h]
  · simp [h, max_eq_left (le_of_lt (not_le.mp h))]

theorem sp_facts (c : Ex) (β : List ℕ) (hc : c.sem L β < cs.length) :
    (lnS c).sem L β = cs[c.sem L β].length ∧
    ∀ j < cs[c.sem L β].length, ∀ jx : Ex, jx.sem L β = j →
      (lvS c jx).sem L β = (cs[c.sem L β].getD j (0, true)).1 ∧
      (lsS c jx).sem L β = bitNat (cs[c.sem L β].getD j (0, true)).2 := by
  obtain ⟨f0, f1, f2⟩ := cl_facts hL c β (b := .num 1) rfl hc
  refine ⟨f0, fun j hj jx hjx => ⟨?_, ?_⟩⟩
  · simp only [lvS, cpS, Ex.sem, sem_addE, sem_mulE, hjx]
    rw [← f1 j hj]
    congr 1
    omega
  · simp only [lsS, cpS, Ex.sem, sem_addE, sem_mulE, hjx]
    rw [← f2 j hj]
    congr 1
    omega

theorem sp_facts2 (c : Ex) (β : List ℕ) (cv : ℕ) (hcv : c.sem L β = cv) (hc : cv < cs.length) :
    (lnS c).sem L β = (cs.getD cv []).length ∧
    ∀ j < (cs.getD cv []).length, ∀ jx : Ex, jx.sem L β = j →
      (lvS c jx).sem L β = ((cs.getD cv []).getD j (0, true)).1 ∧
      (lsS c jx).sem L β = bitNat ((cs.getD cv []).getD j (0, true)).2 := by
  subst hcv
  rw [List.getD_eq_getElem _ _ hc]
  exact sp_facts hL c β hc

theorem sp_aux (c : ℕ) (acc : ℕ) (β : List ℕ) (hc : c < cs.length) :
    (auxS (.bv 0)).sem L (c :: acc :: β) = auxCount (cs.getD c []) := by
  have := (sp_facts hL (.bv 0) (c :: acc :: β) (by simpa [Ex.sem] using hc)).1
  simp only [Ex.sem, List.getD_cons_zero] at this
  simp only [auxS, sem_subE, this, auxCount, List.getD_eq_getElem _ _ hc, Ex.sem]

theorem sp_off (c : Ex) (β : List ℕ) (hc : c.sem L β ≤ cs.length) :
    (offS c).sem L β = ofs (max n 3) cs (c.sem L β) := by
  rw [offS, sem_addE, sp_nM hL, sumE_sem _ _ β (fun i => auxCount (cs.getD i [])) (fun i hi a =>
    sp_aux hL i a β (by omega)), sum_take_getD cs [] auxCount _ hc]
  rfl

omit hL in
theorem clG_sem (x y z : Ex × Ex) (β : List ℕ) : (clG x y z).sem L β =
    [3, x.1.sem L β, x.2.sem L β, y.1.sem L β, y.2.sem L β, z.1.sem L β, z.2.sem L β] := by
  simp [clG, sem_genCat, Gen.sem, Ex.sem]

omit hL in
theorem serClause3 (a b c : Lit) :
    serClause [a, b, c] = [3, a.1, bitNat a.2, b.1, bitNat b.2, c.1, bitNat c.2] := by
  simp [serClause]

theorem sp_emit (c : ℕ) (hc : c < cs.length) :
    (emitS (.bv 0)).sem L [c] =
      (splitWide (ofs (max n 3) cs c) (cs.getD c [])).flatMap serClause := by
  have hc' : (Ex.bv 0).sem L [c] < cs.length := by simpa [Ex.sem] using hc
  obtain ⟨hln, hlit⟩ := sp_facts hL (.bv 0) [c] hc'
  have hoff := sp_off hL (.bv 0) [c] (by simp [Ex.sem]; omega)
  simp only [Ex.sem, List.getD_cons_zero] at hln hlit hoff
  rw [List.getD_eq_getElem _ _ hc]
  generalize hcl : cs[c] = cl at hln hlit
  have lit : ∀ j < cl.length, (lvS (.bv 0) (.num j)).sem L [c] = (cl.getD j (0, true)).1 ∧
      (lsS (.bv 0) (.num j)).sem L [c] = bitNat (cl.getD j (0, true)).2 :=
    fun j hj => hlit j hj (.num j) rfl
  set o := ofs (max n 3) cs c
  rcases cl with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp only [emitS, Gen.sem, hln, List.length_nil, ite_true]
    simp [e0S, clG_sem, sem_genCat, Ex.sem, splitWide, fill, serClause, bitNat]
  · obtain ⟨l0, s0⟩ := lit 0 (by simp)
    simp only [emitS, Gen.sem, sem_subE, Ex.sem, hln, List.length_singleton]
    simp only [show ((1 : ℕ) = 0) = False by simp, ite_false,
      ite_true]
    have ha : (sp1a (.bv 0)).sem L [c] = (spares [x]).getD 0 0 := by
      rw [(spares_one x).1]
      simp only [sp1a, Ex.sem] at l0 ⊢
      rw [l0]
      rfl
    have hb : (sp1b (.bv 0)).sem L [c] = (spares [x]).getD 1 0 := by
      rw [(spares_one x).2]
      simp only [sp1b, Ex.sem, sem_leE] at l0 ⊢
      rw [l0]
      simp only [List.getD_cons_zero]
      by_cases h : x.1 ≤ 1 <;> simp [h]
    simp only [e1S, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, clG_sem,
      ltS, l0, s0, ha, hb, Ex.sem]
    simp [splitWide, fill, serClause3, bitNat]
  · obtain ⟨l0, s0⟩ := lit 0 (by simp)
    obtain ⟨l1, s1⟩ := lit 1 (by simp)
    simp only [emitS, Gen.sem, sem_subE, Ex.sem, hln, List.length_cons, List.length_nil]
    simp only [show ((0 + 1 + 1 : ℕ) = 0) = False by simp, ite_false,
      show (0 + 1 + 1 - 1 = 0) = False by simp,
      ite_true]
    have ha : (sp2 (.bv 0)).sem L [c] = (spares [x, y]).getD 0 0 := by
      rw [List.getD_eq_getElem?_getD, spares_two]
      simp only [sp2, Ex.sem, sem_addE, sem_eqE, l0, l1, List.getD_cons_zero,
        List.getD_cons_succ, spareVal]
    simp only [e2S, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil, clG_sem,
      ltS, l0, s0, l1, s1, ha, Ex.sem]
    simp [splitWide, fill, serClause3, bitNat]
  · rcases rest with _ | ⟨w, rest⟩
    · obtain ⟨l0, s0⟩ := lit 0 (by simp)
      obtain ⟨l1, s1⟩ := lit 1 (by simp)
      obtain ⟨l2, s2⟩ := lit 2 (by simp)
      simp only [emitS, Gen.sem, sem_subE, Ex.sem, hln, List.length_cons, List.length_nil]
      simp only [show ((0 + 1 + 1 + 1 : ℕ) = 0) = False by simp, ite_false,
        show (0 + 1 + 1 + 1 - 1 = 0) = False by simp,
        show (0 + 1 + 1 + 1 - 2 = 0) = False by simp,
        ite_true]
      simp only [e3S, clG_sem, ltS, l0, s0, l1, s1, l2, s2]
      simp [splitWide, fill, serClause3]
    · set cl := x :: y :: z :: w :: rest with hcl'
      have hk : 4 ≤ cl.length := by simp [hcl']
      have e4 : (emitS (.bv 0)).sem L [c] = (e4S (.bv 0)).sem L [c] := by
        simp only [emitS, Gen.sem, sem_subE, Ex.sem, hln]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [e4]
      obtain ⟨l0, s0⟩ := lit 0 (by omega)
      obtain ⟨l1, s1⟩ := lit 1 (by omega)
      have hmid : ∀ r < cl.length - 4, ∀ β', β' = [r, c] →
          (lvS (lift 1 (.bv 0)) (addE (.bv 0) (.num 2))).sem L β' =
            (cl.getD (r + 2) (0, true)).1 ∧
          (lsS (lift 1 (.bv 0)) (addE (.bv 0) (.num 2))).sem L β' =
            bitNat (cl.getD (r + 2) (0, true)).2 := by
        intro r hr β' hβ'
        subst hβ'
        have hf := (sp_facts2 hL (lift 1 (.bv 0)) [r, c] c (by simp [sem_lift1, Ex.sem]) hc).2
        have hgd : cs.getD c [] = cl := by rw [List.getD_eq_getElem _ _ hc]; exact hcl
        rw [hgd] at hf
        exact hf (r + 2) (by omega) _ (by simp [Ex.sem])
      have hlast : ∀ t, t < cl.length →
          (lvS (.bv 0) (subE (lnS (.bv 0)) (.num (cl.length - t)))).sem L [c] =
            (cl.getD t (0, true)).1 ∧
          (lsS (.bv 0) (subE (lnS (.bv 0)) (.num (cl.length - t)))).sem L [c] =
            bitNat (cl.getD t (0, true)).2 := by
        intro t ht
        exact hlit t ht _ (by simp [Ex.sem, hln]; omega)
      obtain ⟨la, sa⟩ := hlast (cl.length - 2) (by omega)
      obtain ⟨lb, sb⟩ := hlast (cl.length - 1) (by omega)
      rw [show cl.length - (cl.length - 2) = 2 by omega] at la sa
      rw [show cl.length - (cl.length - 1) = 1 by omega] at lb sb
      simp only [e4S, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        clG_sem, ltS, l0, s0, l1, s1, hoff, la, sa, lb, sb, Gen.sem, Ex.sem, sem_addE,
        sem_subE, hln, sem_lift1]
      rw [splitWide, ite_eq_right (by omega)]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
        serClause3, List.flatMap_nil, List.append_nil]
      have hm : (List.range (cl.length - 4)).flatMap (fun i => [3, o + [i, c].getD 0 0, 0,
          (lvS (lift 1 (.bv 0)) (addE (.bv 0) (.num 2))).sem L [i, c],
          (lsS (lift 1 (.bv 0)) (addE (.bv 0) (.num 2))).sem L [i, c], o + [i, c].getD 0 0 + 1,
          1]) = (List.range (cl.length - 4)).flatMap (fun a => [3, o + a, bitNat false,
            (cl.getD (a + 2) (0, true)).1, bitNat (cl.getD (a + 2) (0, true)).2, o + a + 1,
            bitNat true]) := by
        apply List.flatMap_congr
        intro r hr
        rw [List.mem_range] at hr
        obtain ⟨m1, m2⟩ := hmid r hr [r, c] rfl
        rw [m1, m2]
        rfl
      rw [hm]
      rfl

end Sem

theorem wlS_sem (l : Ex) (L : ℕ → List ℕ) (β : List ℕ) : (wlS l).sem L β = wl (l.sem L β) := by
  simp only [wlS, Ex.sem, sem_subE, wl]
  obtain ⟨k, hk⟩ : ∃ k, l.sem L β = k := ⟨_, rfl⟩
  simp only [hk]
  rcases k with _ | _ | _ | _ | k <;> simp

theorem split_sem (n : ℕ) (cs : CNF) :
    splitG.sem (inL (n :: serCNF cs)) [] =
      (splitFold (max n 3) cs).1 :: serCNF (splitFold (max n 3) cs).2 := by
  have hL : inL (n :: serCNF cs) 0 = [n] ++ serCNF cs ++ [] := by simp [inL]
  have hcnt := sp_cnt hL
  rw [splitFold, foldl_split]
  simp only [splitG, sem_genCat, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Gen.sem, sem_addE, sp_nM hL, hcnt, List.nil_append]
  rw [sumE_sem _ _ [] (fun c => auxCount (cs.getD c [])) (fun c hc a => by
    rw [hcnt] at hc
    exact sp_aux hL c a [] hc), hcnt, sumE_sem _ _ [] (fun c => wl (cs.getD c []).length)
      (fun c hc a => by
        rw [hcnt] at hc
        rw [wlS_sem]
        have := (sp_facts2 hL (.bv 0) (c :: a :: []) c rfl hc).1
        rw [this]), hcnt, sum_range_getD cs [] auxCount,
    ]
  have hem : (List.range cs.length).flatMap (fun c => (emitS (.bv 0)).sem
      (inL (n :: serCNF cs)) [c]) = (List.range cs.length).flatMap (fun c =>
        (splitWide (ofs (max n 3) cs c) (cs.getD c [])).flatMap serClause) := by
    apply List.flatMap_congr
    intro c hc
    rw [List.mem_range] at hc
    exact sp_emit hL c hc
  rw [hem, serCNF, List.flatMap_assoc, List.length_flatMap]
  simp only [List.singleton_append]
  congr 2
  congr 1
  apply List.map_congr_left
  intro c _
  rw [splitWide_length]

theorem split_poly : SplitPoly :=
  PolyMap.of_gd splitG gd_splitG (fun p => split_sem p.1 p.2)

end B0016.Poly
