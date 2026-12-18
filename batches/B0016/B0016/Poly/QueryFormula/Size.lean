module

public import B0016.Poly.QueryFormula.Phase

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016 Polynomial

macro "gdt" : tactic =>
  `(tactic| repeat' (first
    | assumption
    | exact gd_num _
    | exact gd_bv _
    | exact gd_len _
    | apply gd_addE
    | apply gd_subE
    | apply gd_mulE
    | apply gd_pairE
    | apply gd_leE
    | apply gd_ltE
    | apply gd_eqE
    | apply gd_minE
    | apply gd_notE
    | apply gd_divE
    | apply gd_modE
    | apply gd_cpowE
    | apply gd_bitE
    | apply gd_lift
    | apply gd_get
    | apply gd_idx
    | apply gd_ifz
    | apply gd_bin
    | apply_assumption))

macro "okt" : tactic =>
  `(tactic| (simp only [instr1D, CellD.Ok, GuardD.Ok, alwaysD, SrcD.Ok, DefD.Ok, orDD, andDD,
    LitD.Ok, NodeD.Ok, oneLD, zeroLD, indOutD, fstOutD, sndOutD, hotOutD, kFE, φSE, aSE,
    List.forall_mem_cons,
    List.forall_mem_nil, and_true, true_and, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq]; (repeat' apply And.intro) <;> (try trivial) <;> gdt))

theorem ParGd.gdE {p : Par} (hp : ParGd p) :
    p.S.Gd ∧ p.N.Gd ∧ p.M.Gd ∧ p.P.Gd ∧ p.dg.Gd ∧ p.sd.Gd ∧ p.l2.Gd ∧ p.m2.Gd ∧ p.cc.Gd ∧
      p.n1.Gd :=
  ⟨hp.gS, hp.gN, hp.gM, hp.gP, hp.dg, hp.sd, hp.l2, hp.m2, hp.cc, hp.n1⟩

theorem gd_posE {b c : Ex} (hb : b.Gd) (hc : c.Gd) : (posE b c).Gd := by
  have hzr : (addE (gOffE b) (.num 1)).Gd := by unfold gOffE; gdt
  refine gd_fold hc hzr (by gdt) ?_
  obtain ⟨pc, hpc⟩ := hc.bound
  obtain ⟨pz, hpz⟩ := hzr.bound
  refine ⟨pz + pc * (1 + 2 * X), fun V L β hβ hL => ?_⟩
  have h1 := hpz V L β hβ hL
  have h2 := hpc V L β hβ hL
  generalize (addE (gOffE b) (.num 1)).sem L β = z0 at h1 ⊢
  generalize c.sem L β = n0 at h2 ⊢
  refine ⟨fun i a => a ≤ z0 + (n0 - i) * (1 + 2 * V), by simp, fun i a h => ?_,
    fun i hi a ha => ?_⟩
  · have : (n0 - i) * (1 + 2 * V) ≤ pc.eval V * (1 + 2 * V) :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_one]
    omega
  · simp only [Ex.sem, sem_addE, sem_mulE, List.getD_cons_succ, List.getD_cons_zero]
    have hg : (L 0).getD a 0 ≤ V := le_trans (getD_le_enc _ _) (hL 0)
    have e1 : n0 - i = (n0 - (i + 1)) + 1 := by omega
    rw [e1, Nat.add_mul, one_mul]
    omega

theorem parAt_gd {b : Ex} (hb : b.Gd) : ParGd (parAt b) := by
  refine ⟨by simp only [parAt]; gdt, by simp only [parAt]; gdt, by simp only [parAt, gOffE]; gdt,
    by simp only [parAt]; gdt, fun c j hc => ?_, fun c j hc => ?_⟩
  · have := gd_posE hb hc
    simp only [parAt, litV]
    gdt
  · have := gd_posE hb hc
    simp only [parAt, litS]
    gdt

theorem gd_kSE {p : Par} (hp : ParGd p) {G : Ex} (hG : G.Gd) : (kSE p G).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  refine gd_fold gm2 (gd_num 0) (by unfold φSE aSE; gdt) ?_
  obtain ⟨pm, hpm⟩ := gm2.bound
  refine ⟨pm, fun V L β hβ hL => ⟨fun i a => a ≤ p.m2.sem L β - i, by simp [Ex.sem],
    fun i a h => ?_,
    fun i hi a ha => ?_⟩⟩
  · have := hpm V L β hβ hL
    omega
  · simp only [sem_addE, sem_ltE, Ex.sem, List.getD_cons_succ, List.getD_cons_zero]
    split_ifs <;> omega

theorem defClausesD_ok {o : NodeD} {d : DefD} (ho : o.Ok) (hd : d.Ok) :
    ∀ cl ∈ defClausesD o d, ∀ l ∈ cl, l.Ok := by
  cases d with
  | maj u v w =>
      obtain ⟨hu, hv, hw⟩ := hd
      simp only [defClausesD, majPairD, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false]
      rintro cl (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) l hl <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;>
        first | exact hu | exact hv | exact hw | exact ⟨ho, gd_num _⟩ |
          exact ⟨hu.1, gd_notE hu.2⟩ | exact ⟨hv.1, gd_notE hv.2⟩ | exact ⟨hw.1, gd_notE hw.2⟩
  | copy u sp =>
      obtain ⟨hu, hs⟩ := hd
      simp only [defClausesD, List.mem_cons, List.mem_nil_iff, or_false]
      rintro cl (rfl | rfl | rfl | rfl) l hl <;>
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl <;>
        rcases hl with rfl | rfl | rfl <;>
        first | exact hu | exact ⟨ho, gd_num _⟩ | exact ⟨hs, gd_num _⟩ |
          exact ⟨hu.1, gd_notE hu.2⟩

theorem hgd_nodeH : HGd nodeH := fun c hc => ggd_push (NodeD.gd_code c.1 hc.1)

theorem gd_bitOf {b : Ex} (hb : b.Gd) : (bitOf b).Gd := gd_ifz hb (gd_num _) (gd_num _)

theorem hgd_bodyH {ix : Ex → Ex} {gw : GuardD → Ex} (hix : ∀ e, e.Gd → (ix e).Gd)
    (hgw : ∀ g, g.Ok → (gw g).Gd) : HGd (bodyH ix gw) := by
  intro c hc
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_map] at hg
  obtain ⟨a, ha, rfl⟩ := hg
  refine gd_genCat _ (fun g hg => ?_)
  simp only [List.mem_map] at hg
  obtain ⟨cl, hcl, rfl⟩ := hg
  have hl := defClausesD_ok hc.1 (hc.2 a ha).2 cl hcl
  refine ggd_app (ggd_push (gd_num _)) (ggd_app (gd_genCat _ (fun g hg => ?_))
    (ggd_push (hgw _ (hc.2 a ha).1)))
  simp only [List.mem_map] at hg
  obtain ⟨l, hl', rfl⟩ := hg
  exact ggd_app (ggd_push (hix _ (NodeD.gd_code _ (hl l hl').1)))
    (ggd_push (gd_bitOf (hl l hl').2))

theorem gd_genCat_cons {g : Gen} {gs : List Gen} (hg : g.Gd) (hgs : (genCat gs).Gd) :
    (genCat (g :: gs)).Gd := ggd_app hg hgs

theorem gd_genCat_nil : (genCat []).Gd := ggd_nil

theorem gd_chainG {len : Ex} {nm : Ex → NodeD} {el : Ex → LitD} {op : LitD → LitD → DefD}
    {h : CellD → Gen} (hlen : len.Gd) (hh : HGd h)
    (hc : (instr1D (nm (.bv 0)) (op (.ite (.bv 0) (el (.num 0)).1 (nm (subE (.bv 0) (.num 1))),
        .ifz (.bv 0) (el (.num 0)).2 (.num 1)) (el (addE (.bv 0) (.num 1))))).Ok) :
    (chainG len nm el op h).Gd :=
  ggd_loop (gd_subE hlen (gd_num 1)) (hh _ hc)

section Blocks

variable {p : Par} (hp : ParGd p) {h : CellD → Gen} (hh : HGd h)

include hp hh

theorem gd_clauseG : (clauseG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  have gv := hp.gv
  have gs := hp.gs
  exact ggd_loop gM (hh _ (by okt))

theorem gd_chainBlockG : (chainBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  refine ggd_loop gdg (ggd_app (hh _ (by okt)) (ggd_loop gn1 ?_))
  exact gd_genCat_cons (hh _ (by okt)) (gd_genCat_cons (hh _ (by okt))
    (gd_genCat_cons (hh _ (by okt)) gd_genCat_nil))

theorem gd_indBlockG : (indBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  exact ggd_loop gm2 (gd_chainG gl2 hh (by okt))

theorem gd_hotBlockG : (hotBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  exact ggd_loop (gd_num 4) (ggd_loop gsd (gd_chainG gS hh (by okt)))

theorem gd_vtxBlockG : (vtxBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  exact ggd_loop (gd_addE gsd (gd_num 1)) (ggd_loop gsd (ggd_loop gsd (hh _ (by okt))))

theorem gd_groupBlockG : (groupBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  have gk : ∀ G : Ex, G.Gd → (kSE p G).Gd := fun G hG => gd_kSE hp hG
  refine ggd_loop (gd_addE gsd (gd_num 1)) (ggd_app (gd_chainG (by unfold kFE; gdt) hh ?_)
    (gd_chainG (gk _ (gd_bv 0)) hh ?_))
  · okt
  · okt

theorem gd_selBlockG : (selBlockG p h).Gd := by
  obtain ⟨gS, gN, gM, gP, gdg, gsd, gl2, gm2, gcc, gn1⟩ := hp.gdE
  have gk : ∀ G : Ex, G.Gd → (kSE p G).Gd := fun G hG => gd_kSE hp hG
  refine ggd_loop (gd_num 2) (ggd_loop (gd_addE gsd (gd_num 1)) (ggd_loop gsd ?_))
  refine gd_genCat_cons (hh _ ?_) (gd_genCat_cons (hh _ ?_) (gd_genCat_cons (hh _ ?_)
    gd_genCat_nil))
  · okt
  · okt
  · okt

theorem gd_coreG : (coreG p h).Gd :=
  gd_genCat_cons (gd_clauseG hp hh) (gd_genCat_cons (gd_chainBlockG hp hh)
    (gd_genCat_cons (gd_indBlockG hp hh) (gd_genCat_cons (gd_groupBlockG hp hh)
      (gd_genCat_cons (gd_hotBlockG hp hh) (gd_genCat_cons (gd_selBlockG hp hh)
        (gd_genCat_cons (gd_vtxBlockG hp hh) gd_genCat_nil))))))

end Blocks

theorem gd_entryG {ix : Ex → Ex} {gw : GuardD → Ex} (hix : ∀ e, e.Gd → (ix e).Gd)
    (hgw : ∀ g, g.Ok → (gw g).Gd) {cl : List LitD} (hcl : ∀ l ∈ cl, l.Ok) {g : GuardD}
    (hg : g.Ok) : (entryG ix gw cl g).Gd := by
  refine ggd_app (ggd_push (gd_num _)) (ggd_app (gd_genCat _ (fun g' hg' => ?_))
    (ggd_push (hgw _ hg)))
  simp only [List.mem_map] at hg'
  obtain ⟨l, hl', rfl⟩ := hg'
  exact ggd_app (ggd_push (hix _ (NodeD.gd_code _ (hcl l hl').1)))
    (ggd_push (gd_bitOf (hcl l hl').2))

theorem gd_genA : genA.Gd := by
  have hp := parAt_gd (gd_num 0)
  have gN := hp.gN
  exact gd_genCat_cons (ggd_loop gN (ggd_push (by gdt))) (gd_genCat_cons
    (ggd_push (NodeD.gd_code _ trivial)) (gd_genCat_cons (gd_coreG hp hgd_nodeH)
      (gd_genCat_cons (ggd_loop (gd_len 0) (ggd_push (by gdt))) (gd_genCat_cons
        (ggd_push (gd_len 0)) gd_genCat_nil))))

theorem gd_N0E : N0E.Gd :=
  gd_subE (gd_subE (gd_len 0) (gd_num 1)) (gd_get 0 (gd_subE (gd_len 0) (gd_num 1)))

theorem gd_padE : padE.Gd := gd_ifz (gd_modE gd_N0E (gd_num 2)) (gd_num 1) (gd_num 0)

theorem gd_NfE : NfE.Gd := gd_addE gd_N0E gd_padE

theorem gd_ixB : ∀ e, e.Gd → (ixB e).Gd := fun _ he =>
  gd_ifz (gd_ltE (gd_idx 0 he) gd_N0E)
    (gd_ifz (gd_mulE (gd_eqE he (NodeD.gd_code .pad trivial)) gd_padE) gd_NfE gd_N0E)
    (gd_idx 0 he)

theorem gd_pB : ParGd pB := parAt_gd gd_N0E

theorem gd_npE : npE.Gd := gd_get 0 (gd_addE gd_N0E (gd_num 4))

theorem gd_nsE : nsE.Gd := gd_get 0 (gd_addE (gd_addE gd_N0E (gd_num 5)) gd_npE)

theorem gd_wnE : wnE.Gd := gd_get 0 (gd_addE gd_N0E (gd_num 3))

theorem gd_srcPosE : ∀ src : SrcD, src.Ok → (srcPosE src).Gd
  | .one, _ => gd_num _
  | .coef _ _, ⟨hl, hk⟩ => gd_ifz (gd_ltE hl gd_pB.gN) (gd_num _)
      (gd_ifz (gd_ltE hk gd_pB.dg) (gd_num _)
        (gd_addE (gd_addE (gd_num _) (gd_mulE hl gd_pB.dg)) hk))
  | .pin _, hq => gd_ifz (gd_ltE hq gd_npE) (gd_num _)
      (gd_addE (gd_addE (gd_num _) (gd_mulE gd_pB.gN gd_pB.dg)) hq)
  | .tab _, hj => gd_ifz (gd_ltE hj gd_pB.gP) (gd_num _)
      (gd_addE (gd_addE (gd_addE (gd_num _) (gd_mulE gd_pB.gN gd_pB.dg)) gd_npE) hj)

theorem gd_srcE {i : Ex} (hi : i.Gd) : (srcE i).Gd :=
  gd_ifz (gd_ltE hi gd_nsE) (gd_num _)
    (gd_get 0 (gd_addE (gd_addE (gd_addE gd_N0E (gd_num 6)) gd_npE) hi))

theorem gd_gwB : ∀ g, g.Ok → (gwB g).Gd := fun _ hg =>
  gd_ifz hg.2 (gd_addE gd_wnE (gd_srcPosE _ hg.1)) (gd_srcE (gd_srcPosE _ hg.1))

theorem gd_litV {b c : Ex} (hb : b.Gd) (hc : c.Gd) (j : ℕ) : (litV b c j).Gd :=
  gd_ifz (gd_ltE (gd_num _) (gd_get 0 (gd_posE hb hc))) (gd_num _)
    (gd_get 0 (gd_addE (gd_posE hb hc) (gd_num _)))

theorem gd_litS {b c : Ex} (hb : b.Gd) (hc : c.Gd) (j : ℕ) : (litS b c j).Gd :=
  gd_ifz (gd_ltE (gd_num _) (gd_get 0 (gd_posE hb hc))) (gd_num _)
    (gd_get 0 (gd_addE (gd_posE hb hc) (gd_num _)))

theorem gd_genB : genB.Gd := by
  have hp := gd_pB
  have hb : HGd (bodyH ixB gwB) := hgd_bodyH gd_ixB gd_gwB
  have hv0 : (pB.cv (.bv 0) 2).Gd := gd_litV gd_N0E (gd_bv 0) 2
  have hs0 : (pB.cs (.bv 0) 2).Gd := gd_litS gd_N0E (gd_bv 0) 2
  refine gd_genCat_cons (gd_coreG hp hb) (gd_genCat_cons ?_ (gd_genCat_cons ?_
    (gd_genCat_cons ?_ (gd_genCat_cons ?_ (gd_genCat_cons (ggd_push gd_NfE) gd_genCat_nil)))))
  · refine ggd_ifz gd_padE ggd_nil (hb _ ?_)
    refine ⟨trivial, fun a ha => ?_⟩
    simp only [padD, instr1D, List.mem_cons, List.mem_nil_iff, or_false] at ha
    subst ha
    exact ⟨⟨trivial, gd_num _⟩, ⟨⟨trivial, gd_num _⟩, gd_num _⟩⟩
  · refine ggd_loop hp.gM (gd_genCat_cons (gd_entryG gd_ixB gd_gwB ?_ ?_)
      (gd_genCat_cons (gd_entryG gd_ixB gd_gwB ?_ ?_) gd_genCat_nil))
    · simp [LitD.Ok, NodeD.Ok, gd_bv, gd_num, hv0, hs0]
    · exact ⟨trivial, gd_num _⟩
    · simp [LitD.Ok, NodeD.Ok, gd_bv, gd_num, hv0, gd_notE hs0]
    · exact ⟨trivial, gd_num _⟩
  · have hpin : (pinE (.bv 0)).Gd := gd_get 0 (gd_addE (gd_addE gd_N0E (gd_num 5)) (gd_bv 0))
    refine ggd_loop gd_npE (gd_genCat _ (fun g hg => ?_))
    simp only [List.mem_append, List.mem_map] at hg
    have ho : NodeD.Ok (.var (pinE (.bv 0))) := hpin
    have hacc : NodeD.Ok (.acc (.num 0) (.num 0)) := ⟨gd_num _, gd_num _⟩
    rcases hg with ⟨cl, hcl, rfl⟩ | ⟨cl, hcl, rfl⟩
    · exact gd_entryG gd_ixB gd_gwB (defClausesD_ok (d := .copy zeroLD _) ho
        ⟨⟨trivial, gd_num _⟩, hacc⟩ cl hcl) ⟨gd_bv 0, gd_num _⟩
    · exact gd_entryG gd_ixB gd_gwB (defClausesD_ok (d := .copy oneLD _) ho
        ⟨⟨trivial, gd_num _⟩, hacc⟩ cl hcl) ⟨gd_bv 0, gd_num _⟩
  · have hdp : ∀ k, (divPow k).Gd := fun k => gd_modE (gd_divE (gd_bv 0) (hp.two
      (gd_subE (gd_mulE (gd_num _) hp.gS) (gd_num _)))) hp.sd
    have hA : endAD.Ok := ⟨gd_modE (gd_modE (gd_bv 0) hp.m2) hp.cc, hdp 2, hdp 3⟩
    have hB : endBD.Ok := ⟨gd_modE (gd_addE (gd_addE (gd_modE (gd_modE (gd_bv 0) hp.m2) hp.cc)
      (gd_num _)) (gd_divE (gd_modE (gd_bv 0) hp.m2) hp.cc)) hp.cc, hdp 4, hdp 5⟩
    refine ggd_loop hp.gP (gd_genCat_cons (gd_entryG gd_ixB gd_gwB ?_ ⟨gd_bv 0, gd_num _⟩)
      (gd_genCat_cons (gd_entryG gd_ixB gd_gwB ?_ ⟨gd_bv 0, gd_num _⟩) gd_genCat_nil))
    · simp [LitD.Ok, NodeD.Ok, gd_num, hA, hB]
    · simp [LitD.Ok, NodeD.Ok, gd_num, hA, hB]

theorem gd_genC : genC.Gd := by
  unfold genC
  exact gd_genCat_cons (ggd_push (gd_num _)) (gd_genCat_cons (ggd_push (by gdt))
    (gd_genCat_cons (ggd_push (by gdt)) (gd_genCat_cons (ggd_loop (by gdt) (ggd_push (by gdt)))
      gd_genCat_nil)))

end B0016.Poly
