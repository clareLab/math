module

public import B0064.Binary.Construction
public import B0040.Reduction.GroupAlgebra

@[expose] public section

namespace B0064

open B0040

open scoped commutatorElement

inductive BinaryCoord (P : FinPres) (w : Word P.n) where
  | r (i : Fin 2)
  | c (j : Fin 2)
  | s
  | t
  | h (g : BinaryGadget P w)
  deriving DecidableEq, Fintype

variable {P : FinPres} {w : Word P.n} {Q : Type} [Group Q]

def binaryStart : Side → Fin 4 → BinaryCoord P w
  | .L, k => .r (sIdx k)
  | .R, k => .c (eIdx k)

def binaryEnd : Side → Fin 4 → BinaryCoord P w
  | .L, k => .r (eIdx k)
  | .R, k => .c (sIdx k)

noncomputable def binaryTw (q : P.Grp →* Q) (b : Word P.n) : KQ 2 Q :=
  ((tw (p := 2) q b : (KQ 2 Q)ˣ) : KQ 2 Q)

noncomputable def binaryChainCoef (q : P.Grp →* Q) (l : P.Letter) (k : Fin 4) : KQ 2 Q :=
  if k.val = 2 then binaryTw q [l]
  else if k.val = 3 then (((tw (p := 2) q [l])⁻¹ : (KQ 2 Q)ˣ) : KQ 2 Q) else 1

noncomputable def binaryPrefMatrix (q : P.Grp →* Q) (x : PrefVar P w) :
    GL (BinaryCoord P w) (KQ 2 Q) :=
  xg (.r x.i) (.c x.j) (binaryTw q x.b.1)

noncomputable def binaryChainMatrix (q : P.Grp →* Q) (σ : Side) (c : P.Letter × Fin 4) :
    GL (BinaryCoord P w) (KQ 2 Q) :=
  xg (binaryStart σ c.2) (binaryEnd σ c.2) (binaryChainCoef q c.1 c.2)

def gadgetA : BinaryGadget P w → BinaryCoord P w
  | .chain (.left _ k) => binaryStart .L k
  | .chain (.right _ _) => .r 0
  | .endpt _ _ => .s

def gadgetB : BinaryGadget P w → BinaryCoord P w
  | .chain (.left _ k) => binaryEnd .L k
  | .chain (.right _ k) => binaryStart .R k
  | .endpt _ k => if k.val = 0 then .r 0 else .c 0

def gadgetC : BinaryGadget P w → BinaryCoord P w
  | .chain (.left _ _) => .c 0
  | .chain (.right _ k) => binaryEnd .R k
  | .endpt _ k => if k.val = 0 then .c 0 else .t

noncomputable def gadgetU (q : P.Grp →* Q) : BinaryGadget P w → KQ 2 Q
  | .chain (.left l k) => binaryChainCoef q l k
  | .chain (.right d k) => binaryTw q (CInst.right d k).incoming.b.1
  | .endpt β k => if k.val = 0 then 1 else binaryTw q (P.endPref w β).1

noncomputable def gadgetV (q : P.Grp →* Q) : BinaryGadget P w → KQ 2 Q
  | .chain (.left l k) => binaryTw q (CInst.left (w := w) l k).incoming.b.1
  | .chain (.right d k) => binaryChainCoef q (d.1.1.getLast d.2) k
  | .endpt β k => if k.val = 0 then binaryTw q (P.endPref w β).1 else 1

noncomputable def binaryAssign (q : P.Grp →* Q) :
    BinaryVar P w → GL (BinaryCoord P w) (KQ 2 Q)
  | .pref x => binaryPrefMatrix q x
  | .lc xx => binaryPrefMatrix q xx.1.1 * binaryPrefMatrix q xx.1.2
  | .chain σ c => binaryChainMatrix q σ c
  | .fx ι => binaryChainMatrix q ι.side (chainIndex ι) * binaryPrefMatrix q ι.fixed
  | .lr c c' => binaryChainMatrix q .L c * binaryChainMatrix q .R c'
  | .endv i => if i.val = 0 then xg .s (.r 0) 1 else xg (.c 0) .t 1
  | .mid β => xg .s (.c 0) (binaryTw q (P.endPref w β).1)
  | .endpt β => xg .s .t (binaryTw q (P.endPref w β).1)
  | .gadget g i => gadgetAssignment (xg (gadgetA g) (gadgetB g) (gadgetU q g))
      (xg (gadgetA g) (.h g) (gadgetU q g)) (xg (gadgetB g) (gadgetC g) (gadgetV q g))
      (xg (.h g) (gadgetC g) (gadgetV q g)) i

noncomputable def binaryJ (q : P.Grp →* Q) : GL (BinaryCoord P w) (KQ 2 Q) :=
  xg .s .t (binaryTw q w + 1)

theorem binaryTw_nil (q : P.Grp →* Q) : binaryTw q ([] : Word P.n) = 1 := by
  rw [binaryTw, tw_nil, Units.val_one]

theorem binaryTw_rel (q : P.Grp →* Q) {r : Word P.n} (hr : r ∈ P.relWords) :
    binaryTw q r = 1 := by
  rw [binaryTw, tw_rel q hr, Units.val_one]

theorem one_add_one_KQ : (1 : KQ 2 Q) + 1 = 0 := by
  rw [← two_nsmul, nsmul_p_KQ]

theorem gadget_letters (q : P.Grp →* Q) (g : BinaryGadget P w) :
    binaryAssign q (gadgetLetters g 0) = xg (gadgetA g) (gadgetB g) (gadgetU q g) ∧
    binaryAssign q (gadgetLetters g 1) = xg (gadgetB g) (gadgetC g) (gadgetV q g) ∧
    binaryAssign q (gadgetLetters g 2) =
      xg (gadgetA g) (gadgetC g) (gadgetU q g * gadgetV q g) := by
  cases g with
  | chain ι =>
    cases ι with
    | left l k =>
      have hl : (((tw (p := 2) q [l])⁻¹ : (KQ 2 Q)ˣ) : KQ 2 Q) * binaryTw q [l] = 1 := by
        rw [binaryTw, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      fin_cases k <;>
        simp [gadgetLetters, binaryAssign, binaryPrefMatrix, binaryChainMatrix, chainIndex,
          gadgetA, gadgetB, gadgetC, gadgetU, gadgetV, binaryStart, binaryEnd, binaryChainCoef,
          CInst.incoming, CInst.fixed, CInst.idx, CInst.side, CInst.src, CInst.tgt,
          CInst.vPrefVar, CInst.letter, FinPres.nilPref, binaryTw_nil, sIdx, eIdx, hl]
    | right d k =>
      have ht : tw (p := 2) q d.1.1 = tw q d.1.1.dropLast * tw q [d.1.1.getLast d.2] := by
        rw [← tw_append, List.dropLast_concat_getLast]
      have hd : binaryTw q d.1.1 =
          binaryTw q d.1.1.dropLast * binaryTw q [d.1.1.getLast d.2] := by
        rw [binaryTw, binaryTw, binaryTw, ht, Units.val_mul]
      have hd' : binaryTw q d.1.1.dropLast * binaryTw q [d.1.1.getLast d.2] *
          (((tw (p := 2) q [d.1.1.getLast d.2])⁻¹ : (KQ 2 Q)ˣ) : KQ 2 Q) =
            binaryTw q d.1.1.dropLast := by
        rw [binaryTw, binaryTw, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          mul_one]
      fin_cases k <;>
        simp [gadgetLetters, binaryAssign, binaryPrefMatrix, binaryChainMatrix, chainIndex,
          gadgetA, gadgetB, gadgetC, gadgetU, gadgetV, binaryStart, binaryEnd, binaryChainCoef,
          CInst.incoming, CInst.fixed, CInst.idx, CInst.side, CInst.src, CInst.tgt,
          CInst.vPrefVar, CInst.letter, sIdx, eIdx, hd, hd']
  | endpt β k =>
    fin_cases k <;>
      simp [gadgetLetters, binaryAssign, binaryPrefMatrix, gadgetA, gadgetB, gadgetC, gadgetU,
        gadgetV]

theorem gadget_coords (g : BinaryGadget P w) :
    gadgetA g ≠ gadgetB g ∧ gadgetB g ≠ gadgetC g ∧ gadgetA g ≠ gadgetC g ∧
    gadgetA g ≠ .h g ∧ gadgetB g ≠ .h g ∧ gadgetC g ≠ .h g ∧
    gadgetB g ≠ .s ∧ gadgetC g ≠ .s ∧ .t ≠ gadgetA g ∧ .t ≠ gadgetB g := by
  cases g with
  | chain ι =>
    cases ι with
    | left l k => fin_cases k <;> simp [gadgetA, gadgetB, gadgetC, binaryStart, binaryEnd, sIdx,
        eIdx]
    | right d k => fin_cases k <;> simp [gadgetA, gadgetB, gadgetC, binaryStart, binaryEnd, sIdx,
        eIdx]
  | endpt β k => fin_cases k <;> simp [gadgetA, gadgetB, gadgetC]

theorem gadget_rows_xg {D : Type*} [Fintype D] [DecidableEq D] {a b c h : D} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hah : a ≠ h) (hbh : b ≠ h) (hch : c ≠ h) (u v : KQ 2 Q) :
    (∀ i, gadgetAssignment (xg a b u) (xg a h u) (xg b c v) (xg h c v) i ^ 2 = 1) ∧
      ∀ t, (∀ x ∈ gadgetValues (xg a b u) (xg b c v) (xg a c (u * v))
          (gadgetAssignment (xg a b u) (xg a h u) (xg b c v) (xg h c v)) t,
        ∀ y ∈ gadgetValues (xg a b u) (xg b c v) (xg a c (u * v))
          (gadgetAssignment (xg a b u) (xg a h u) (xg b c v) (xg h c v)) t, Commute x y) ∧
      (gadgetValues (xg a b u) (xg b c v) (xg a c (u * v))
          (gadgetAssignment (xg a b u) (xg a h u) (xg b c v) (xg h c v)) t).prod = 1 := by
  have hc1 : ⁅xg a b u, xg b c v⁆ = xg a c (u * v) := xg_comm hab hbc hac u v
  have hc2 : ⁅xg a h u, xg h c v⁆ = xg a c (u * v) := xg_comm hah (Ne.symm hch) hac u v
  rw [← hc1]
  refine gadget_of_commutator (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _)
    (xg_pow_KQ _ _ _) (xg_commute' (Ne.symm hab) (Ne.symm hah) _ _)
    (xg_commute' hch (Ne.symm hbc) _ _) (xg_commute' hbh (Ne.symm hac) _ _)
    (xg_commute' (Ne.symm hbh) (Ne.symm hac) _ _)
    (hc2.trans hc1.symm) ?_ ?_ ?_ ?_ ?_
  · rw [hc1]
    exact xg_commute' (Ne.symm hac) (Ne.symm hab) _ _
  · rw [hc1]
    exact xg_commute' (Ne.symm hac) (Ne.symm hah) _ _
  · rw [hc1]
    exact xg_commute' (Ne.symm hbc) (Ne.symm hac) _ _
  · rw [hc1]
    exact xg_commute' hch (Ne.symm hac) _ _
  · rw [hc1]
    exact xg_pow_KQ _ _ _

section Values

variable (q : P.Grp →* Q)

theorem chain_coords (σ : Side) (k : Fin 4) :
    binaryStart (P := P) (w := w) σ k ≠ .s ∧ binaryEnd (P := P) (w := w) σ k ≠ .s ∧
    .t ≠ binaryStart (P := P) (w := w) σ k ∧ .t ≠ binaryEnd (P := P) (w := w) σ k := by
  cases σ <;> simp [binaryStart, binaryEnd]

theorem binary_chain_fixed_commute (ι : CInst P w) :
    Commute (binaryChainMatrix q ι.side (chainIndex ι)) (binaryPrefMatrix q ι.fixed) := by
  cases ι with
  | left l k =>
    fin_cases k <;>
      exact xg_commute' (by simp [binaryEnd, chainIndex, CInst.fixed, CInst.idx, CInst.side,
        CInst.vPrefVar, eIdx]) (by simp [binaryStart, chainIndex, CInst.fixed, CInst.idx,
        CInst.vPrefVar, CInst.side]) _ _
  | right d k =>
    fin_cases k <;>
      exact xg_commute' (by simp [binaryEnd, chainIndex, CInst.fixed, CInst.idx, CInst.side,
        CInst.vPrefVar]) (by simp [binaryStart, chainIndex, CInst.fixed, CInst.idx,
        CInst.vPrefVar, CInst.side, eIdx]) _ _

theorem binaryAssign_sq (v : BinaryVar P w) : binaryAssign q v ^ 2 = 1 := by
  cases v with
  | pref x => exact xg_pow_KQ _ _ _
  | lc xx =>
    exact (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _)
      (xg_commute' (by simp) (by simp) _ _)).2
  | chain σ c => exact xg_pow_KQ _ _ _
  | fx ι =>
    refine (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _) ?_).2
    exact binary_chain_fixed_commute q ι
  | lr c c' =>
    refine (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _) ?_).2
    exact xg_commute' (by simp [binaryStart, binaryEnd])
      (by simp [binaryStart, binaryEnd]) _ _
  | endv i =>
    show (if i.val = 0 then _ else _) ^ 2 = 1
    split_ifs <;> exact xg_pow_KQ _ _ _
  | mid β => exact xg_pow_KQ _ _ _
  | endpt β => exact xg_pow_KQ _ _ _
  | gadget g i =>
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gadget_coords g
    exact (gadget_rows_xg h1 h2 h3 h4 h5 h6 _ _).1 i

theorem binaryAssign_comm_J (v : BinaryVar P w) : Commute (binaryAssign q v) (binaryJ q) := by
  have hp : ∀ x : PrefVar P w, Commute (binaryPrefMatrix q x) (binaryJ q) := fun x =>
    xg_commute' (by simp) (by simp) _ _
  have hc : ∀ (σ : Side) (c : P.Letter × Fin 4),
      Commute (binaryChainMatrix (w := w) q σ c) (binaryJ q) :=
    fun σ c => xg_commute' (chain_coords σ c.2).2.1 (chain_coords σ c.2).2.2.1 _ _
  cases v with
  | pref x => exact hp x
  | lc xx => exact (hp _).mul_left (hp _)
  | chain σ c => exact hc σ c
  | fx ι => exact (hc _ _).mul_left (hp _)
  | lr c c' => exact (hc _ _).mul_left (hc _ _)
  | endv i =>
    show Commute (if i.val = 0 then _ else _) _
    split_ifs
    · exact xg_commute' (by simp) (by simp) _ _
    · exact xg_commute' (by simp) (by simp) _ _
  | mid β => exact xg_commute' (by simp) (by simp) _ _
  | endpt β => exact xg_commute' (by simp) (by simp) _ _
  | gadget g i =>
    obtain ⟨-, -, -, -, -, -, h7, h8, h9, h10⟩ := gadget_coords g
    have cA : Commute (xg (gadgetA g) (gadgetB g) (gadgetU q g)) (binaryJ q) :=
      xg_commute' h7 h9 _ _
    have cA' : Commute (xg (gadgetA g) (.h g) (gadgetU q g)) (binaryJ q) :=
      xg_commute' (by simp) h9 _ _
    have cB : Commute (xg (gadgetB g) (gadgetC g) (gadgetV q g)) (binaryJ q) :=
      xg_commute' h8 h10 _ _
    have cB' : Commute (xg (.h g) (gadgetC g) (gadgetV q g)) (binaryJ q) :=
      xg_commute' h8 (by simp) _ _
    fin_cases i
    exacts [cA', cB', cA.mul_left cA', cB.mul_left cB', cA.mul_left cB', cA'.mul_left cB,
      (cA.mul_left cA').mul_left (cB.mul_left cB'), (cA.mul_left cB').mul_left (cA'.mul_left cB)]

theorem row_of_list {G : Type*} [Group G] (V : BinaryVar P w → G) (J : G)
    (l : List (BinaryVar P w))
    (h : (∀ x ∈ l.map V, ∀ y ∈ l.map V, Commute x y) ∧ (l.map V).prod = 1) :
    (∀ a ∈ l.map (fun v => (v, (1 : ZMod 2))), ∀ b ∈ l.map (fun v => (v, (1 : ZMod 2))),
      Commute (V a.1) (V b.1)) ∧
    ((l.map fun v => (v, (1 : ZMod 2))).map fun a => V a.1 ^ a.2.val).prod =
      J ^ (0 : ZMod 2).val := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact h.1 _ (List.mem_map_of_mem hu) _ (List.mem_map_of_mem hv)
  · rw [List.map_map, ZMod.val_zero, pow_zero, ← h.2]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp [val_one_of le_rfl]

theorem binaryAssign_rows (ρ : BinaryRow P w) :
    (∀ x ∈ ρ.row, ∀ y ∈ ρ.row, Commute (binaryAssign q x.1) (binaryAssign q y.1)) ∧
    (ρ.row.map fun x => binaryAssign q x.1 ^ x.2.val).prod = binaryJ q ^ ρ.rhs.val := by
  have hst : (BinaryCoord.s : BinaryCoord P w) ≠ .t := by simp
  cases ρ with
  | lc xx =>
    exact row_of_list _ _ [.pref xx.1.1, .pref xx.1.2, .lc xx] (triple_iff.mpr
      (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _)
        (xg_commute' (by simp) (by simp) _ _)).1)
  | rel r =>
    have e1 : binaryAssign q (.pref ⟨0, 0, r.1⟩) = xg (.r 0) (.c 0) 1 := by
      simp [binaryAssign, binaryPrefMatrix, binaryTw_rel q r.2.1]
    have e2 : binaryAssign q (.pref ⟨0, 0, P.nilPref w⟩) = xg (.r 0) (.c 0) 1 := by
      simp [binaryAssign, binaryPrefMatrix, FinPres.nilPref, binaryTw_nil]
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [BinaryRow.row, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [e1, e2] <;>
        exact Commute.refl _
    · simp only [BinaryRow.row, BinaryRow.rhs, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, val_one_of le_rfl, pow_one, ZMod.val_zero, pow_zero, e1, e2]
      rw [xg_mul (by simp), one_add_one_KQ, xg_zero]
  | fx ι =>
    exact row_of_list _ _ [.chain ι.side (chainIndex ι), .pref ι.fixed, .fx ι] (triple_iff.mpr
      (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _) (binary_chain_fixed_commute q ι)).1)
  | lr c c' =>
    exact row_of_list _ _ [.chain .L c, .chain .R c', .lr c c'] (triple_iff.mpr
      (triple_of_commute (xg_pow_KQ _ _ _) (xg_pow_KQ _ _ _)
        (xg_commute' (by simp [binaryStart, binaryEnd]) (by simp [binaryStart, binaryEnd]) _
          _)).1)
  | gadget g t =>
    obtain ⟨e0, e1, e2⟩ := gadget_letters q g
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := gadget_coords g
    have key : (gadgetRow g t).map (binaryAssign q) = gadgetValues
        (binaryAssign q (gadgetLetters g 0)) (binaryAssign q (gadgetLetters g 1))
        (binaryAssign q (gadgetLetters g 2)) (fun i => binaryAssign q (.gadget g i)) t := by
      fin_cases t <;> rfl
    have hl : (∀ x ∈ gadgetValues (binaryAssign q (gadgetLetters g 0))
          (binaryAssign q (gadgetLetters g 1)) (binaryAssign q (gadgetLetters g 2))
          (fun i => binaryAssign q (.gadget g i)) t,
        ∀ y ∈ gadgetValues (binaryAssign q (gadgetLetters g 0))
          (binaryAssign q (gadgetLetters g 1)) (binaryAssign q (gadgetLetters g 2))
          (fun i => binaryAssign q (.gadget g i)) t, Commute x y) ∧
        (gadgetValues (binaryAssign q (gadgetLetters g 0)) (binaryAssign q (gadgetLetters g 1))
          (binaryAssign q (gadgetLetters g 2)) (fun i => binaryAssign q (.gadget g i)) t).prod =
          1 := by
      rw [e0, e1, e2]
      exact (gadget_rows_xg h1 h2 h3 h4 h5 h6 (gadgetU q g) (gadgetV q g)).2 t
    rw [← key] at hl
    exact row_of_list _ _ (gadgetRow g t) hl
  | final =>
    have e1 : binaryAssign (w := w) q (.endpt false) = xg .s .t 1 := by
      simp [binaryAssign, FinPres.endPref, FinPres.nilPref, binaryTw_nil]
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · simp only [BinaryRow.row, List.mem_cons, List.mem_nil_iff, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact xg_commute' (Ne.symm hst) (Ne.symm hst) _ _
    · simp only [BinaryRow.row, BinaryRow.rhs, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, val_one_of le_rfl, pow_one, e1]
      exact xg_mul hst _ _

theorem binaryAssign_isSol : (binarySystem P w).IsSol (binaryAssign q) (binaryJ q) where
  pow_X v := binaryAssign_sq q v
  pow_j := xg_pow_KQ _ _ _
  comm_j v := binaryAssign_comm_J q v
  comm_row ρ x hx y hy := by
    have e := binarySystem_row (P := P) (w := w) ρ
    rw [e] at hx hy
    exact (binaryAssign_rows q ρ).1 x hx y hy
  prod_row ρ := by
    show (((binarySystem P w).row ρ).map fun x => binaryAssign q x.1 ^ x.2.val).prod =
      binaryJ q ^ ((binarySystem P w).rhs ρ).val
    rw [binarySystem_row (P := P) (w := w) ρ]
    exact (binaryAssign_rows q ρ).2

theorem binaryJ_ne_one (hq : q (P.word w) ≠ 1) : binaryJ (w := w) q ≠ 1 := by
  intro h
  have hst : (BinaryCoord.s : BinaryCoord P w) ≠ .t := by simp
  have e := congrArg (fun g : GL (BinaryCoord P w) (KQ 2 Q) =>
    (g : Matrix (BinaryCoord P w) (BinaryCoord P w) (KQ 2 Q)) .s .t) h
  simp only [binaryJ, coe_xg hst, xm, Matrix.add_apply, Matrix.one_apply_ne hst,
    Matrix.single_apply_same, zero_add, Units.val_one] at e
  apply hq
  have e2 : binaryTw q w = 1 :=
    (eq_neg_of_add_eq_zero_left e).trans (neg_eq_of_add_eq_zero_right one_add_one_KQ)
  have e3 : MonoidAlgebra.of (ZMod 2) Q (q (P.word w)) = MonoidAlgebra.of (ZMod 2) Q 1 := by
    rw [map_one]
    exact e2
  exact MonoidAlgebra.of_injective e3

end Values

theorem binary_J_ne_one_of_word (hw : P.word w ≠ 1) : (binarySystem P w).J ≠ 1 :=
  (LinSys.J_ne_one_iff _).mpr ⟨_, inferInstance, binaryAssign (MonoidHom.id P.Grp),
    binaryJ (MonoidHom.id P.Grp), binaryAssign_isSol _, binaryJ_ne_one _ hw⟩

theorem binary_nontrivialInFiniteQuotient_J_of_word (h : NontrivialInFiniteQuotient (P.word w)) :
    NontrivialInFiniteQuotient (binarySystem P w).J := by
  obtain ⟨F, _, hF, φ, hφ⟩ := h
  have := finite_KQ (p := 2) F
  have hM : Finite (Matrix (BinaryCoord P w) (BinaryCoord P w) (KQ 2 F)) :=
    inferInstanceAs (Finite (BinaryCoord P w → BinaryCoord P w → KQ 2 F))
  have hG : Finite (GL (BinaryCoord P w) (KQ 2 F)) :=
    Finite.of_injective (fun u : GL (BinaryCoord P w) (KQ 2 F) =>
      (u : Matrix (BinaryCoord P w) (BinaryCoord P w) (KQ 2 F))) fun _ _ h => Units.ext h
  rw [LinSys.nontrivialInFiniteQuotient_J_iff]
  exact ⟨GL (BinaryCoord P w) (KQ 2 F), inferInstance, hG, binaryAssign φ, binaryJ φ,
    binaryAssign_isSol φ, binaryJ_ne_one φ hφ⟩

end B0064
