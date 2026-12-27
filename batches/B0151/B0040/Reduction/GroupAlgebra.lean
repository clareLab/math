module

public import B0040.Reduction.Coord
public import B0040.Reduction.Embed

@[expose] public section

namespace B0040

open scoped commutatorElement

variable {p : ℕ} {P : FinPres} {w : Word P.n} {Q : Type} [Group Q]

abbrev KQ (p : ℕ) (Q : Type) := MonoidAlgebra (ZMod p) Q

noncomputable def ofU : Q →* (KQ p Q)ˣ :=
  (Units.map (MonoidAlgebra.of (ZMod p) Q)).comp toUnits.toMonoidHom

noncomputable def tw (q : P.Grp →* Q) (b : Word P.n) : (KQ p Q)ˣ := ofU (q (P.word b))

theorem word_append (b b' : Word P.n) : P.word (b ++ b') = P.word b * P.word b' := by
  simp only [FinPres.word, ← FreeGroup.mul_mk, map_mul]

theorem word_nil : P.word ([] : Word P.n) = 1 := by
  simp only [FinPres.word, ← FreeGroup.one_eq_mk, map_one]

theorem tw_append (q : P.Grp →* Q) (b b' : Word P.n) :
    tw (p := p) q (b ++ b') = tw q b * tw q b' := by
  simp only [tw, word_append, map_mul]

theorem tw_nil (q : P.Grp →* Q) : tw (p := p) q ([] : Word P.n) = 1 := by
  simp only [tw, word_nil, map_one]

theorem word_rel {r : Word P.n} (hr : r ∈ P.relWords) : P.word r = 1 := by
  rw [FinPres.relWords, List.mem_append] at hr
  rcases hr with hr | hr
  · exact PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
  · obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
    rcases hi with rfl | rfl
    · rw [show [(i, true), (i, false)] = [(i, true)] ++ [(i, false)] from rfl, word_append]
      simp only [FinPres.word, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, map_inv,
        mul_inv_cancel]
    · rw [show [(i, false), (i, true)] = [(i, false)] ++ [(i, true)] from rfl, word_append]
      simp only [FinPres.word, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, map_inv,
        inv_mul_cancel]

theorem tw_rel (q : P.Grp →* Q) {r : Word P.n} (hr : r ∈ P.relWords) : tw (p := p) q r = 1 := by
  simp only [tw, word_rel hr, map_one]

noncomputable def chainCoef (q : P.Grp →* Q) (σ : Side) (l : P.Letter) (k : Fin 4) :
    (KQ p Q)ˣ :=
  match σ with
  | .L => if k.val = 0 then -1 else if k.val = 1 then 1 else if k.val = 2 then tw q [l]
      else -(tw q [l])⁻¹
  | .R => if k.val = 0 then 1 else if k.val = 1 then -1 else if k.val = 2 then -(tw q [l])
      else (tw q [l])⁻¹

noncomputable def prefV (q : P.Grp →* Q) (x : PrefVar P w) : GL (Coord p P w) (KQ p Q) :=
  xg (.r x.i) (.c x.j) ((tw q x.b.1 : (KQ p Q)ˣ) : KQ p Q)

noncomputable def chainV (q : P.Grp →* Q) (σ : Side) (c : ChainIdx P p) :
    GL (Coord p P w) (KQ p Q) :=
  xg (kap σ c.l c.k c.i.val) (kap σ c.l c.k (c.i.val + 1))
    (if c.i.val = 0 then ((chainCoef q σ c.l c.k : (KQ p Q)ˣ) : KQ p Q) else 1)

noncomputable def endV (Q : Type) [Group Q] (i : Fin p) : GL (Coord p P w) (KQ p Q) :=
  if i.val = 0 then xg .s (.r 0) 1 else xg (tau (i.val - 1)) (tau i.val) 1

noncomputable def endptV (q : P.Grp →* Q) (β : Bool) : GL (Coord p P w) (KQ p Q) :=
  xg .s .t ((tw q (P.endPref w β).1 : (KQ p Q)ˣ) : KQ p Q)

noncomputable def jV (q : P.Grp →* Q) : GL (Coord p P w) (KQ p Q) :=
  xg .s .t (((tw q w : (KQ p Q)ˣ) : KQ p Q) - 1)

noncomputable def gam (q : P.Grp →* Q) (ι : Inst P w) (j : ℕ) : (KQ p Q)ˣ :=
  match ι with
  | .chain (.left l k) =>
    if j = 0 then 1 else if j < p then (chainCoef q .L l k)⁻¹
    else (tw q (CInst.left (w := w) l k).incoming.b.1)⁻¹ * (chainCoef q .L l k)⁻¹
  | .chain (.right d k) =>
    if j = 0 then 1 else if j = 1 then (tw q (CInst.right d k).incoming.b.1)⁻¹
    else (chainCoef q .R (d.1.1.getLast d.2) k)⁻¹ * (tw q (CInst.right d k).incoming.b.1)⁻¹
  | .endpt β => if j ≤ 1 then 1 else (tw q (P.endPref w β).1)⁻¹

noncomputable def gmap (q : P.Grp →* Q) (ι : Inst P w) (S : Co p) : (KQ p Q)ˣ :=
  if S = o p S.card then gam q ι S.card else 1

noncomputable def emb [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w) :
    GL (Co p) (ZMod p) →* GL (Coord p P w) (KQ p Q) :=
  embGL (algebraMap (ZMod p) (KQ p Q)) (cmap_injective h3 ι) (gmap q ι)

noncomputable def assign [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) :
    GVar p P w → GL (Coord p P w) (KQ p Q)
  | .pref x => prefV q x
  | .lc xx => prefV q xx.1.1 * prefV q xx.1.2
  | .chain σ c => chainV q σ c
  | .fx ι i => chainV q ι.side ⟨ι.letter, ι.idx, i⟩ * prefV q ι.fixed
  | .lr c c' => chainV q .L c * chainV q .R c'
  | .endv i => endV Q i
  | .endpt β => endptV q β
  | .copy ι v => emb h3 q ι (canon p v)

theorem nsmul_p_KQ (u : KQ p Q) : p • u = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p) p u, ZMod.natCast_self, zero_smul]

theorem xg_pow_KQ {D : Type*} [Fintype D] [DecidableEq D] (i j : D) (u : KQ p Q) :
    xg i j u ^ p = 1 := by
  by_cases h : i = j
  · simp [xg, h]
  · rw [xg_pow h, nsmul_p_KQ, xg_zero]

theorem xg_commute' {D K : Type*} [Fintype D] [DecidableEq D] [Ring K] {i j k l : D}
    (hjk : j ≠ k) (hli : l ≠ i) (u v : K) : Commute (xg i j u) (xg k l v) := by
  by_cases hij : i = j
  · rw [show xg i j u = 1 by simp [xg, hij]]
    exact Commute.one_left _
  · by_cases hkl : k = l
    · rw [show xg k l v = 1 by simp [xg, hkl]]
      exact Commute.one_right _
    · exact xg_commute hij hkl hjk hli u v

theorem xg_congr {D K : Type*} [Fintype D] [DecidableEq D] [Ring K] {i j i' j' : D} {u u' : K}
    (hi : i = i') (hj : j = j') (hu : u = u') : xg i j u = xg i' j' u' := by
  subst hi hj hu
  rfl

theorem gmap_o (q : P.Grp →* Q) (ι : Inst P w) {j : ℕ} (hj : j ≤ p) :
    gmap (p := p) q ι (o p j) = gam q ι j := by
  have hc := card_o (p := p) hj
  unfold gmap
  rw [hc, ite_eq_left rfl]

theorem emb_xg_o [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w) {a b : ℕ}
    (ha : a ≤ p) (hb : b ≤ p) (hab : a ≠ b) (u : ZMod p) :
    emb h3 q ι (xg (o p a) (o p b) u) = xg (kpath ι a) (kpath ι b)
      (((gam q ι a : (KQ p Q)ˣ) : KQ p Q) * algebraMap (ZMod p) (KQ p Q) u *
        (((gam q ι b)⁻¹ : (KQ p Q)ˣ) : KQ p Q)) := by
  rw [emb, embGL_xg _ _ _ (o_ne ha hb hab), cmap_o ι ha, cmap_o ι hb, gmap_o q ι ha,
    gmap_o q ι hb]

theorem coe_emb [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w)
    (g : GL (Co p) (ZMod p)) :
    ((emb h3 q ι g : GL (Coord p P w) (KQ p Q)) : Matrix (Coord p P w) (Coord p P w) (KQ p Q)) =
      embMat (algebraMap (ZMod p) (KQ p Q)) (cmap ι) (gmap q ι)
        (g : Matrix (Co p) (Co p) (ZMod p)) :=
  rfl

theorem left_fixed (l : P.Letter) (k : Fin 4) :
    (CInst.left (w := w) l k).fixed.i = sIdx k ∧ (CInst.left (w := w) l k).fixed.j = 0 := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

theorem left_incoming (l : P.Letter) (k : Fin 4) :
    (CInst.left (w := w) l k).incoming.i = eIdx k ∧ (CInst.left (w := w) l k).incoming.j = 0 := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

theorem right_fixed (d : P.NPref w) (k : Fin 4) :
    (CInst.right d k).fixed.i = 0 ∧ (CInst.right d k).fixed.j = sIdx k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

theorem right_incoming (d : P.NPref w) (k : Fin 4) :
    (CInst.right d k).incoming.i = 0 ∧ (CInst.right d k).incoming.j = eIdx k := by
  fin_cases k <;> exact ⟨rfl, rfl⟩

theorem kap_zero (σ : Side) (l : P.Letter) (k : Fin 4) :
    kap (p := p) (w := w) σ l k 0 = chainStart σ k := by
  simp [kap]

theorem kap_last (h3 : 3 ≤ p) (σ : Side) (l : P.Letter) (k : Fin 4) :
    kap (p := p) (w := w) σ l k (p - 1) = chainEnd σ k := by
  have h0 : p - 1 ≠ 0 := by omega
  have h1 : ¬ p - 1 ≤ p - 2 := by omega
  simp [kap, h0, h1]

theorem kap_last' (h3 : 3 ≤ p) {σ : Side} {l : P.Letter} {k : Fin 4} {i : ℕ} (h : i = p - 1) :
    kap (p := p) (w := w) σ l k i = chainEnd σ k := by
  subst h
  exact kap_last h3 σ l k

theorem kpath_left_eq_kap {l : P.Letter} {k : Fin 4} {j : ℕ} (hj : j < p) :
    kpath (p := p) (.chain (CInst.left (w := w) l k)) j = kap .L l k j := by
  simp only [kpath]
  rw [ite_eq_left hj]

theorem kpath_left_eq_c {l : P.Letter} {k : Fin 4} {j : ℕ} (hj : ¬ j < p) :
    kpath (p := p) (.chain (CInst.left (w := w) l k)) j = .c 0 := by
  simp only [kpath]
  rw [ite_eq_right hj]

theorem kpath_right_eq_r {d : P.NPref w} {k : Fin 4} {j : ℕ} (hj : j = 0) :
    kpath (p := p) (.chain (CInst.right d k)) j = .r 0 := by
  subst hj
  simp [kpath]

theorem kpath_right_eq_kap {d : P.NPref w} {k : Fin 4} {j i : ℕ} (hj : j = i + 1) :
    kpath (p := p) (.chain (CInst.right d k)) j = kap .R (d.1.1.getLast d.2) k i := by
  subst hj
  simp [kpath]

theorem kpath_endpt_eq_s {β : Bool} {j : ℕ} (hj : j = 0) :
    kpath (p := p) (Inst.endpt (P := P) (w := w) β) j = .s := by
  subst hj
  simp [kpath]

theorem kpath_endpt_eq_r {β : Bool} {j : ℕ} (hj : j = 1) :
    kpath (p := p) (Inst.endpt (P := P) (w := w) β) j = .r 0 := by
  subst hj
  simp [kpath]

theorem kpath_endpt_eq_tau {β : Bool} {j i : ℕ} (hj : j = i + 2) :
    kpath (p := p) (Inst.endpt (P := P) (w := w) β) j = tau i := by
  subst hj
  simp [kpath]

theorem gam_left_zero (q : P.Grp →* Q) {l : P.Letter} {k : Fin 4} {j : ℕ} (hj : j = 0) :
    gam (p := p) q (.chain (CInst.left (w := w) l k)) j = 1 := by
  subst hj
  simp [gam]

theorem gam_left_mid (q : P.Grp →* Q) {l : P.Letter} {k : Fin 4} {j : ℕ} (h0 : j ≠ 0)
    (hj : j < p) :
    gam (p := p) q (.chain (CInst.left (w := w) l k)) j = (chainCoef q .L l k)⁻¹ := by
  simp only [gam]
  rw [ite_eq_right h0, ite_eq_left hj]

theorem gam_left_last (q : P.Grp →* Q) {l : P.Letter} {k : Fin 4} {j : ℕ} (h0 : j ≠ 0)
    (hj : ¬ j < p) :
    gam (p := p) q (.chain (CInst.left (w := w) l k)) j =
      (tw q (CInst.left (w := w) l k).incoming.b.1)⁻¹ * (chainCoef q .L l k)⁻¹ := by
  simp only [gam]
  rw [ite_eq_right h0, ite_eq_right hj]

theorem gam_right_zero (q : P.Grp →* Q) {d : P.NPref w} {k : Fin 4} {j : ℕ} (hj : j = 0) :
    gam (p := p) q (.chain (CInst.right d k)) j = 1 := by
  subst hj
  simp [gam]

theorem gam_right_tw (q : P.Grp →* Q) {d : P.NPref w} {k : Fin 4} {j : ℕ} (hj : j = 1) :
    gam (p := p) q (.chain (CInst.right d k)) j = (tw q (CInst.right d k).incoming.b.1)⁻¹ := by
  subst hj
  simp [gam]

theorem gam_right_last (q : P.Grp →* Q) {d : P.NPref w} {k : Fin 4} {j : ℕ} (h0 : j ≠ 0)
    (h1 : j ≠ 1) :
    gam (p := p) q (.chain (CInst.right d k)) j =
      (chainCoef q .R (d.1.1.getLast d.2) k)⁻¹ * (tw q (CInst.right d k).incoming.b.1)⁻¹ := by
  simp only [gam]
  rw [ite_eq_right h0, ite_eq_right h1]

theorem gam_endpt_one (q : P.Grp →* Q) {β : Bool} {j : ℕ} (hj : j ≤ 1) :
    gam (p := p) q (Inst.endpt (P := P) (w := w) β) j = 1 := by
  simp only [gam]
  rw [ite_eq_left hj]

theorem gam_endpt_tw (q : P.Grp →* Q) {β : Bool} {j : ℕ} (hj : ¬ j ≤ 1) :
    gam (p := p) q (Inst.endpt (P := P) (w := w) β) j = (tw q (P.endPref w β).1)⁻¹ := by
  simp only [gam]
  rw [ite_eq_right hj]

theorem tau_zero : tau (p := p) (w := w) 0 = .c 0 := by
  simp [tau]

theorem tau_ge {i : ℕ} (h0 : i ≠ 0) (h : ¬ i ≤ p - 3) : tau (p := p) (w := w) i = .t := by
  simp only [tau]
  rw [dite_eq_right h0, dite_eq_right h]

theorem endV_zero (h : 0 < p) : endV (P := P) (w := w) Q ⟨0, h⟩ = xg .s (.r 0) 1 := by
  simp [endV]

theorem endV_pos {i : Fin p} (h : i.val ≠ 0) :
    endV (P := P) (w := w) Q i = xg (tau (i.val - 1)) (tau i.val) 1 := by
  simp only [endV]
  rw [ite_eq_right h]

theorem assign_letters [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w) (j : Fin p) :
    assign h3 q (ι.letters p j) = xg (kpath ι j) (kpath ι (j + 1))
      ((gam q ι j * (gam q ι (j + 1))⁻¹ : (KQ p Q)ˣ) : KQ p Q) := by
  have hjp := j.isLt
  cases ι with
  | chain c =>
    cases c with
    | left l k =>
      by_cases hj : j.val < p - 1
      · have hL : (Inst.chain (CInst.left (w := w) l k)).letters p j =
            .chain .L ⟨l, k, ⟨j.val, hj⟩⟩ := by
          simp [Inst.letters, CInst.letters, CInst.side, CInst.letter, CInst.idx, hj]
        rw [hL]
        show chainV q .L ⟨l, k, ⟨j.val, hj⟩⟩ = _
        rw [kpath_left_eq_kap hjp, kpath_left_eq_kap (j := j.val + 1) (by omega), chainV]
        dsimp only
        refine xg_congr rfl rfl ?_
        by_cases h0 : j.val = 0
        · rw [ite_eq_left h0, gam_left_zero q h0,
            gam_left_mid q (j := j.val + 1) (by omega) (by omega), one_mul, inv_inv]
        · rw [ite_eq_right h0, gam_left_mid q h0 hjp,
            gam_left_mid q (j := j.val + 1) (by omega) (by omega), mul_inv_cancel,
            Units.val_one]
      · have hjv : j.val = p - 1 := by omega
        have hL : (Inst.chain (CInst.left (w := w) l k)).letters p j =
            .pref (CInst.left (w := w) l k).incoming := by
          simp [Inst.letters, CInst.letters, CInst.side, hj]
        rw [hL]
        show prefV q (CInst.left (w := w) l k).incoming = _
        obtain ⟨hi, hj'⟩ := left_incoming (w := w) l k
        rw [kpath_left_eq_kap hjp, kap_last' h3 hjv, kpath_left_eq_c (j := j.val + 1) (by omega),
          gam_left_mid q (j := j.val) (by omega) hjp,
          gam_left_last q (j := j.val + 1) (by omega) (by omega), prefV, hi, hj']
        refine xg_congr rfl rfl ?_
        rw [mul_inv_rev, inv_inv, inv_inv, inv_mul_cancel_left]
    | right d k =>
      by_cases hj0 : j.val = 0
      · have hL : (Inst.chain (CInst.right d k)).letters p j =
            .pref (CInst.right d k).incoming := by
          simp [Inst.letters, CInst.letters, CInst.side, hj0]
        rw [hL]
        show prefV q (CInst.right d k).incoming = _
        obtain ⟨hi, hj'⟩ := right_incoming d k
        rw [kpath_right_eq_r hj0, kpath_right_eq_kap (j := j.val + 1) (i := 0) (by omega),
          kap_zero, gam_right_zero q hj0, gam_right_tw q (j := j.val + 1) (by omega), prefV,
          hi, hj']
        refine xg_congr rfl rfl ?_
        rw [one_mul, inv_inv]
      · have hL : (Inst.chain (CInst.right d k)).letters p j =
            .chain .R ⟨d.1.1.getLast d.2, k, ⟨j.val - 1, by omega⟩⟩ := by
          simp [Inst.letters, CInst.letters, CInst.side, CInst.idx, CInst.letter, hj0]
        rw [hL]
        show chainV q .R ⟨d.1.1.getLast d.2, k, ⟨j.val - 1, by omega⟩⟩ = _
        rw [kpath_right_eq_kap (j := j.val) (i := j.val - 1) (by omega),
          kpath_right_eq_kap (j := j.val + 1) (i := j.val) (by omega), chainV]
        dsimp only
        rw [Nat.sub_add_cancel (show 1 ≤ j.val by omega)]
        refine xg_congr rfl rfl ?_
        by_cases h1 : j.val = 1
        · rw [ite_eq_left (show j.val - 1 = 0 by omega), gam_right_tw q h1,
            gam_right_last q (j := j.val + 1) (by omega) (by omega), mul_inv_rev, inv_inv,
            inv_inv, inv_mul_cancel_left]
        · rw [ite_eq_right (show ¬ (j.val - 1 = 0) by omega), gam_right_last q hj0 h1,
            gam_right_last q (j := j.val + 1) (by omega) (by omega), mul_inv_cancel,
            Units.val_one]
  | endpt β =>
    by_cases hj1 : j.val = 1
    · have hL : (Inst.endpt (P := P) (w := w) β).letters p j = .pref ⟨0, 0, P.endPref w β⟩ := by
        simp [Inst.letters, hj1]
      rw [hL]
      show prefV q ⟨0, 0, P.endPref w β⟩ = _
      rw [kpath_endpt_eq_r hj1, kpath_endpt_eq_tau (j := j.val + 1) (i := 0) (by omega), tau_zero,
        gam_endpt_one q (j := j.val) (by omega), gam_endpt_tw q (j := j.val + 1) (by omega), prefV]
      refine xg_congr rfl rfl ?_
      simp only [one_mul, inv_inv]
    · by_cases hj0 : j.val = 0
      · have hL : (Inst.endpt (P := P) (w := w) β).letters p j = .endv ⟨0, by omega⟩ := by
          simp [Inst.letters, hj0]
        rw [hL]
        show endV Q ⟨0, by omega⟩ = _
        rw [endV_zero (by omega), kpath_endpt_eq_s hj0,
          kpath_endpt_eq_r (j := j.val + 1) (by omega),
          gam_endpt_one q (j := j.val) (by omega), gam_endpt_one q (j := j.val + 1) (by omega),
          mul_inv_cancel, Units.val_one]
      · have hL : (Inst.endpt (P := P) (w := w) β).letters p j =
            .endv ⟨j.val - 1, by omega⟩ := by
          simp [Inst.letters, hj0, hj1]
        rw [hL]
        show endV Q ⟨j.val - 1, by omega⟩ = _
        rw [endV_pos (i := ⟨j.val - 1, by omega⟩) (show j.val - 1 ≠ 0 by omega),
          kpath_endpt_eq_tau (j := j.val) (i := j.val - 2) (by omega),
          kpath_endpt_eq_tau (j := j.val + 1) (i := j.val - 1) (by omega),
          gam_endpt_tw q (j := j.val) (by omega), gam_endpt_tw q (j := j.val + 1) (by omega),
          mul_inv_cancel, Units.val_one]
        refine xg_congr (congrArg tau ?_) rfl rfl
        show j.val - 1 - 1 = j.val - 2
        omega

theorem assign_θ [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w) (v : CubeVar p) :
    assign h3 q (ι.θ p v) = emb h3 q ι (canon p v) := by
  rcases Inst.θ_cases ι v with ⟨j, rfl, hj⟩ | hv
  · rw [hj, assign_letters]
    show _ = emb h3 q ι (xg (o p j) (o p (j + 1)) 1)
    rw [emb_xg_o h3 q ι j.isLt.le (show j.val + 1 ≤ p from j.isLt) (by omega), map_one, mul_one,
      Units.val_mul]
  · rw [hv]
    rfl

theorem emb_z [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w) :
    emb h3 q ι (canon p .z) = xg (kpath ι 0) (kpath ι p)
      ((gam q ι 0 * (gam q ι p)⁻¹ : (KQ p Q)ˣ) : KQ p Q) := by
  rw [canon_z h3, ← o_zero (p := p), ← o_self (p := p),
    emb_xg_o h3 q ι (Nat.zero_le _) le_rfl (by omega), map_one, mul_one, Units.val_mul]

theorem kap_L_ne_R (l l' : P.Letter) (k k' : Fin 4) (i i' : ℕ) :
    kap (p := p) (w := w) .L l k i ≠ kap .R l' k' i' := by
  unfold kap
  split_ifs <;> simp [chainStart, chainEnd]

theorem kap_L_ne_c (l : P.Letter) (k : Fin 4) (i : ℕ) (j : Fin 2) :
    kap (p := p) (w := w) .L l k i ≠ .c j := by
  unfold kap
  split_ifs <;> simp [chainStart, chainEnd]

theorem kap_R_ne_r (l : P.Letter) (k : Fin 4) (i : ℕ) (j : Fin 2) :
    kap (p := p) (w := w) .R l k i ≠ .r j := by
  unfold kap
  split_ifs <;> simp [chainStart, chainEnd]

theorem kap_succ_ne_start (σ : Side) (l : P.Letter) (k : Fin 4) (i : ℕ) :
    kap (p := p) (w := w) σ l k (i + 1) ≠ chainStart σ k := by
  have h := sIdx_ne_eIdx k
  unfold kap
  cases σ <;> split_ifs <;> simp_all [chainStart, chainEnd, eq_comm]

theorem kap_ne_end (σ : Side) (l : P.Letter) (k : Fin 4) {i : ℕ} (hi : i ≤ p - 2) :
    kap (p := p) (w := w) σ l k i ≠ chainEnd σ k := by
  have h := sIdx_ne_eIdx k
  unfold kap
  cases σ <;> split_ifs <;> simp_all [chainStart, chainEnd, eq_comm]

theorem kap_ne_s (σ : Side) (l : P.Letter) (k : Fin 4) (i : ℕ) :
    kap (p := p) (w := w) σ l k i ≠ .s := fun h => by
  have := stFree_kap (p := p) (w := w) σ l k i
  rw [h] at this
  exact this

theorem kap_ne_t (σ : Side) (l : P.Letter) (k : Fin 4) (i : ℕ) :
    kap (p := p) (w := w) σ l k i ≠ .t := fun h => by
  have := stFree_kap (p := p) (w := w) σ l k i
  rw [h] at this
  exact this

theorem tau_ne_s (i : ℕ) : tau (p := p) (w := w) i ≠ .s := by
  unfold tau
  split_ifs <;> simp

theorem tau_t_succ {i : ℕ} (h : tau (p := p) (w := w) i = .t) :
    tau (p := p) (w := w) (i + 1) = .t := by
  have h0 : i ≠ 0 := fun h0 => by
    subst h0
    rw [tau_zero] at h
    simp at h
  have h1 : ¬ i ≤ p - 3 := fun h1 => by
    simp only [tau] at h
    rw [dite_eq_right h0, dite_eq_left h1] at h
    simp at h
  exact tau_ge (Nat.add_one_ne_zero i) (by omega)

theorem prefV_pow (q : P.Grp →* Q) (x : PrefVar P w) : prefV (p := p) q x ^ p = 1 := by
  unfold prefV
  exact xg_pow_KQ _ _ _

theorem chainV_pow (q : P.Grp →* Q) (σ : Side) (c : ChainIdx P p) :
    chainV (w := w) q σ c ^ p = 1 := by
  unfold chainV
  exact xg_pow_KQ _ _ _

theorem endV_pow (i : Fin p) : endV (P := P) (w := w) Q i ^ p = 1 := by
  unfold endV
  split_ifs
  · exact xg_pow_KQ _ _ _
  · exact xg_pow_KQ _ _ _

theorem endptV_pow (q : P.Grp →* Q) (β : Bool) : endptV (p := p) (w := w) q β ^ p = 1 := by
  unfold endptV
  exact xg_pow_KQ _ _ _

theorem jV_pow (q : P.Grp →* Q) : jV (p := p) (w := w) q ^ p = 1 := by
  unfold jV
  exact xg_pow_KQ _ _ _

theorem prefV_commute (q : P.Grp →* Q) (x y : PrefVar P w) :
    Commute (prefV (p := p) q x) (prefV q y) := by
  unfold prefV
  exact xg_commute' (by simp) (by simp) _ _

theorem chain_fixed_commute (q : P.Grp →* Q) (ι : CInst P w) (i : Fin (p - 1)) :
    Commute (chainV q ι.side ⟨ι.letter, ι.idx, i⟩) (prefV q ι.fixed) := by
  cases ι with
  | left l k =>
    obtain ⟨hfi, hfj⟩ := left_fixed (w := w) l k
    unfold chainV prefV
    rw [hfi, hfj]
    exact xg_commute' (kap_succ_ne_start .L l k i.val) (kap_L_ne_c l k i.val 0).symm _ _
  | right d k =>
    obtain ⟨hfi, hfj⟩ := right_fixed d k
    have hi : i.val ≤ p - 2 := by have := i.isLt; omega
    unfold chainV prefV
    rw [hfi, hfj]
    exact xg_commute' (kap_R_ne_r (d.1.1.getLast d.2) k (i.val + 1) 0)
      (kap_ne_end (p := p) (w := w) .R (d.1.1.getLast d.2) k hi).symm _ _

theorem chain_chain_commute (q : P.Grp →* Q) (c c' : ChainIdx P p) :
    Commute (chainV (p := p) (w := w) q .L c) (chainV q .R c') := by
  unfold chainV
  exact xg_commute' (kap_L_ne_R _ _ _ _ _ _) (kap_L_ne_R _ _ _ _ _ _).symm _ _

theorem endptV_commute (q : P.Grp →* Q) (β β' : Bool) :
    Commute (endptV (p := p) (w := w) q β) (endptV q β') := by
  unfold endptV
  exact xg_commute' (by simp) (by simp) _ _

theorem prefV_comm_jV (q : P.Grp →* Q) (x : PrefVar P w) : Commute (prefV (p := p) q x) (jV q) := by
  unfold prefV jV
  exact xg_commute' (by simp) (by simp) _ _

theorem chainV_comm_jV (q : P.Grp →* Q) (σ : Side) (c : ChainIdx P p) :
    Commute (chainV (w := w) q σ c) (jV q) := by
  unfold chainV jV
  exact xg_commute' (kap_ne_s _ _ _ _) (kap_ne_t _ _ _ _).symm _ _

theorem endptV_comm_jV (q : P.Grp →* Q) (β : Bool) :
    Commute (endptV (p := p) (w := w) q β) (jV q) := by
  unfold endptV jV
  exact xg_commute' (by simp) (by simp) _ _

theorem endV_comm_jV (q : P.Grp →* Q) (i : Fin p) :
    Commute (endV (P := P) (w := w) Q i) (jV q) := by
  by_cases h0 : i.val = 0
  · have e : endV (P := P) (w := w) Q i = xg .s (.r 0) 1 := by
      simp only [endV]
      rw [ite_eq_left h0]
    rw [e]
    unfold jV
    exact xg_commute' (by simp) (by simp) _ _
  · rw [endV_pos h0]
    unfold jV
    by_cases ht : tau (p := p) (w := w) (i.val - 1) = .t
    · have ht' : tau (p := p) (w := w) i.val = .t := by
        have := tau_t_succ ht
        rwa [Nat.sub_add_cancel (by omega)] at this
      rw [ht, ht', show xg (Coord.t : Coord p P w) .t (1 : KQ p Q) = 1 by simp [xg]]
      exact Commute.one_left _
    · exact xg_commute' (tau_ne_s _) (Ne.symm ht) _ _

theorem emb_commute_jV [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : Inst P w)
    {g : GL (Co p) (ZMod p)} (hg : g ∈ unitRowCol p) : Commute (emb h3 q ι g) (jV q) := by
  have hrow : ∀ S, cmap ι S = .t → ∀ y, (g : Matrix (Co p) (Co p) (ZMod p)) S y =
      if S = y then 1 else 0 := by
    intro S hS y
    obtain ⟨hS1, hS2⟩ := cmap_eq_kpath ι S hS (fun _ _ => by simp)
    cases ι with
    | chain c => exact absurd hS2 (kpath_chain_ne_t c _)
    | endpt β =>
      have hc : S.card = p := by
        have := lv_kpath h3 (Inst.endpt (P := P) (w := w) β) (card_le_p S)
        rw [hS2] at this
        simpa [lv] using this.symm
      rw [hS1, hc, o_self]
      exact hg.1 y
  have hcol : ∀ S, cmap ι S = .s → ∀ x, (g : Matrix (Co p) (Co p) (ZMod p)) x S =
      if x = S then 1 else 0 := by
    intro S hS x
    obtain ⟨hS1, hS2⟩ := cmap_eq_kpath ι S hS (fun _ _ => by simp)
    cases ι with
    | chain c => exact absurd hS2 (kpath_chain_ne_s c _)
    | endpt β =>
      have hc : S.card = 0 := by
        have := lv_kpath h3 (Inst.endpt (P := P) (w := w) β) (card_le_p S)
        rw [hS2] at this
        simpa [lv] using this.symm
      rw [hS1, hc, o_zero]
      exact hg.2 x
  show emb h3 q ι g * jV q = jV q * emb h3 q ι g
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_emb, jV, coe_xg (by simp : (Coord.s : Coord p P w) ≠ .t)]
  exact commute_xm_of_unit _ _ (embMat_row _ _ _ _ _ hrow) (embMat_col _ _ _ _ _ hcol)

theorem pref_inv (i j : Fin 2) (v : KQ p Q) :
    (xg (Coord.r i : Coord p P w) (Coord.c j) v)⁻¹ = xg (.r i) (.c j) (-v) :=
  xg_inv (by simp) v

theorem prefV_zpow (q : P.Grp →* Q) (x : PrefVar P w) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    prefV (p := p) q x ^ s =
      xg (.r x.i) (.c x.j) ((s : KQ p Q) * ((tw q x.b.1 : (KQ p Q)ˣ) : KQ p Q)) := by
  rcases hs with rfl | rfl
  · rw [zpow_one, prefV, Int.cast_one, one_mul]
  · rw [zpow_neg_one, prefV, pref_inv, Int.cast_neg, Int.cast_one, neg_one_mul]

theorem coef_left (q : P.Grp →* Q) (l : P.Letter) (k : Fin 4) :
    ((chainCoef q .L l k : (KQ p Q)ˣ) : KQ p Q) *
        ((tw q (CInst.left (w := w) l k).incoming.b.1 : (KQ p Q)ˣ) : KQ p Q) =
      (((CInst.left (w := w) l k).sgn : ℤ) : KQ p Q) *
        ((tw q (CInst.left (w := w) l k).fixed.b.1 : (KQ p Q)ˣ) : KQ p Q) := by
  fin_cases k <;>
    simp [chainCoef, CInst.incoming, CInst.fixed, CInst.sgn, CInst.sign, CInst.idx, CInst.side,
      CInst.src, CInst.tgt, CInst.vPrefVar, FinPres.nilPref, tw_nil]

theorem coef_right (q : P.Grp →* Q) (d : P.NPref w) (k : Fin 4) :
    ((tw q (CInst.right d k).incoming.b.1 : (KQ p Q)ˣ) : KQ p Q) *
        ((chainCoef q .R (d.1.1.getLast d.2) k : (KQ p Q)ˣ) : KQ p Q) =
      (((CInst.right d k).sgn : ℤ) : KQ p Q) *
        ((tw q (CInst.right d k).fixed.b.1 : (KQ p Q)ˣ) : KQ p Q) := by
  have hd : tw (p := p) q d.1.1 = tw q d.1.1.dropLast * tw q [d.1.1.getLast d.2] := by
    rw [← tw_append, List.dropLast_concat_getLast]
  fin_cases k <;>
    simp [chainCoef, CInst.incoming, CInst.fixed, CInst.sgn, CInst.sign, CInst.idx, CInst.side,
      CInst.src, CInst.tgt, CInst.vPrefVar, hd]

theorem assign_link [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (ι : CInst P w) :
    assign h3 q (.copy (.chain ι) .z) = prefV q ι.fixed ^ ι.sgn := by
  show emb h3 q (.chain ι) (canon p .z) = _
  rw [emb_z, prefV_zpow q ι.fixed (CInst.sgn_cases ι)]
  cases ι with
  | left l k =>
    obtain ⟨hfi, hfj⟩ := left_fixed (w := w) l k
    rw [kpath_left_eq_kap (show 0 < p by omega), kap_zero, kpath_left_eq_c (lt_irrefl p),
      gam_left_zero q rfl, gam_left_last q (show p ≠ 0 by omega) (lt_irrefl p), hfi, hfj]
    refine xg_congr rfl rfl ?_
    rw [one_mul, mul_inv_rev, inv_inv, inv_inv, Units.val_mul]
    exact coef_left q l k
  | right d k =>
    obtain ⟨hfi, hfj⟩ := right_fixed d k
    rw [kpath_right_eq_r rfl, kpath_right_eq_kap (j := p) (i := p - 1) (by omega),
      kap_last' h3 rfl, gam_right_zero q rfl,
      gam_right_last q (show p ≠ 0 by omega) (show p ≠ 1 by omega), hfi, hfj]
    refine xg_congr rfl rfl ?_
    rw [one_mul, mul_inv_rev, inv_inv, inv_inv, Units.val_mul]
    exact coef_right q d k

theorem row2 {V G : Type*} [Group G] (hp : 2 ≤ p) (t : V → G) {x y : V} (h : t x = t y)
    (hy : t y ^ p = 1) :
    (∀ u ∈ [(x, (1 : ZMod p)), (y, -1)], ∀ v ∈ [(x, (1 : ZMod p)), (y, -1)],
      Commute (t u.1) (t v.1)) ∧
    ([(x, (1 : ZMod p)), (y, -1)].map fun u => t u.1 ^ u.2.val).prod = 1 := by
  have hall : ∀ u ∈ [(x, (1 : ZMod p)), (y, -1)], t u.1 = t y := by
    intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact h
    · rfl
  refine ⟨fun u hu v hv => by simp only [hall u hu, hall v hv, Commute.refl], ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    val_one_of hp, pow_one, val_neg_one_of (by omega : 1 ≤ p), h]
  rw [← pow_succ', Nat.sub_add_cancel (by omega), hy]

theorem row2s {V G : Type*} [Group G] (hp : 3 ≤ p) (t : V → G) {x y : V} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (h : t x = t y ^ s) (hy : t y ^ p = 1) :
    (∀ u ∈ [(x, (1 : ZMod p)), (y, ((-s : ℤ) : ZMod p))],
      ∀ v ∈ [(x, (1 : ZMod p)), (y, ((-s : ℤ) : ZMod p))], Commute (t u.1) (t v.1)) ∧
    ([(x, (1 : ZMod p)), (y, ((-s : ℤ) : ZMod p))].map fun u => t u.1 ^ u.2.val).prod = 1 := by
  have hall : ∀ u ∈ [(x, (1 : ZMod p)), (y, ((-s : ℤ) : ZMod p))], ∃ n : ℤ, t u.1 = t y ^ n := by
    intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨s, h⟩
    · exact ⟨1, (zpow_one _).symm⟩
  refine ⟨fun u hu v hv => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := hall u hu
    obtain ⟨n, hn⟩ := hall v hv
    rw [hm, hn]
    exact Commute.zpow_zpow_self _ _ _
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      val_one_of (by omega : 2 ≤ p), pow_one, h]
    rcases hs with rfl | rfl
    · rw [Int.cast_neg, Int.cast_one, val_neg_one_of (by omega), zpow_one, ← pow_succ',
        Nat.sub_add_cancel (by omega), hy]
    · rw [neg_neg, Int.cast_one, val_one_of (by omega), pow_one, zpow_neg_one, inv_mul_cancel]

theorem pmo_smul_one (hp : 1 ≤ p) : ((p - 1) • (1 : KQ p Q)) = -1 := by
  have h : (p - 1) • (1 : KQ p Q) + 1 = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, nsmul_p_KQ]
  exact eq_neg_of_add_eq_zero_left h

theorem isSol_of_rows [Fact p.Prime] (h3 : 3 ≤ p) {G : Type*} [Group G] (X : GVar p P w → G)
    (j : G) (hpow : ∀ v, X v ^ p = 1) (hjp : j ^ p = 1) (hcj : ∀ v, Commute (X v) j)
    (hrow : ∀ r : GRow p P w, (∀ x ∈ r.row, ∀ y ∈ r.row, Commute (X x.1) (X y.1)) ∧
      (r.row.map fun x => X x.1 ^ x.2.val).prod = j ^ r.rhs.val) :
    (reduce p P w).IsSol X j where
  pow_X := hpow
  pow_j := hjp
  comm_j := hcj
  comm_row r x hx y hy := by
    rw [reduce_row h3 r] at hx hy
    exact (hrow r).1 x hx y hy
  prod_row r := by
    have e := (hrow r).2
    rw [← reduce_row h3 r] at e
    exact e

theorem mul_pow_p {G : Type*} [Group G] {a b : G} (h : Commute a b) (ha : a ^ p = 1)
    (hb : b ^ p = 1) : (a * b) ^ p = 1 := by
  rw [h.mul_pow, ha, hb, one_mul]

theorem assign_pow [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (v : GVar p P w) :
    assign h3 q v ^ p = 1 := by
  cases v with
  | pref x => exact prefV_pow q x
  | lc xx => exact mul_pow_p (prefV_commute q _ _) (prefV_pow q _) (prefV_pow q _)
  | chain σ c => exact chainV_pow q σ c
  | fx ι i => exact mul_pow_p (chain_fixed_commute q ι i) (chainV_pow q _ _) (prefV_pow q _)
  | lr c c' => exact mul_pow_p (chain_chain_commute q c c') (chainV_pow q _ _) (chainV_pow q _ _)
  | endv i => exact endV_pow i
  | endpt β => exact endptV_pow q β
  | copy ι v =>
    show emb h3 q ι (canon p v) ^ p = 1
    rw [← map_pow, canon_pow h3, map_one]

theorem assign_comm_jV [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (v : GVar p P w) :
    Commute (assign h3 q v) (jV q) := by
  cases v with
  | pref x => exact prefV_comm_jV q x
  | lc xx => exact (prefV_comm_jV q _).mul_left (prefV_comm_jV q _)
  | chain σ c => exact chainV_comm_jV q σ c
  | fx ι i => exact (chainV_comm_jV q _ _).mul_left (prefV_comm_jV q _)
  | lr c c' => exact (chainV_comm_jV q _ _).mul_left (chainV_comm_jV q _ _)
  | endv i => exact endV_comm_jV q i
  | endpt β => exact endptV_comm_jV q β
  | copy ι v => exact emb_commute_jV h3 q ι (canon_mem_unitRowCol v)

theorem assign_rows [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) (r : GRow p P w) :
    (∀ x ∈ r.row, ∀ y ∈ r.row, Commute (assign h3 q x.1) (assign h3 q y.1)) ∧
    (r.row.map fun x => assign h3 q x.1 ^ x.2.val).prod = jV q ^ r.rhs.val := by
  have h1p : 1 ≤ p := by omega
  have h2p : 2 ≤ p := by omega
  cases r with
  | lc xx =>
    have e := row3 h1p (assign h3 q) (x := .pref xx.1.1) (y := .pref xx.1.2) (z := .lc xx)
      (a := 1) (b := 1) (prefV_commute q _ _) (by simp only [assign, val_one_of h2p, pow_one])
      (prefV_pow q _) (prefV_pow q _)
    refine ⟨e.1, e.2.trans ?_⟩
    simp [GRow.rhs]
  | rel r =>
    have hv : assign h3 q (.pref ⟨0, 0, r.1⟩) = assign h3 q (.pref ⟨0, 0, P.nilPref w⟩) := by
      show prefV q ⟨0, 0, r.1⟩ = prefV q ⟨0, 0, P.nilPref w⟩
      simp only [prefV, tw_rel q r.2.1, FinPres.nilPref, tw_nil]
    have e := row2 h2p (assign h3 q) hv (prefV_pow q _)
    refine ⟨e.1, e.2.trans ?_⟩
    simp [GRow.rhs]
  | fx ι i =>
    have e := row3 h1p (assign h3 q) (x := .chain ι.side ⟨ι.letter, ι.idx, i⟩)
      (y := .pref ι.fixed) (z := .fx ι i) (a := 1) (b := 1) (chain_fixed_commute q ι i)
      (by simp only [assign, val_one_of h2p, pow_one]) (chainV_pow q _ _) (prefV_pow q _)
    refine ⟨e.1, e.2.trans ?_⟩
    simp [GRow.rhs]
  | lr c c' =>
    have e := row3 h1p (assign h3 q) (x := (.chain .L c : GVar p P w))
      (y := (.chain .R c' : GVar p P w)) (z := (.lr c c' : GVar p P w))
      (a := 1) (b := 1) (chain_chain_commute q c c')
      (by simp only [assign, val_one_of h2p, pow_one]) (chainV_pow q _ _) (chainV_pow q _ _)
    refine ⟨e.1, e.2.trans ?_⟩
    simp [GRow.rhs]
  | cube ι t =>
    obtain ⟨hc, hp⟩ := canon_row h3 t
    have hθ : ∀ x : CubeVar p × ZMod p, assign h3 q (ι.θ p x.1) ^ x.2.val =
        emb h3 q ι (canon p x.1 ^ x.2.val) := fun x => by rw [assign_θ, map_pow]
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      simp only [GRow.row, List.mem_map] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      show Commute (assign h3 q (ι.θ p x'.1)) (assign h3 q (ι.θ p y'.1))
      rw [assign_θ, assign_θ]
      exact (hc x' hx' y' hy').map _
    · show ((t.row.map fun x => (ι.θ p x.1, x.2)).map fun x => assign h3 q x.1 ^ x.2.val).prod =
        jV q ^ (0 : ZMod p).val
      rw [List.map_map, ZMod.val_zero, pow_zero]
      have e : ((fun x : GVar p P w × ZMod p => assign h3 q x.1 ^ x.2.val) ∘
          fun x : CubeVar p × ZMod p => (ι.θ p x.1, x.2)) =
          (emb h3 q ι) ∘ fun x : CubeVar p × ZMod p => canon p x.1 ^ x.2.val := by
        funext x
        exact hθ x
      rw [e, ← List.map_map, ← map_list_prod, hp, map_one]
  | link ι =>
    cases ι with
    | chain c =>
      have e := row2s h3 (assign h3 q) (x := .copy (.chain c) .z) (y := .pref c.fixed)
        (CInst.sgn_cases c) (assign_link h3 q c) (prefV_pow q _)
      refine ⟨e.1, e.2.trans ?_⟩
      simp [GRow.rhs]
    | endpt β =>
      have hv : assign (w := w) h3 q (.copy (.endpt β) .z) = assign h3 q (.endpt β) := by
        show emb h3 q (.endpt β) (canon p .z) = endptV q β
        rw [emb_z, kpath_endpt_eq_s rfl, kpath_endpt_eq_tau (j := p) (i := p - 2) (by omega),
          tau_ge (show p - 2 ≠ 0 by omega) (show ¬ (p - 2 ≤ p - 3) by omega),
          gam_endpt_one q (show (0 : ℕ) ≤ 1 by omega), gam_endpt_tw q (show ¬ (p ≤ 1) by omega),
          endptV]
        refine xg_congr rfl rfl ?_
        rw [one_mul, inv_inv]
      have e := row2 h2p (assign h3 q) hv (endptV_pow q β)
      refine ⟨e.1, e.2.trans ?_⟩
      simp [GRow.rhs]
  | final =>
    have hst : (Coord.s : Coord p P w) ≠ .t := by simp
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      simp only [GRow.row, List.mem_cons, List.mem_nil_iff, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact endptV_commute q _ _
    · show (endptV q true) ^ (1 : ZMod p).val * ((endptV q false) ^ (-1 : ZMod p).val * 1) =
        jV q ^ (1 : ZMod p).val
      rw [val_one_of h2p, val_neg_one_of h1p, pow_one, pow_one, mul_one, endptV, endptV, jV,
        xg_pow hst, xg_mul hst]
      refine xg_congr rfl rfl ?_
      simp only [FinPres.endPref, FinPres.nilPref, tw_nil, Units.val_one]
      rw [pmo_smul_one h1p, sub_eq_add_neg]

theorem assign_isSol [Fact p.Prime] (h3 : 3 ≤ p) (q : P.Grp →* Q) :
    (reduce p P w).IsSol (assign h3 q) (jV q) :=
  isSol_of_rows h3 _ _ (assign_pow h3 q) (jV_pow q) (assign_comm_jV h3 q) (assign_rows h3 q)

theorem jV_ne_one [Fact p.Prime] (q : P.Grp →* Q) (hq : q (P.word w) ≠ 1) :
    jV (p := p) (w := w) q ≠ 1 := by
  intro h
  have hst : (Coord.s : Coord p P w) ≠ .t := by simp
  have e := congrArg (fun g : GL (Coord p P w) (KQ p Q) =>
    (g : Matrix (Coord p P w) (Coord p P w) (KQ p Q)) .s .t) h
  simp only [jV, coe_xg hst, xm, Matrix.add_apply, Matrix.one_apply_ne hst,
    Matrix.single_apply_same, zero_add, Units.val_one] at e
  apply hq
  have e2 : ((tw q w : (KQ p Q)ˣ) : KQ p Q) = 1 := sub_eq_zero.mp e
  have e3 : MonoidAlgebra.of (ZMod p) Q (q (P.word w)) = MonoidAlgebra.of (ZMod p) Q 1 := by
    rw [map_one]
    exact e2
  exact MonoidAlgebra.of_injective e3

theorem finite_KQ [Fact p.Prime] (F : Type) [Group F] [Finite F] : Finite (KQ p F) := by
  exact Finite.of_injective (fun x : KQ p F => ⇑(MonoidAlgebra.coeffEquiv x))
    (fun a b h => MonoidAlgebra.coeffEquiv.injective (DFunLike.coe_injective h))

theorem J_ne_one_of_word [Fact p.Prime] (h3 : 3 ≤ p) (hw : P.word w ≠ 1) :
    (reduce p P w).J ≠ 1 :=
  (LinSys.J_ne_one_iff _).mpr ⟨_, inferInstance, assign h3 (MonoidHom.id P.Grp),
    jV (MonoidHom.id P.Grp), assign_isSol h3 _, jV_ne_one _ hw⟩

theorem nontrivialInFiniteQuotient_J_of_word [Fact p.Prime] (h3 : 3 ≤ p)
    (h : NontrivialInFiniteQuotient (P.word w)) :
    NontrivialInFiniteQuotient (reduce p P w).J := by
  obtain ⟨F, _, hF, φ, hφ⟩ := h
  have := finite_KQ (p := p) F
  have hM : Finite (Matrix (Coord p P w) (Coord p P w) (KQ p F)) :=
    inferInstanceAs (Finite (Coord p P w → Coord p P w → KQ p F))
  have hG : Finite (GL (Coord p P w) (KQ p F)) :=
    Finite.of_injective (fun u : GL (Coord p P w) (KQ p F) =>
      (u : Matrix (Coord p P w) (Coord p P w) (KQ p F))) fun _ _ h => Units.ext h
  rw [LinSys.nontrivialInFiniteQuotient_J_iff]
  exact ⟨GL (Coord p P w) (KQ p F), inferInstance, hG, assign h3 φ, jV φ,
    assign_isSol h3 φ, jV_ne_one φ hφ⟩

end B0040
