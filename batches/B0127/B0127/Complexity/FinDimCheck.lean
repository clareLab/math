module

public import B0127.Complexity.FinDimTest

@[expose] public section

namespace B0127

open B0060.Statements FreeStarAlgebra Primrec

abbrev FinDimCert : Type :=
  (ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ) × ℕ) × (Gen × Gen × ℕ × ℕ) × PolyCode × List PolyCode ×
    List PolyCode × PolyCode × PolyCode

abbrev RelCheckData : Type :=
  Statements.StructCode × ℕ × ℕ × ℕ × PolyCode × List PolyCode × List PolyCode

namespace Statements.StructCode

variable (c : StructCode)

def envP (Hs : List PolyCode) (g : Gen) : PolyCode :=
  bif c.isGenCodeB g then Hs.getD (c.genCodes.findIdx fun g' => decide (g' = g)) [] else []

def hermEnvP (Hs : List PolyCode) (g : Gen) : PolyCode := PolyCode.herm (c.envP Hs g)

def relCode (N Δ : ℕ) (Hs : List PolyCode) (p : Poly Gen) : PolyCode :=
  PolyCode.polyCode N Δ (MatCode.deg p) (c.hermEnvP Hs) p

def commCheckP (N Δ κ e r₀ c₀ : ℕ) (m : PolyCode) (Hs : List PolyCode) (g₀ g₀' : Gen)
    (W QW : PolyCode) : Bool :=
  PolyCode.eqv 1 (PolyCode.rep κ (PolyCode.mul 1 (PolyCode.entry r₀ c₀
    (c.relCode N Δ Hs (commPoly g₀ g₀'))) W ++ PolyCode.sign 1 (PolyCode.rep e (PolyCode.one 1))))
      (PolyCode.scal m QW)

def finDimTest (orac : Bool) (X : FinDimCert) : Bool :=
  decide (1 ≤ X.1.1) && decide (1 ≤ X.1.2.1) && decide (1 ≤ X.1.2.2.1) &&
    decide (1 ≤ X.1.2.2.2) && decide (1 ≤ X.2.1.2.2) &&
    PolyCode.signCheck X.2.2.2.1 X.2.1.1 X.2.1.2.1 X.2.1.2.2 &&
    c.isGenCodeB X.2.2.1.1 && c.isGenCodeB X.2.2.1.2.1 && decide (X.2.2.1.2.2.1 < X.1.1) &&
    decide (X.2.2.1.2.2.2 < X.1.1) &&
    (List.range (c.descList orac).length).all (fun i => PolyCode.eqv X.1.1
      (PolyCode.rep X.1.2.2.1 (c.relCode X.1.1 (2 * X.1.2.1) X.2.2.2.2.1
        (c.relPoly ((c.descList orac).getD i default))))
      (PolyCode.scal X.2.2.2.1 (X.2.2.2.2.2.1.getD i []))) &&
    c.commCheckP X.1.1 (2 * X.1.2.1) X.1.2.2.1 X.1.2.2.2 X.2.2.1.2.2.1 X.2.2.1.2.2.2 X.2.2.2.1
      X.2.2.2.2.1 X.2.2.1.1 X.2.2.1.2.1 X.2.2.2.2.2.2.1 X.2.2.2.2.2.2.2

theorem envP_of_not {Hs : List PolyCode} {g : Gen} (hg : ¬ c.IsGenCode g) : c.envP Hs g = [] := by
  rw [envP, ← isGenCodeB_iff] at *
  simp [hg]

theorem envP_map (F : Gen → PolyCode) {g : Gen} (hg : c.IsGenCode g) :
    c.envP (c.genCodes.map F) g = F g := by
  have hmem := (c.mem_genCodes).mpr hg
  have hlt : c.genCodes.findIdx (fun g' => decide (g' = g)) < c.genCodes.length :=
    List.findIdx_lt_length_of_exists ⟨g, hmem, by simp⟩
  have he := List.findIdx_getElem (w := hlt)
  rw [decide_eq_true_iff] at he
  rw [envP, (c.isGenCodeB_iff g).mpr hg, Bool.cond_true,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map, he]

theorem primrec_envP :
    Primrec fun y : (StructCode × List PolyCode) × Gen => y.1.1.envP y.1.2 y.2 :=
  (Primrec.cond (primrec_isGenCodeB.comp (fst.comp fst) snd)
    ((list_getD []).comp (snd.comp fst) (list_findIdx (primrec_genCodes.comp (fst.comp fst))
      (primrec_decide_eq snd (snd.comp fst)).to₂)) (const [])).of_eq fun _ => rfl

theorem primrec_hermEnvP :
    Primrec fun y : (StructCode × List PolyCode) × Gen => y.1.1.hermEnvP y.1.2 y.2 :=
  (list_append.comp primrec_envP (PolyCode.primrec_transpose.comp primrec_envP)).of_eq
    fun _ => rfl

theorem primrec_wordCodeP : Primrec fun y : ((StructCode × List PolyCode) × ℕ) × List Gen =>
    PolyCode.wordCode y.1.2 (y.1.1.1.hermEnvP y.1.1.2) y.2 :=
  (list_foldr snd (PolyCode.primrec_one.comp (snd.comp fst))
    (PolyCode.primrec_mul.comp (Primrec.pair (snd.comp (fst.comp fst))
      (Primrec.pair (primrec_hermEnvP.comp (Primrec.pair (fst.comp (fst.comp fst))
        (fst.comp snd))) (snd.comp snd)))).to₂).of_eq fun _ => rfl

theorem primrec_relCode : Primrec fun y : ((StructCode × List PolyCode) × ℕ × ℕ) × Poly Gen =>
    y.1.1.1.relCode y.1.2.1 y.1.2.2 y.1.1.2 y.2 := by
  have hctx := (fst : Primrec fun z : (((StructCode × List PolyCode) × ℕ × ℕ) × Poly Gen) ×
    (ℕ × List Gen) => z.1)
  have hN := fst.comp (snd.comp (fst.comp hctx))
  have hΔ := snd.comp (snd.comp (fst.comp hctx))
  have hK := primrec_deg.comp (snd.comp hctx)
  have hw := snd.comp (snd : Primrec fun z : (((StructCode × List PolyCode) × ℕ × ℕ) ×
    Poly Gen) × (ℕ × List Gen) => z.2)
  exact (list_flatMap snd (PolyCode.primrec_rep.comp
    (primrec_pow.comp hΔ (nat_sub.comp hK (list_length.comp hw)))
    (PolyCode.primrec_sign.comp (nat_div.comp (fst.comp snd) (const 2))
      (primrec_wordCodeP.comp (Primrec.pair (Primrec.pair (fst.comp (fst.comp hctx)) hN)
        hw)))).to₂).of_eq fun _ => rfl

theorem primrec_finDimTest (orac : Bool) :
    Primrec fun x : StructCode × FinDimCert => x.1.finDimTest orac x.2 := by
  have hc := (fst : Primrec fun x : StructCode × FinDimCert => x.1)
  have hX := (snd : Primrec fun x : StructCode × FinDimCert => x.2)
  have hN := fst.comp (fst.comp hX)
  have hδ := fst.comp (snd.comp (fst.comp hX))
  have hκ := fst.comp (snd.comp (snd.comp (fst.comp hX)))
  have he := snd.comp (snd.comp (snd.comp (fst.comp hX)))
  have hsd := fst.comp (snd.comp hX)
  have ha := fst.comp hsd
  have hb := fst.comp (snd.comp hsd)
  have hd := snd.comp (snd.comp hsd)
  have hg := fst.comp (snd.comp (snd.comp hX))
  have hg0 := fst.comp hg
  have hg1 := fst.comp (snd.comp hg)
  have hr0 := fst.comp (snd.comp (snd.comp hg))
  have hc0 := snd.comp (snd.comp (snd.comp hg))
  have hrest := snd.comp (snd.comp (snd.comp hX))
  have hm := fst.comp hrest
  have hHs := fst.comp (snd.comp hrest)
  have hQs := fst.comp (snd.comp (snd.comp hrest))
  have hW := fst.comp (snd.comp (snd.comp (snd.comp hrest)))
  have hQW := snd.comp (snd.comp (snd.comp (snd.comp hrest)))
  have hΔ := nat_mul.comp (const 2) hδ
  have hdesc := (list_getD default).comp ((primrec_descList orac).comp (hc.comp fst)) snd
  have hE := primrec_relCode.comp (Primrec.pair (Primrec.pair (Primrec.pair (hc.comp fst)
    (hHs.comp fst)) (Primrec.pair (hN.comp fst) (hΔ.comp fst)))
      (primrec_relPoly.comp (hc.comp fst) hdesc))
  have hrel := list_all (list_range.comp (list_length.comp ((primrec_descList orac).comp hc)))
    (PolyCode.primrec_eqv.comp (Primrec.pair (hN.comp fst) (Primrec.pair
      (PolyCode.primrec_rep.comp (hκ.comp fst) hE)
      (PolyCode.primrec_scal.comp (hm.comp fst) ((list_getD []).comp (hQs.comp fst) snd))))).to₂
  have hC := primrec_relCode.comp (Primrec.pair (Primrec.pair (Primrec.pair hc hHs)
    (Primrec.pair hN hΔ)) (primrec_commPoly.comp hg0 hg1))
  have hEnt := PolyCode.primrec_entry.comp (Primrec.pair (Primrec.pair hr0 hc0) hC)
  have hMul := PolyCode.primrec_mul.comp (Primrec.pair (const 1) (Primrec.pair hEnt hW))
  have hSub := PolyCode.primrec_sign.comp (const 1)
    (PolyCode.primrec_rep.comp he (PolyCode.primrec_one.comp (const 1)))
  have hcomm := PolyCode.primrec_eqv.comp (Primrec.pair (const 1) (Primrec.pair
    (PolyCode.primrec_rep.comp hκ (list_append.comp hMul hSub))
    (PolyCode.primrec_scal.comp hm hQW)))
  have hsign := PolyCode.primrec_signCheck.comp (Primrec.pair hm (Primrec.pair ha
    (Primrec.pair hb hd)))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
        (primrec_decide_le (const 1) hN) (primrec_decide_le (const 1) hδ))
        (primrec_decide_le (const 1) hκ)) (primrec_decide_le (const 1) he))
        (primrec_decide_le (const 1) hd)) hsign) (primrec_isGenCodeB.comp hc hg0))
      (primrec_isGenCodeB.comp hc hg1)) (primrec_decide_lt hr0 hN)) (primrec_decide_lt hc0 hN))
    hrel) hcomm).of_eq fun _ => rfl

end Statements.StructCode

end B0127
