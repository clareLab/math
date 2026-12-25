module

public import B0127.Coding.GameLists
public import B0127.Complexity.PiTwo

@[expose] public section

namespace B0127

open HaltingGameValue Encodable Primrec

section Basic

variable {α : Type} [Primcodable α]

theorem primrec_tripleList {f h k : α → ℕ} (hf : Primrec f) (hh : Primrec h) (hk : Primrec k) :
    Primrec fun a => [f a, h a, k a] :=
  list_cons.comp hf (primrec_pairList hh hk)

theorem primrec_decodeList : Primrec decodeList :=
  (option_getD.comp (Primrec.decode (α := List ℕ)) (const [])).of_eq fun _ => rfl

theorem primrec_baseVar : Primrec baseVar :=
  primrec_pairList (const 0) Primrec.encode

theorem primrec_baseConst : Primrec baseConst :=
  primrec_pairList (const 2) Primrec.encode

theorem primrec_baseVal : Primrec₂ baseVal :=
  primrec_baseConst.comp (primrec_tripleList (const 3) (Primrec.encode.comp fst)
    (Primrec.encode.comp snd))

theorem primrec_baseBit : Primrec baseBit :=
  primrec_baseConst.comp (list_cons.comp Primrec.id (const []))

theorem primrec_tupleCode : Primrec tupleCode :=
  Primrec.encode.comp (list_map Primrec.id (Primrec.encode.comp snd).to₂)

theorem primrec_headI_eq (c : ℕ) {f : α → List ℕ} (hf : Primrec f) :
    PrimrecPred fun a => (f a).headI = c :=
  PrimrecRel.comp Primrec.eq (list_headI.comp hf) (const c)

theorem primrec_getI {f : α → List ℕ} {h : α → ℕ} (hf : Primrec f) (hh : Primrec h) :
    Primrec fun a => (f a).getI (h a) :=
  list_getI.comp hf hh

end Basic

namespace GameData

theorem primrec_n : Primrec fun g : GameData => g.nX + 1 := succ.comp primrec_nX

theorem primrec_k : Primrec fun g : GameData => g.nA + 1 := succ.comp primrec_nA

theorem primrec_varCodes : Primrec varCodes :=
  (list_flatMap (list_range.comp primrec_n) (list_map (list_range.comp (primrec_k.comp fst))
    (primrec_pairList (snd.comp fst) snd).to₂).to₂).of_eq fun _ => rfl

theorem primrec_forbCodes : Primrec forbCodes := by
  have hg : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hx : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hy : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ => c.1.1.2 :=
    snd.comp (fst.comp fst)
  have ha : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ => c.1.2 := snd.comp fst
  have hb : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ => c.2 := snd
  have hf := primrec_forbB.comp (Primrec.pair hg (Primrec.pair hx (Primrec.pair hy
    (Primrec.pair ha hb))))
  have hin : Primrec fun c : (((GameData × ℕ) × ℕ) × ℕ) × ℕ =>
      if forbB c.1.1.1.1 c.1.1.1.2 c.1.1.2 c.1.2 c.2 = true
        then [[1, c.1.1.1.2, c.1.1.2, c.1.2, c.2]] else [] :=
    Primrec.ite (PrimrecRel.comp Primrec.eq hf (const true))
      (list_cons.comp (list_cons.comp (const 1) (list_cons.comp hx (list_cons.comp hy
        (list_cons.comp ha (list_cons.comp hb (const [])))))) (const [])) (const [])
  exact (list_flatMap (list_range.comp primrec_n)
    (list_flatMap (list_range.comp (primrec_n.comp fst))
      (list_flatMap (list_range.comp (primrec_k.comp (fst.comp fst)))
        (list_flatMap (list_range.comp (primrec_k.comp (fst.comp (fst.comp fst))))
          hin.to₂).to₂).to₂).to₂).of_eq fun _ => rfl

theorem primrec_conCodes : Primrec conCodes :=
  (list_append.comp (list_map (list_range.comp primrec_n) (primrec_pairList (const 0) snd).to₂)
    primrec_forbCodes).of_eq fun _ => rfl

theorem primrec_conArity : Primrec₂ conArity :=
  (Primrec.ite (primrec_headI_eq 0 snd) (primrec_k.comp fst) (const 2)).of_eq fun _ => rfl

theorem primrec_scopeCode : Primrec₂ scopeCode := by
  have h1 : Primrec fun p : List ℕ × ℕ => p.1.getI 1 := primrec_getI fst (const 1)
  refine (Primrec.ite (primrec_headI_eq 0 fst) (primrec_pairList h1 snd)
    (Primrec.ite (PrimrecRel.comp Primrec.eq snd (const 0))
      (primrec_pairList h1 (primrec_getI fst (const 3)))
      (primrec_pairList (primrec_getI fst (const 2)) (primrec_getI fst (const 4))))).of_eq
    fun _ => rfl

theorem primrec_oneHotCodes : Primrec oneHotCodes :=
  (list_flatMap (primrec_allLists.comp (const [0, 1]) primrec_k)
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt (list_idxOf.comp (const 1) snd)
      (list_length.comp snd)) (list_cons.comp snd (const [])) (const [])).to₂).of_eq
    fun _ => rfl

theorem primrec_allowedCodes : Primrec₂ allowedCodes :=
  (Primrec.ite (primrec_headI_eq 0 snd) (primrec_oneHotCodes.comp fst)
    (const [[0, 0], [0, 1], [1, 0]])).of_eq fun _ => rfl

theorem primrec_zCodes : Primrec zCodes :=
  (list_append.comp (list_append.comp
    (list_map primrec_varCodes (primrec_pairList (const 0) (Primrec.encode.comp snd)).to₂)
    (list_map primrec_conCodes (primrec_pairList (const 1) (Primrec.encode.comp snd)).to₂))
    (const [[2], [3]])).of_eq fun _ => rfl

theorem primrec_valCodes : Primrec₂ valCodes :=
  (Primrec.ite (primrec_headI_eq 1 snd)
    (primrec_allowedCodes.comp fst (primrec_decodeList.comp (primrec_getI snd (const 1))))
    (const [[0], [1]])).of_eq fun _ => rfl

theorem primrec_tableCodes : Primrec tableCodes :=
  (list_append.comp (list_append.comp
    (list_map primrec_zCodes (primrec_pairList (const 0) (Primrec.encode.comp snd)).to₂)
    (list_flatMap primrec_conCodes (list_map (list_range.comp primrec_conArity)
      (primrec_tripleList (const 1) (Primrec.encode.comp (snd.comp fst)) snd).to₂).to₂))
    (const [[2], [3], [4]])).of_eq fun _ => rfl

theorem primrec_constCodes : Primrec constCodes :=
  (list_append.comp (list_append.comp (const [[0], [1], [2]])
    (list_flatMap primrec_zCodes (list_map primrec_valCodes
      (primrec_tripleList (const 3) (Primrec.encode.comp (snd.comp fst))
        (Primrec.encode.comp snd)).to₂).to₂))
    (list_map primrec_tableCodes (primrec_pairList (const 4) (Primrec.encode.comp snd)).to₂)).of_eq
    fun _ => rfl

theorem primrec_baseCodes : Primrec baseCodes :=
  (list_append.comp (list_append.comp (list_map primrec_zCodes (primrec_baseVar.comp snd).to₂)
    (const [[1]])) (list_map primrec_constCodes (primrec_baseConst.comp snd).to₂)).of_eq
    fun _ => rfl

theorem primrec_rowsE : Primrec₂ rowsE :=
  (list_cons.comp (list_cons.comp (const [1]) (list_cons.comp (primrec_baseVar.comp snd)
    (const []))) (list_map primrec_valCodes (list_cons.comp (const (baseConst [2]))
      (list_cons.comp (primrec_baseVal.comp (snd.comp fst) snd) (const []))).to₂)).of_eq
    fun _ => rfl

theorem primrec_rowsG : Primrec fun p : GameData × List ℕ × ℕ => rowsG p.1 p.2.1 p.2.2 := by
  have hc : Primrec fun p : GameData × List ℕ × ℕ => p.2.1 := fst.comp snd
  have hi : Primrec fun p : GameData × List ℕ × ℕ => p.2.2 := snd.comp snd
  have hv1 : Primrec fun p : GameData × List ℕ × ℕ => [1, encode p.2.1] :=
    primrec_pairList (const 1) (Primrec.encode.comp hc)
  have hv2 : Primrec fun p : GameData × List ℕ × ℕ => [0, encode (scopeCode p.2.1 p.2.2)] :=
    primrec_pairList (const 0) (Primrec.encode.comp (primrec_scopeCode.comp hc hi))
  refine (list_cons.comp (list_cons.comp (primrec_baseVar.comp hv1)
    (list_cons.comp (primrec_baseVar.comp hv2) (const [])))
    (list_map (primrec_allowedCodes.comp fst hc)
      (list_cons.comp (primrec_baseVal.comp (hv1.comp fst) snd)
        (list_cons.comp (primrec_baseVal.comp (hv2.comp fst)
          (list_cons.comp (primrec_getI snd (hi.comp fst)) (const []))) (const []))).to₂)).of_eq
    fun _ => rfl

theorem primrec_rowsM : Primrec rowsM :=
  (list_append.comp
    (list_map primrec_baseCodes (list_cons.comp (const (baseBit 1))
      (list_cons.comp snd (list_cons.comp snd (const [])))).to₂)
    (list_map primrec_baseCodes (list_cons.comp (const (baseBit 0))
      (list_cons.comp snd (list_cons.comp (const (baseBit 0)) (const [])))).to₂)).of_eq
    fun _ => rfl

theorem primrec_rowCodes : Primrec₂ rowCodes := by
  have hz : Primrec fun p : GameData × List ℕ => decodeList (p.2.getI 1) :=
    primrec_decodeList.comp (primrec_getI snd (const 1))
  exact (Primrec.ite (primrec_headI_eq 0 snd) (primrec_rowsE.comp fst hz)
    (Primrec.ite (primrec_headI_eq 1 snd)
      (primrec_rowsG.comp (Primrec.pair fst (Primrec.pair hz (primrec_getI snd (const 2)))))
      (Primrec.ite (primrec_headI_eq 2 snd) (const rowsNOT)
        (Primrec.ite (primrec_headI_eq 3 snd) (const rowsAND) (primrec_rowsM.comp fst))))).of_eq
    fun _ => rfl

theorem primrec_eltCodes : Primrec eltCodes :=
  (list_append.comp
    (list_map primrec_baseCodes (primrec_pairList (const 0) (Primrec.encode.comp snd)).to₂)
    (list_flatMap primrec_tableCodes (list_map primrec_rowCodes
      (primrec_tripleList (const 1) (Primrec.encode.comp (snd.comp fst))
        (primrec_tupleCode.comp snd)).to₂).to₂)).of_eq fun _ => rfl

theorem primrec_readCode : Primrec₂ readCode := by
  have hj : Primrec fun p : ℕ × List ℕ => p.1 := fst
  have hx : Primrec fun p : ℕ × List ℕ => p.2 := snd
  have ht : Primrec fun p : ℕ × List ℕ => decodeList (p.2.getI 2) :=
    primrec_decodeList.comp (primrec_getI hx (const 2))
  have hz : Primrec fun _ : ℕ × List ℕ => [0, encode (baseConst [0])] := const _
  exact (Primrec.ite (primrec_headI_eq 0 hx)
    (Primrec.ite (PrimrecRel.comp Primrec.eq hj (const 3)) hz hx)
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hj (list_length.comp ht))
      (primrec_pairList (const 0) (primrec_getI ht hj))
      (Primrec.ite (PrimrecRel.comp Primrec.eq hj (const 3))
        (primrec_pairList (const 0) (Primrec.encode.comp (primrec_baseConst.comp
          (primrec_pairList (const 4) (primrec_getI hx (const 1)))))) hz))).of_eq fun _ => rfl

theorem primrec_chainOf : Primrec chainOf := by
  have hel : Primrec fun p : List (List ℕ) × ℕ => [0, encode (baseConst (p.1.getI p.2))] :=
    primrec_pairList (const 0) (Primrec.encode.comp (primrec_baseConst.comp
      (list_getI.comp fst snd)))
  exact (list_map (list_range.comp (nat_sub.comp list_length (const 1)))
    (Primrec.pair hel (hel.comp (Primrec.pair fst (succ.comp snd)))).to₂).of_eq fun _ => rfl

theorem primrec_chainCodes : Primrec chainCodes :=
  primrec_chainOf.comp (primrec_dedupList.comp primrec_constCodes)

theorem primrec_graphCodes (j : ℕ) : Primrec fun g => graphCodes g j :=
  (list_map primrec_eltCodes (Primrec.pair snd (primrec_readCode.comp (const j) snd)).to₂).of_eq
    fun _ => rfl

theorem primrec_structCode : Primrec structCode :=
  (primrec_binaryCode primrec_eltCodes primrec_chainCodes (primrec_graphCodes 0)
    (primrec_graphCodes 1) (primrec_graphCodes 2) (primrec_graphCodes 3)).of_eq fun _ => rfl

end GameData

end B0127
