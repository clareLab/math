module

public import B0060.Separation.Direct
public import B0127.Complexity.Primrec
public import Mathlib.Computability.Partrec

@[expose] public section

namespace B0127

open B0060 B0060.Statements Primrec

universe u

instance : Primcodable RelDesc := inferInstance

instance : Primcodable Term := inferInstance

instance : Primcodable Certificate := inferInstance

theorem list_zip_eq {α β : Type} [Inhabited α] [Inhabited β] (l : List α) (l' : List β) :
    l.zip l' = (List.range (min l.length l'.length)).map fun i => (l.getD i default,
      l'.getD i default) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
  have hi : i < min l.length l'.length := by simpa using h1
  rw [List.getD_eq_getElem _ _ (lt_of_lt_of_le hi (min_le_left _ _)),
    List.getD_eq_getElem _ _ (lt_of_lt_of_le hi (min_le_right _ _))]

theorem primrec_zip {α β : Type} [Primcodable α] [Primcodable β] [Inhabited α] [Inhabited β] :
    Primrec₂ (List.zip : List α → List β → List (α × β)) :=
  (list_map (list_range.comp ((Primrec.nat_min).comp (list_length.comp fst)
    (list_length.comp snd))) (Primrec.pair ((list_getD default).comp (fst.comp fst) snd)
      ((list_getD default).comp (snd.comp fst) snd)).to₂).of_eq
    fun p => (list_zip_eq p.1 p.2).symm

theorem primrec_pairList {α β : Type} [Primcodable α] [Primcodable β] {f g : α → β}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => [f a, g a] :=
  list_cons.comp hf (list_cons.comp hg (const []))

namespace Statements.StructCode

def validForbidB (c : StructCode) (x : ℕ × List (List ℕ) × List ℕ) : Bool :=
  c.isPowTupleB x.1 x.2.1 && decide (x.2.2.length = c.relArity x.1) &&
    x.2.2.all (fun a => decide (a < c.size)) &&
      !((c.relTuples x.1).any fun l => decide (l = x.2.2))

def validCommB (orac : Bool) (c : StructCode) (x : ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ) : Bool :=
  orac && c.isPowTupleB x.1 x.2.1 && decide (x.2.2.1 < c.relArity x.1) &&
    decide (x.2.2.2.1 < c.relArity x.1) && decide (x.2.2.2.2.1 < c.size) &&
      decide (x.2.2.2.2.2 < c.size)

def validDescB (c : StructCode) (orac : Bool) (d : RelDesc) : Bool :=
  Sum.elim (fun _ => true) (Sum.elim c.isEltCodeB (Sum.elim c.validForbidB
    (validCommB orac c))) d

theorem validDescB_iff (c : StructCode) (orac : Bool) (d : RelDesc) :
    c.validDescB orac d = true ↔ c.ValidDesc orac d := by
  rcases d with g | l | ⟨R, ts, ss⟩ | ⟨R, ts, i, j, a, b⟩
  · simp [validDescB, ValidDesc]
  · simp [validDescB, ValidDesc, isEltCodeB_iff]
  · simp only [validDescB, ValidDesc, validForbidB, Sum.elim_inl, Sum.elim_inr,
      Bool.and_eq_true, decide_eq_true_eq, isPowTupleB_iff, List.all_eq_true,
      Bool.not_eq_true', List.any_eq_false, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h hm => h _ hm rfl, fun h x hx hxs => h (hxs ▸ hx)⟩
  · simp [validDescB, ValidDesc, validCommB, isPowTupleB_iff, and_assoc]

theorem primrec_validForbidB : Primrec₂ validForbidB := by
  have hR := fst.comp (snd : Primrec fun y : StructCode × ℕ × List (List ℕ) × List ℕ => y.2)
  have hts := fst.comp (snd.comp (snd : Primrec fun y : StructCode × ℕ × List (List ℕ) ×
    List ℕ => y.2))
  have hss := snd.comp (snd.comp (snd : Primrec fun y : StructCode × ℕ × List (List ℕ) ×
    List ℕ => y.2))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_isPowTupleB.comp (Primrec.pair fst (Primrec.pair hR hts)))
    (primrec_decide_eq (list_length.comp hss) (primrec_relArity.comp fst hR)))
    (list_all hss (primrec_decide_lt snd (primrec_size.comp (fst.comp fst))).to₂))
    (Primrec.not.comp (list_any (primrec_relTuples.comp fst hR)
      (primrec_decide_eq snd (hss.comp fst)).to₂))).of_eq fun _ => rfl

theorem primrec_validCommB (orac : Bool) : Primrec₂ (validCommB orac) := by
  have hx := (snd : Primrec fun y : StructCode × ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ => y.2)
  have hR := fst.comp hx
  have hts := fst.comp (snd.comp hx)
  have hi := fst.comp (snd.comp (snd.comp hx))
  have hj := fst.comp (snd.comp (snd.comp (snd.comp hx)))
  have ha := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hx))))
  have hb := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hx))))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (const orac) (primrec_isPowTupleB.comp (Primrec.pair fst
      (Primrec.pair hR hts))))
    (primrec_decide_lt hi (primrec_relArity.comp fst hR)))
    (primrec_decide_lt hj (primrec_relArity.comp fst hR)))
    (primrec_decide_lt ha (primrec_size.comp fst)))
    (primrec_decide_lt hb (primrec_size.comp fst))).of_eq fun _ => rfl

theorem primrec_validDescB (orac : Bool) : Primrec₂ fun c d => validDescB c orac d := by
  have h3 : Primrec₂ fun (c : StructCode)
      (y : (ℕ × List (List ℕ) × List ℕ) ⊕ (ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ)) =>
        Sum.elim c.validForbidB (validCommB orac c) y :=
    (sumCasesOn snd (primrec_validForbidB.comp (fst.comp fst) snd).to₂
      ((primrec_validCommB orac).comp (fst.comp fst) snd).to₂).of_eq fun p => by
        rcases p with ⟨c, y | y⟩ <;> rfl
  have h2 : Primrec₂ fun (c : StructCode) (y : List ℕ ⊕
      (ℕ × List (List ℕ) × List ℕ) ⊕ (ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ)) =>
        Sum.elim c.isEltCodeB (Sum.elim c.validForbidB (validCommB orac c)) y :=
    (sumCasesOn snd (primrec_isEltCodeB.comp (fst.comp fst) snd).to₂
      (h3.comp (fst.comp fst) snd).to₂).of_eq fun p => by
        rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd (const true).to₂ (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
    rcases p with ⟨c, d | d⟩ <;> rfl

def relPolyIdem (g : Gen) : Poly Gen := [(0, [g, g]), (2, [g])]

def relPolySum (c : StructCode) (l : List ℕ) : Poly Gen :=
  (List.range c.size).map (fun a => (0, [(l, a)])) ++ [(2, [])]

def relPolyForbid (x : ℕ × List (List ℕ) × List ℕ) : Poly Gen := [(0, x.2.1.zip x.2.2)]

def relPolyComm (x : ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ) : Poly Gen :=
  [(0, [(x.2.1.getD x.2.2.1 [], x.2.2.2.2.1), (x.2.1.getD x.2.2.2.1 [], x.2.2.2.2.2)]),
    (2, [(x.2.1.getD x.2.2.2.1 [], x.2.2.2.2.2), (x.2.1.getD x.2.2.1 [], x.2.2.2.2.1)])]

theorem primrec_relPoly : Primrec₂ relPoly := by
  have hidem : Primrec relPolyIdem :=
    (primrec_pairList (Primrec.pair (const 0) (primrec_pairList Primrec.id Primrec.id))
      (Primrec.pair (const 2) (list_cons.comp Primrec.id (const [])))).of_eq fun _ => rfl
  have hsum : Primrec₂ relPolySum :=
    (list_append.comp (list_map (list_range.comp (primrec_size.comp fst))
      (Primrec.pair (const 0) (list_cons.comp (Primrec.pair (snd.comp fst) snd)
        (const []))).to₂) (const [(2, [])])).of_eq fun _ => rfl
  have hforbid : Primrec relPolyForbid :=
    (list_cons.comp (Primrec.pair (const 0) (primrec_zip.comp (fst.comp snd) (snd.comp snd)))
      (const [])).of_eq fun _ => rfl
  have hcomm : Primrec relPolyComm := by
    have hx := (snd : Primrec fun x : ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ => x.2)
    have hts := fst.comp hx
    have hi := fst.comp (snd.comp hx)
    have hj := fst.comp (snd.comp (snd.comp hx))
    have ha := fst.comp (snd.comp (snd.comp (snd.comp hx)))
    have hb := snd.comp (snd.comp (snd.comp (snd.comp hx)))
    have gi := Primrec.pair ((list_getD []).comp hts hi) ha
    have gj := Primrec.pair ((list_getD []).comp hts hj) hb
    exact (primrec_pairList (Primrec.pair (const 0) (primrec_pairList gi gj))
      (Primrec.pair (const 2) (primrec_pairList gj gi))).of_eq fun _ => rfl
  have h3 : Primrec₂ fun (_ : StructCode)
      (y : (ℕ × List (List ℕ) × List ℕ) ⊕ (ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ)) =>
        Sum.elim relPolyForbid relPolyComm y :=
    (sumCasesOn snd (hforbid.comp snd).to₂ (hcomm.comp snd).to₂).of_eq fun p => by
      rcases p with ⟨c, y | y⟩ <;> rfl
  have h2 : Primrec₂ fun (c : StructCode) (y : List ℕ ⊕
      (ℕ × List (List ℕ) × List ℕ) ⊕ (ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ)) =>
        Sum.elim (c.relPolySum) (Sum.elim relPolyForbid relPolyComm) y :=
    (sumCasesOn snd (hsum.comp (fst.comp fst) snd).to₂ (h3.comp (fst.comp fst) snd).to₂).of_eq
      fun p => by rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd (hidem.comp snd).to₂ (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
    rcases p with ⟨c, d | d | d | d⟩ <;> rfl

def validTermB (c : StructCode) (orac tr : Bool) (t : Term) : Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun x : ℕ × List Gen × RelDesc × List Gen =>
    c.validDescB orac x.2.2.1) (fun _ => tr)) t

theorem validTermB_iff (c : StructCode) (orac tr : Bool) (t : Term) :
    c.validTermB orac tr t = true ↔ c.ValidTerm orac tr t := by
  rcases t with b | ⟨u, s, d, s'⟩ | ⟨u, s, s'⟩
  · simp [validTermB, ValidTerm]
  · simp [validTermB, ValidTerm, validDescB_iff]
  · simp [validTermB, ValidTerm]

theorem primrec_validTermB (orac tr : Bool) : Primrec₂ fun c t => validTermB c orac tr t := by
  have h2 : Primrec₂ fun (c : StructCode)
      (y : (ℕ × List Gen × RelDesc × List Gen) ⊕ (ℕ × List Gen × List Gen)) =>
        Sum.elim (fun x : ℕ × List Gen × RelDesc × List Gen => c.validDescB orac x.2.2.1)
          (fun _ => tr) y :=
    (sumCasesOn snd ((primrec_validDescB orac).comp (fst.comp fst)
      (fst.comp (snd.comp (snd.comp snd)))).to₂ (const tr).to₂).of_eq fun p => by
        rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd (const true).to₂ (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
    rcases p with ⟨c, t | t⟩ <;> rfl

def termPolyRel (c : StructCode) (x : ℕ × List Gen × RelDesc × List Gen) : Poly Gen :=
  Poly.unit x.1 (Poly.mul (Poly.mul (Poly.ofWord x.2.1) (c.relPoly x.2.2.1))
    (Poly.ofWord x.2.2.2)) ++ Poly.star (Poly.unit x.1 (Poly.mul (Poly.mul
      (Poly.ofWord x.2.1) (c.relPoly x.2.2.1)) (Poly.ofWord x.2.2.2)))

theorem primrec_commTermPoly : Primrec commTermPoly := by
  have hq : Primrec fun x : ℕ × List Gen × List Gen =>
      Poly.unit x.1 (Poly.mul (Poly.ofWord x.2.1) (Poly.ofWord x.2.2) ++
        Poly.unit 2 (Poly.mul (Poly.ofWord x.2.2) (Poly.ofWord x.2.1))) :=
    Poly.primrec_unit.comp fst (list_append.comp
      (Poly.primrec_mul.comp (Poly.primrec_ofWord.comp (fst.comp snd))
        (Poly.primrec_ofWord.comp (snd.comp snd)))
      (Poly.primrec_unit.comp (const 2) (Poly.primrec_mul.comp
        (Poly.primrec_ofWord.comp (snd.comp snd)) (Poly.primrec_ofWord.comp (fst.comp snd)))))
  exact (list_append.comp hq (Poly.primrec_star.comp hq)).of_eq fun _ => rfl

theorem primrec_termPoly : Primrec₂ termPoly := by
  have hq : Primrec fun y : StructCode × (ℕ × List Gen × RelDesc × List Gen) =>
      Poly.unit y.2.1 (Poly.mul (Poly.mul (Poly.ofWord y.2.2.1) (y.1.relPoly y.2.2.2.1))
        (Poly.ofWord y.2.2.2.2)) :=
    Poly.primrec_unit.comp (fst.comp snd) (Poly.primrec_mul.comp (Poly.primrec_mul.comp
      (Poly.primrec_ofWord.comp (fst.comp (snd.comp snd)))
      (primrec_relPoly.comp fst (fst.comp (snd.comp (snd.comp snd)))))
      (Poly.primrec_ofWord.comp (snd.comp (snd.comp (snd.comp snd)))))
  have hrel : Primrec₂ termPolyRel :=
    (list_append.comp hq (Poly.primrec_star.comp hq)).of_eq fun _ => rfl
  have h2 : Primrec₂ fun (c : StructCode)
      (y : (ℕ × List Gen × RelDesc × List Gen) ⊕ (ℕ × List Gen × List Gen)) =>
        Sum.elim (c.termPolyRel) commTermPoly y :=
    (sumCasesOn snd (hrel.comp (fst.comp fst) snd).to₂
      (primrec_commTermPoly.comp snd).to₂).of_eq fun p => by
        rcases p with ⟨c, y | y⟩ <;> rfl
  exact (sumCasesOn snd (Poly.primrec_mul.comp (Poly.primrec_star.comp snd) snd).to₂
    (h2.comp (fst.comp fst) snd).to₂).of_eq fun p => by
      rcases p with ⟨c, t | t | t⟩ <;> rfl

end Statements.StructCode

theorem primrec_commPoly : Primrec₂ commPoly :=
  (primrec_pairList (Primrec.pair (const 0) (primrec_pairList fst snd))
    (Primrec.pair (const 2) (primrec_pairList snd fst))).of_eq fun _ => rfl

theorem primrec_boundPoly : Primrec fun x : ℕ × Gen × Gen => boundPoly x.1 x.2.1 x.2.2 := by
  have hc := primrec_commPoly.comp (fst.comp (snd : Primrec fun x : ℕ × Gen × Gen => x.2))
    (snd.comp (snd : Primrec fun x : ℕ × Gen × Gen => x.2))
  exact (list_append.comp (const (Poly.one : Poly Gen)) (Poly.primrec_unit.comp (const 2)
    (Poly.primrec_rep.comp fst (Poly.primrec_mul.comp (Poly.primrec_star.comp hc) hc)))).of_eq
    fun _ => rfl

namespace Statements.StructCode

def checkB (c : StructCode) (orac tr : Bool) (h : ℕ) (g g' : Gen) (cert : Certificate) : Bool :=
  decide (1 ≤ cert.1) && cert.2.all (fun t => c.validTermB orac tr t.2) &&
    Poly.Eqv (Poly.rep cert.1 (boundPoly h g g'))
      (cert.2.flatMap fun t => Poly.rep t.1 (c.termPoly t.2))

theorem checkB_iff (c : StructCode) (orac tr : Bool) (h : ℕ) (g g' : Gen) (cert : Certificate) :
    c.checkB orac tr h g g' cert = true ↔ c.IsCertificate orac tr h g g' cert := by
  simp only [checkB, IsCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    validTermB_iff, Poly.eqv_iff, and_assoc]

theorem primrec_checkB (orac tr : Bool) : Primrec fun x : StructCode × (ℕ × Gen × Gen) ×
    Certificate => x.1.checkB orac tr x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 := by
  have hcert := snd.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × Certificate =>
    x.2)
  have hN := fst.comp hcert
  have hT := snd.comp hcert
  have hv : Primrec₂ fun (x : StructCode × (ℕ × Gen × Gen) × Certificate) (t : ℕ × Term) =>
      x.1.validTermB orac tr t.2 :=
    (primrec_validTermB orac tr).comp (fst.comp fst) (snd.comp snd)
  have hr : Primrec₂ fun (x : StructCode × (ℕ × Gen × Gen) × Certificate) (t : ℕ × Term) =>
      Poly.rep t.1 (x.1.termPoly t.2) :=
    Poly.primrec_rep.comp (fst.comp snd) (primrec_termPoly.comp (fst.comp fst) (snd.comp snd))
  exact (Primrec.and.comp (Primrec.and.comp (primrec_decide_le (const 1) hN) (list_all hT hv))
    (Poly.primrec_eqv.comp (Poly.primrec_rep.comp hN (primrec_boundPoly.comp
      (fst.comp (snd : Primrec fun x : StructCode × (ℕ × Gen × Gen) × Certificate => x.2))))
      (list_flatMap hT hr))).of_eq fun _ => rfl

def piTwoTest (orac tr : Bool) (x : StructCode × ℕ × ℕ) : Bool :=
  decide (x.1.size = 0) || (!(x.1.isGenCodeB (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.1 &&
    x.1.isGenCodeB (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.2) ||
      x.1.checkB orac tr ((Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).1 + 1)
        (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.1 (Denumerable.ofNat (ℕ × Gen × Gen) x.2.1).2.2
          (Denumerable.ofNat Certificate x.2.2))

theorem primrec_piTwoTest (orac tr : Bool) : Primrec (piTwoTest orac tr) := by
  have hq := (Primrec.ofNat (ℕ × Gen × Gen)).comp (fst.comp (snd : Primrec fun x :
    StructCode × ℕ × ℕ => x.2))
  have hm := (Primrec.ofNat Certificate).comp (snd.comp (snd : Primrec fun x :
    StructCode × ℕ × ℕ => x.2))
  exact (Primrec.or.comp (primrec_decide_eq (primrec_size.comp fst) (const 0))
    (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
      (primrec_isGenCodeB.comp fst (fst.comp (snd.comp hq)))
      (primrec_isGenCodeB.comp fst (snd.comp (snd.comp hq)))))
      ((primrec_checkB orac tr).comp (Primrec.pair fst (Primrec.pair
        (Primrec.pair (succ.comp (fst.comp hq)) (snd.comp hq)) hm))))).of_eq fun _ => rfl

theorem piTwoTest_iff (orac tr : Bool) (c : StructCode) (n m : ℕ) :
    piTwoTest orac tr (c, n, m) = true ↔ c.size = 0 ∨
      ¬(c.IsGenCode (Denumerable.ofNat (ℕ × Gen × Gen) n).2.1 ∧
        c.IsGenCode (Denumerable.ofNat (ℕ × Gen × Gen) n).2.2) ∨
      c.IsCertificate orac tr ((Denumerable.ofNat (ℕ × Gen × Gen) n).1 + 1)
        (Denumerable.ofNat (ℕ × Gen × Gen) n).2.1 (Denumerable.ofNat (ℕ × Gen × Gen) n).2.2
          (Denumerable.ofNat Certificate m) := by
  unfold piTwoTest
  generalize Denumerable.ofNat (ℕ × Gen × Gen) n = q
  generalize Denumerable.ofNat Certificate m = cert
  have e : (c.isGenCodeB q.2.1 && c.isGenCodeB q.2.2) = false ↔
      ¬(c.IsGenCode q.2.1 ∧ c.IsGenCode q.2.2) := by
    rw [← isGenCodeB_iff, ← isGenCodeB_iff]
    cases c.isGenCodeB q.2.1 <;> cases c.isGenCodeB q.2.2 <;> simp
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', checkB_iff, e]

theorem forall_exists_piTwoTest_iff (orac tr : Bool) (c : StructCode) (hc : c.size ≠ 0) :
    (∀ n, ∃ m, piTwoTest orac tr (c, n, m) = true) ↔ ∀ h, 1 ≤ h → ∀ g g', c.IsGenCode g →
      c.IsGenCode g' → ∃ cert, c.IsCertificate orac tr h g g' cert := by
  simp only [piTwoTest_iff]
  constructor
  · intro H h hh g g' hg hg'
    obtain ⟨m, hm⟩ := H (Encodable.encode (h - 1, g, g'))
    rw [Denumerable.ofNat_encode] at hm
    rcases hm with hm | hm | hm
    · exact absurd hm hc
    · exact absurd ⟨hg, hg'⟩ hm
    · rw [Nat.sub_add_cancel hh] at hm
      exact ⟨_, hm⟩
  · intro H n
    by_cases hv : c.IsGenCode (Denumerable.ofNat (ℕ × Gen × Gen) n).2.1 ∧
        c.IsGenCode (Denumerable.ofNat (ℕ × Gen × Gen) n).2.2
    · obtain ⟨cert, hcert⟩ := H _ (Nat.succ_le_succ (Nat.zero_le _)) _ _ hv.1 hv.2
      exact ⟨Encodable.encode cert, Or.inr (Or.inr (by rwa [Denumerable.ofNat_encode]))⟩
    · exact ⟨0, Or.inr (Or.inl hv)⟩

theorem hasGadget_iff_piTwoTest (orac : Bool) (c : StructCode) :
    HasGadget cstarModel.{u} orac c.toStruct ↔
      ∀ n, ∃ m, piTwoTest orac false (c, n, m) = true := by
  by_cases hc : c.size = 0
  · exact ⟨fun _ n => ⟨0, (piTwoTest_iff orac false c n 0).mpr (Or.inl hc)⟩, fun _ =>
      c.hasGadget_of_size_eq_zero cstarModel.{u} pointAlg_mem.2.2.2 orac hc⟩
  · rw [c.hasGadget_iff_certificates orac (Nat.pos_of_ne_zero hc),
      forall_exists_piTwoTest_iff orac false c hc]

end Statements.StructCode

theorem isPiTwo_cstarModel (orac : Bool) :
    Statements.IsPiTwo (Statements.HasGadgetCode cstarModel.{u} orac) :=
  ⟨Statements.StructCode.piTwoTest orac false,
    (Statements.StructCode.primrec_piTwoTest orac false).to_comp,
    fun c => Statements.StructCode.hasGadget_iff_piTwoTest orac c⟩

theorem isPiTwo_traceModel (orac : Bool) :
    Statements.IsPiTwo (Statements.HasGadgetCode traceModel.{u} orac) :=
  ⟨Statements.StructCode.piTwoTest orac false,
    (Statements.StructCode.primrec_piTwoTest orac false).to_comp,
    fun c => trace_gadget_iff.1.trans (Statements.StructCode.hasGadget_iff_piTwoTest orac c)⟩

end B0127
