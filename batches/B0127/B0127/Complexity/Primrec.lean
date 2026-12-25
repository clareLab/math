module

public import B0127.Complexity.Certificate
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0127

open B0060.Statements Primrec

section Generic

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem primrec_decide_eq [DecidableEq β] {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) :=
  (PrimrecRel.comp Primrec.eq hf hg).decide

theorem primrec_decide_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a < g a) :=
  (PrimrecRel.comp Primrec.nat_lt hf hg).decide

theorem primrec_decide_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≤ g a) :=
  (PrimrecRel.comp Primrec.nat_le hf hg).decide

end Generic

namespace Poly

variable {W : Type} [Primcodable W]

theorem primrec_mul : Primrec₂ (mul : Poly W → Poly W → Poly W) :=
  (list_flatMap fst (list_map (snd.comp fst) (Primrec.pair
    (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd))
    (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂).to₂).of_eq
    fun _ => rfl

theorem primrec_star : Primrec (star : Poly W → Poly W) :=
  (list_map Primrec.id (Primrec.pair (nat_mul.comp (const 3) (fst.comp snd))
    (list_reverse.comp (snd.comp snd))).to₂).of_eq fun _ => rfl

theorem primrec_unit : Primrec₂ (unit : ℕ → Poly W → Poly W) :=
  (list_map snd (Primrec.pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (snd.comp snd)).to₂).of_eq fun _ => rfl

theorem primrec_rep : Primrec₂ (rep : ℕ → Poly W → Poly W) :=
  (list_flatMap (list_range.comp fst) (snd.comp fst).to₂).of_eq fun _ => rfl

theorem primrec_ofWord : Primrec (ofWord : List W → Poly W) :=
  (list_cons.comp (Primrec.pair (const 0) Primrec.id) (const [])).of_eq fun _ => rfl

variable [DecidableEq W]

theorem primrec_count : Primrec fun x : Poly W × ℕ × List W => count x.1 x.2.1 x.2.2 := by
  have hc : PrimrecPred fun y : (Poly W × ℕ × List W) × (ℕ × List W) =>
      y.2.1 % 4 = y.1.2.1 ∧ y.2.2 = y.1.2.2 :=
    Primrec.primrecPred ((Primrec.and.comp (primrec_decide_eq
      (nat_mod.comp (fst.comp snd) (const 4)) (fst.comp (snd.comp fst)))
      (primrec_decide_eq (snd.comp snd) (snd.comp (snd.comp fst)))).of_eq fun _ => by
        simp [Bool.decide_and])
  exact (list_sum (list_map fst (Primrec.ite hc (const 1) (const 0)).to₂)).of_eq fun _ => rfl

theorem primrec_eqv : Primrec₂ (Eqv : Poly W → Poly W → Bool) := by
  have hc : ∀ (k : ℕ) {f : (Poly W × Poly W) × (ℕ × List W) → Poly W}, Primrec f →
      Primrec fun y : (Poly W × Poly W) × (ℕ × List W) => count (f y) k y.2.2 :=
    fun k f hf => primrec_count.comp (Primrec.pair hf (Primrec.pair (const k) (snd.comp snd)))
  have h1 := hc 0 (fst.comp fst)
  have h2 := hc 2 (snd.comp fst)
  have h3 := hc 0 (snd.comp fst)
  have h4 := hc 2 (fst.comp fst)
  have h5 := hc 1 (fst.comp fst)
  have h6 := hc 3 (snd.comp fst)
  have h7 := hc 1 (snd.comp fst)
  have h8 := hc 3 (fst.comp fst)
  refine (list_all (list_append.comp fst snd) (Primrec.and.comp
    (primrec_decide_eq (nat_add.comp h1 h2) (nat_add.comp h3 h4))
    (primrec_decide_eq (nat_add.comp h5 h6) (nat_add.comp h7 h8))).to₂).of_eq fun _ => ?_
  simp only [Eqv, Bool.decide_and]

end Poly

namespace Statements.StructCode

theorem primrec_size : Primrec StructCode.size :=
  (fst.comp (Primrec.of_equiv (e := StructCode.equivProd))).of_eq fun _ => rfl

theorem primrec_rels : Primrec StructCode.rels :=
  (snd.comp (Primrec.of_equiv (e := StructCode.equivProd))).of_eq fun _ => rfl

theorem primrec_relArity : Primrec₂ StructCode.relArity :=
  (fst.comp ((list_getD (0, [])).comp (primrec_rels.comp fst) snd)).of_eq fun _ => rfl

theorem primrec_relTuples : Primrec₂ StructCode.relTuples :=
  (snd.comp ((list_getD (0, [])).comp (primrec_rels.comp fst) snd)).of_eq fun _ => rfl

def isEltCodeB (c : StructCode) (l : List ℕ) : Bool :=
  decide (l.length = c.size * c.size) && l.all fun e => decide (e < c.size)

theorem isEltCodeB_iff (c : StructCode) (l : List ℕ) : c.isEltCodeB l = true ↔ c.IsEltCode l := by
  simp [isEltCodeB, IsEltCode]

theorem primrec_isEltCodeB : Primrec₂ isEltCodeB :=
  (Primrec.and.comp (primrec_decide_eq (list_length.comp snd)
    (nat_mul.comp (primrec_size.comp fst) (primrec_size.comp fst)))
    (list_all snd (primrec_decide_lt snd (primrec_size.comp (fst.comp fst))).to₂)).of_eq
    fun _ => rfl

def isGenCodeB (c : StructCode) (g : Gen) : Bool := c.isEltCodeB g.1 && decide (g.2 < c.size)

theorem isGenCodeB_iff (c : StructCode) (g : Gen) : c.isGenCodeB g = true ↔ c.IsGenCode g := by
  simp [isGenCodeB, IsGenCode, isEltCodeB_iff]

theorem primrec_isGenCodeB : Primrec₂ isGenCodeB :=
  (Primrec.and.comp (primrec_isEltCodeB.comp fst (fst.comp snd))
    (primrec_decide_lt (snd.comp snd) (primrec_size.comp fst))).of_eq fun _ => rfl

def isPowTupleB (c : StructCode) (R : ℕ) (ts : List (List ℕ)) : Bool :=
  decide (R < c.rels.length) && decide (ts.length = c.relArity R) && ts.all c.isEltCodeB &&
    (List.range (c.size * c.size)).all fun k =>
      (c.relTuples R).any fun l => decide (l = ts.map fun t => t.getD k 0)

theorem isPowTupleB_iff (c : StructCode) (R : ℕ) (ts : List (List ℕ)) :
    c.isPowTupleB R ts = true ↔ c.IsPowTuple R ts := by
  simp [isPowTupleB, IsPowTuple, isEltCodeB_iff, and_assoc]

theorem primrec_isPowTupleB :
    Primrec fun x : StructCode × ℕ × List (List ℕ) => x.1.isPowTupleB x.2.1 x.2.2 := by
  have hR := fst.comp (snd : Primrec fun x : StructCode × ℕ × List (List ℕ) => x.2)
  have hts := snd.comp (snd : Primrec fun x : StructCode × ℕ × List (List ℕ) => x.2)
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_decide_lt hR (list_length.comp (primrec_rels.comp fst)))
    (primrec_decide_eq (list_length.comp hts) (primrec_relArity.comp fst hR)))
    (list_all hts (primrec_isEltCodeB.comp (fst.comp fst) snd).to₂))
    (list_all (list_range.comp (nat_mul.comp (primrec_size.comp fst) (primrec_size.comp fst)))
      (list_any (primrec_relTuples.comp (fst.comp fst) (hR.comp fst))
        (primrec_decide_eq snd (list_map (hts.comp (fst.comp fst))
          ((list_getD 0).comp snd (snd.comp (fst.comp fst))).to₂)).to₂).to₂)).of_eq fun _ => rfl

end Statements.StructCode

end B0127
