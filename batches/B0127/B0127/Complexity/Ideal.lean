module

public import B0127.Complexity.Certificate
public import Mathlib.RingTheory.Congruence.Defs

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra

abbrev RelDescExt : Type := RelDesc ⊕ (List ℕ × ℕ × ℕ) ⊕ (ℕ × List (List ℕ) × List ℕ)

abbrev SquareTerm : Type := ℕ × List Gen × (Gen × Gen) × List Gen × (Gen × Gen) × List Gen

abbrev IdealTerm : Type := ℕ × List Gen × RelDescExt × List Gen

abbrev Witness : Type := List (SquareTerm ⊕ IdealTerm)

theorem word_eq_prod (s : List Gen) : word s = (s.map gen).prod := by
  induction s with
  | nil => rfl
  | cons g s ih => rw [word_cons, ih, List.map_cons, List.prod_cons]

noncomputable def commutator (g g' : Gen) : FreeStarAlgebra Gen := gen g * gen g' - gen g' * gen g

def IsIntComb (x : FreeStarAlgebra Gen) : Prop :=
  ∃ L : List (ℤ × List Gen), x = (L.map fun p => p.1 • word p.2).sum

namespace IsIntComb

theorem of_word (s : List Gen) : IsIntComb (word s) := ⟨[(1, s)], by simp⟩

theorem add {x y : FreeStarAlgebra Gen} (hx : IsIntComb x) (hy : IsIntComb y) :
    IsIntComb (x + y) := by
  obtain ⟨L, rfl⟩ := hx
  obtain ⟨L', rfl⟩ := hy
  exact ⟨L ++ L', by rw [List.map_append, List.sum_append]⟩

theorem zsmul (n : ℤ) {x : FreeStarAlgebra Gen} (hx : IsIntComb x) : IsIntComb (n • x) := by
  obtain ⟨L, rfl⟩ := hx
  refine ⟨L.map fun p => (n * p.1, p.2), ?_⟩
  rw [List.smul_sum, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, mul_smul]

theorem word_mul (s : List Gen) {x : FreeStarAlgebra Gen} (hx : IsIntComb x) :
    IsIntComb (word s * x) := by
  obtain ⟨L, rfl⟩ := hx
  refine ⟨L.map fun p => (p.1, s ++ p.2), ?_⟩
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, word_append, mul_smul_comm]

theorem mul {x y : FreeStarAlgebra Gen} (hx : IsIntComb x) (hy : IsIntComb y) :
    IsIntComb (x * y) := by
  obtain ⟨L, rfl⟩ := hx
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, add_mul, smul_mul_assoc]
    exact (zsmul p.1 (word_mul p.2 hy)).add ih

theorem one : IsIntComb 1 := of_word []

theorem of_gen (g : Gen) : IsIntComb (gen g) := of_word [g]

theorem intCast (n : ℤ) : IsIntComb (n : FreeStarAlgebra Gen) := by
  rw [← zsmul_one]
  exact zsmul n one

end IsIntComb

namespace Statements.StructCode

variable (c : StructCode)

def ValidDescExt (orac : Bool) : RelDescExt → Prop
  | .inl d => c.ValidDesc orac d
  | .inr (.inl (l, a, b)) => c.IsEltCode l ∧ a < c.size ∧ b < c.size ∧ a ≠ b
  | .inr (.inr (R, ts, ss)) => c.IsPowTuple R ts ∧ ss.length = c.relArity R ∧
      (∀ a ∈ ss, a < c.size) ∧ ss ∉ c.relTuples R

def relPolyExt : RelDescExt → Poly Gen
  | .inl d => c.relPoly d
  | .inr (.inl (l, a, b)) => [(0, [(l, a), (l, b)])]
  | .inr (.inr (_, ts, ss)) => [(0, (ts.zip ss).reverse)]

noncomputable def squareTermVal : SquareTerm → FreeStarAlgebra Gen
  | (u, s, (g₁, g₂), s', (g₃, g₄), s'') =>
      Complex.I ^ u • (word s * commutator g₁ g₂ * word s' * commutator g₃ g₄ * word s'')

noncomputable def idealTermVal : IdealTerm → FreeStarAlgebra Gen
  | (u, s, d, s') => Complex.I ^ u • (word s * (c.relPolyExt d).val * word s')

noncomputable def termVal : SquareTerm ⊕ IdealTerm → FreeStarAlgebra Gen :=
  Sum.elim squareTermVal c.idealTermVal

noncomputable def witnessVal (W : Witness) : FreeStarAlgebra Gen := (W.map c.termVal).sum

def ValidWitnessTerm (orac : Bool) : SquareTerm ⊕ IdealTerm → Prop
  | .inl (_, _, (g₁, g₂), _, (g₃, g₄), _) =>
      c.IsGenCode g₁ ∧ c.IsGenCode g₂ ∧ c.IsGenCode g₃ ∧ c.IsGenCode g₄
  | .inr (_, _, d, _) => c.ValidDescExt orac d

def IsWitnessValue (orac : Bool) (x : FreeStarAlgebra Gen) : Prop :=
  ∃ W : Witness, (∀ t ∈ W, c.ValidWitnessTerm orac t) ∧ c.witnessVal W = x

def shiftTerm (v : ℕ) : SquareTerm ⊕ IdealTerm → SquareTerm ⊕ IdealTerm
  | .inl (u, s, q, s', q', s'') => .inl (v + u, s, q, s', q', s'')
  | .inr (u, s, d, s') => .inr (v + u, s, d, s')

def prefixTerm (w : List Gen) : SquareTerm ⊕ IdealTerm → SquareTerm ⊕ IdealTerm
  | .inl (u, s, q, s', q', s'') => .inl (u, w ++ s, q, s', q', s'')
  | .inr (u, s, d, s') => .inr (u, w ++ s, d, s')

def suffixTerm (w : List Gen) : SquareTerm ⊕ IdealTerm → SquareTerm ⊕ IdealTerm
  | .inl (u, s, q, s', q', s'') => .inl (u, s, q, s', q', s'' ++ w)
  | .inr (u, s, d, s') => .inr (u, s, d, s' ++ w)

variable {c}

theorem termVal_shiftTerm (v : ℕ) (t : SquareTerm ⊕ IdealTerm) :
    c.termVal (shiftTerm v t) = Complex.I ^ v • c.termVal t := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;>
    simp [shiftTerm, termVal, squareTermVal, idealTermVal, pow_add, mul_smul]

theorem termVal_prefixTerm (w : List Gen) (t : SquareTerm ⊕ IdealTerm) :
    c.termVal (prefixTerm w t) = word w * c.termVal t := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;>
    simp [prefixTerm, termVal, squareTermVal, idealTermVal, word_append, mul_assoc]

theorem termVal_suffixTerm (w : List Gen) (t : SquareTerm ⊕ IdealTerm) :
    c.termVal (suffixTerm w t) = c.termVal t * word w := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;>
    simp [suffixTerm, termVal, squareTermVal, idealTermVal, word_append, mul_assoc]

theorem validWitnessTerm_shiftTerm {orac : Bool} (v : ℕ) {t : SquareTerm ⊕ IdealTerm}
    (ht : c.ValidWitnessTerm orac t) : c.ValidWitnessTerm orac (shiftTerm v t) := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;> exact ht

theorem validWitnessTerm_prefixTerm {orac : Bool} (w : List Gen) {t : SquareTerm ⊕ IdealTerm}
    (ht : c.ValidWitnessTerm orac t) : c.ValidWitnessTerm orac (prefixTerm w t) := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;> exact ht

theorem validWitnessTerm_suffixTerm {orac : Bool} (w : List Gen) {t : SquareTerm ⊕ IdealTerm}
    (ht : c.ValidWitnessTerm orac t) : c.ValidWitnessTerm orac (suffixTerm w t) := by
  rcases t with ⟨u, s, ⟨g₁, g₂⟩, s', ⟨g₃, g₄⟩, s''⟩ | ⟨u, s, d, s'⟩ <;> exact ht

namespace IsWitnessValue

variable {orac : Bool}

theorem zero : c.IsWitnessValue orac 0 := ⟨[], by simp, rfl⟩

theorem add {x y : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x)
    (hy : c.IsWitnessValue orac y) : c.IsWitnessValue orac (x + y) := by
  obtain ⟨W, hW, rfl⟩ := hx
  obtain ⟨W', hW', rfl⟩ := hy
  refine ⟨W ++ W', fun t ht => ?_, by simp [witnessVal]⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact hW t ht
  · exact hW' t ht

theorem smul_I_pow (v : ℕ) {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (Complex.I ^ v • x) := by
  obtain ⟨W, hW, rfl⟩ := hx
  refine ⟨W.map (shiftTerm v), fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact validWitnessTerm_shiftTerm v (hW t' ht')
  · simp only [witnessVal, List.map_map, List.smul_sum]
    congr 1
    exact List.map_congr_left fun t _ => termVal_shiftTerm v t

theorem neg {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (-x) := by
  have h := smul_I_pow 2 hx
  rwa [Complex.I_sq, neg_one_smul] at h

theorem nsmul (k : ℕ) {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (k • x) := by
  induction k with
  | zero => rw [zero_smul]; exact zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hx

theorem zsmul (n : ℤ) {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (n • x) := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact nsmul k hx
  · rw [negSucc_zsmul]
    exact (nsmul (k + 1) hx).neg

theorem word_mul (s : List Gen) {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (word s * x) := by
  obtain ⟨W, hW, rfl⟩ := hx
  refine ⟨W.map (prefixTerm s), fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact validWitnessTerm_prefixTerm s (hW t' ht')
  · simp only [witnessVal, List.map_map, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun t _ => termVal_prefixTerm s t

theorem mul_word (s : List Gen) {x : FreeStarAlgebra Gen} (hx : c.IsWitnessValue orac x) :
    c.IsWitnessValue orac (x * word s) := by
  obtain ⟨W, hW, rfl⟩ := hx
  refine ⟨W.map (suffixTerm s), fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact validWitnessTerm_suffixTerm s (hW t' ht')
  · simp only [witnessVal, List.map_map, ← List.sum_map_mul_right]
    congr 1
    exact List.map_congr_left fun t _ => termVal_suffixTerm s t

theorem intComb_mul {a x : FreeStarAlgebra Gen} (ha : IsIntComb a)
    (hx : c.IsWitnessValue orac x) : c.IsWitnessValue orac (a * x) := by
  obtain ⟨L, rfl⟩ := ha
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, zero_mul]; exact zero
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, add_mul, smul_mul_assoc]
    exact (zsmul p.1 (word_mul p.2 hx)).add ih

theorem mul_intComb {a x : FreeStarAlgebra Gen} (ha : IsIntComb a)
    (hx : c.IsWitnessValue orac x) : c.IsWitnessValue orac (x * a) := by
  obtain ⟨L, rfl⟩ := ha
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, mul_zero]; exact zero
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, mul_add, mul_smul_comm]
    exact (zsmul p.1 (mul_word p.2 hx)).add ih

theorem square {g₁ g₂ g₃ g₄ : Gen} (h₁ : c.IsGenCode g₁) (h₂ : c.IsGenCode g₂)
    (h₃ : c.IsGenCode g₃) (h₄ : c.IsGenCode g₄) {x y z : FreeStarAlgebra Gen}
    (hx : IsIntComb x) (hy : IsIntComb y) (hz : IsIntComb z) :
    c.IsWitnessValue orac (x * commutator g₁ g₂ * y * commutator g₃ g₄ * z) := by
  have hmid : c.IsWitnessValue orac (commutator g₁ g₂ * y * commutator g₃ g₄) := by
    obtain ⟨L, rfl⟩ := hy
    induction L with
    | nil => rw [List.map_nil, List.sum_nil, mul_zero, zero_mul]; exact zero
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      refine (zsmul p.1 ⟨[.inl (0, [], (g₁, g₂), p.2, (g₃, g₄), [])],
        fun t ht => ?_, ?_⟩).add ih
      · rw [List.mem_singleton.mp ht]
        exact ⟨h₁, h₂, h₃, h₄⟩
      · simp [witnessVal, termVal, squareTermVal, word_nil]
  have h := (intComb_mul hx hmid).mul_intComb hz
  rwa [← mul_assoc, ← mul_assoc] at h

theorem ideal {d : RelDescExt} (hd : c.ValidDescExt orac d) {x z : FreeStarAlgebra Gen}
    (hx : IsIntComb x) (hz : IsIntComb z) :
    c.IsWitnessValue orac (x * (c.relPolyExt d).val * z) := by
  have h0 : c.IsWitnessValue orac (c.relPolyExt d).val :=
    ⟨[.inr (0, [], d, [])], fun t ht => by rw [List.mem_singleton.mp ht]; exact hd,
      by simp [witnessVal, termVal, idealTermVal, word_nil]⟩
  exact (intComb_mul hx h0).mul_intComb hz

end IsWitnessValue

variable (c)

noncomputable def toFreeStar :
    FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom) →ₐ[ℤ] FreeStarAlgebra Gen :=
  FreeAlgebra.lift ℤ fun q => gen (c.encodeElt q.1, Fin.val q.2)

theorem toFreeStar_ι (q : c.power.Dom × c.toStruct.Dom) :
    c.toFreeStar (FreeAlgebra.ι ℤ q) = gen (c.encodeElt q.1, Fin.val q.2) :=
  FreeAlgebra.lift_ι_apply _ _

theorem isIntComb_toFreeStar (u : FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)) :
    IsIntComb (c.toFreeStar u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, eq_intCast]
    exact IsIntComb.intCast r
  | grade1 q => rw [toFreeStar_ι]; exact IsIntComb.of_gen _
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb
  | add a b ha hb => rw [map_add]; exact ha.add hb

theorem zip_ofFn {n : ℕ} {α β : Type} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getElem_zip]

theorem toFreeStar_sub_of_rel {orac : Bool} {u v : FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)}
    (h : DRel orac c.power c.toStruct u v) :
    ∃ d, c.ValidDescExt orac d ∧ c.toFreeStar u - c.toFreeStar v = (c.relPolyExt d).val := by
  cases h with
  | idem x a =>
    refine ⟨.inl (.inl (c.encodeElt x, Fin.val a)), trivial, ?_⟩
    rw [relPolyExt, val_relPoly_idem, map_mul, toFreeStar_ι]
  | sum x =>
    refine ⟨.inl (.inr (.inl (c.encodeElt x))), c.isEltCode_encodeElt x, ?_⟩
    rw [relPolyExt, val_relPoly_sum, map_sum, map_one, list_sum_map_range]
    simp only [toFreeStar_ι]
    rfl
  | orth x a b hab =>
    refine ⟨.inr (.inl (c.encodeElt x, Fin.val a, Fin.val b)),
      ⟨c.isEltCode_encodeElt x, Fin.isLt a, Fin.isLt b, fun h => hab (Fin.ext h)⟩, ?_⟩
    rw [relPolyExt, map_mul, map_zero, sub_zero, toFreeStar_ι, toFreeStar_ι]
    simp [Poly.val_cons, Poly.val_nil, word_cons, word_nil]
  | forbid R t s ht hs =>
    have hv : c.ValidDesc orac (.inr (.inr (.inl ((Fin.val R),
        List.ofFn fun i => c.encodeElt (t i), List.ofFn fun i => Fin.val (s i))))) := by
      refine ⟨c.isPowTuple_of_mem ht, by rw [List.length_ofFn, c.relArity_eq]; rfl,
        fun a ha => ?_, fun hmem => hs ?_⟩
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        exact Fin.isLt (s i)
      · rw [c.relTuples_eq (Fin.isLt R)] at hmem
        exact hmem
    refine ⟨.inl (.inr (.inr (.inl ((Fin.val R), List.ofFn fun i => c.encodeElt (t i),
      List.ofFn fun i => Fin.val (s i))))), hv, ?_⟩
    rw [relPolyExt, val_relPoly_forbid, map_zero, sub_zero, map_list_prod, List.map_ofFn,
      zip_ofFn, word_eq_prod, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, toFreeStar_ι]
  | forbidRev R t s ht hs =>
    refine ⟨.inr (.inr ((Fin.val R), List.ofFn fun i => c.encodeElt (t i),
      List.ofFn fun i => Fin.val (s i))), ?_, ?_⟩
    · refine ⟨c.isPowTuple_of_mem ht, by rw [List.length_ofFn, c.relArity_eq]; rfl,
        fun a ha => ?_, fun hmem => hs ?_⟩
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        exact Fin.isLt (s i)
      · rw [c.relTuples_eq (Fin.isLt R)] at hmem
        exact hmem
    · rw [relPolyExt, map_zero, sub_zero, map_list_prod, List.map_reverse, List.map_ofFn,
        zip_ofFn]
      simp only [Poly.val_cons, Poly.val_nil, pow_zero, one_smul, add_zero]
      rw [word_eq_prod, List.map_reverse, List.map_ofFn]
      congr 2
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Function.comp_apply, toFreeStar_ι]
  | comm R t i j a b ho ht =>
    subst ho
    have hv : c.ValidDesc true (.inr (.inr (.inr ((Fin.val R),
        List.ofFn fun i => c.encodeElt (t i), i, j, Fin.val a, Fin.val b)))) :=
      ⟨rfl, c.isPowTuple_of_mem ht, by rw [c.relArity_eq]; exact i.isLt,
        by rw [c.relArity_eq]; exact j.isLt, Fin.isLt a, Fin.isLt b⟩
    refine ⟨.inl (.inr (.inr (.inr ((Fin.val R), List.ofFn fun i => c.encodeElt (t i), i, j,
      Fin.val a, Fin.val b)))), hv, ?_⟩
    have ei : (List.ofFn fun i => c.encodeElt (t i)).getD i [] = c.encodeElt (t i) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have ej : (List.ofFn fun i => c.encodeElt (t i)).getD j [] = c.encodeElt (t j) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [relPolyExt, val_relPoly_comm, ei, ej, map_mul, map_mul, toFreeStar_ι, toFreeStar_ι]

def relIdeal (orac : Bool) : TwoSidedIdeal (FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)) :=
  TwoSidedIdeal.span {w | ∃ u v, DRel orac c.power c.toStruct u v ∧ w = u - v}

theorem isWitnessValue_of_mem_relIdeal {orac : Bool}
    {z : FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)} (hz : z ∈ c.relIdeal orac) :
    c.IsWitnessValue orac (c.toFreeStar z) := by
  induction hz using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨u, v, huv, rfl⟩ := hx
    obtain ⟨d, hd, he⟩ := c.toFreeStar_sub_of_rel huv
    rw [map_sub, he]
    have h := IsWitnessValue.ideal (c := c) hd IsIntComb.one IsIntComb.one
    rwa [one_mul, mul_one] at h
  | zero => rw [map_zero]; exact IsWitnessValue.zero
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | neg x _ hx => rw [map_neg]; exact hx.neg
  | left_absorb a x _ hx =>
    rw [map_mul]
    exact IsWitnessValue.intComb_mul (c.isIntComb_toFreeStar a) hx
  | right_absorb b x _ hx =>
    rw [map_mul]
    exact IsWitnessValue.mul_intComb (c.isIntComb_toFreeStar b) hx

theorem sub_mem_relIdeal {orac : Bool} {u v : FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)}
    (h : RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) u =
      RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) v) : u - v ∈ c.relIdeal orac := by
  let κ := (c.relIdeal orac).ringCon
  have hw : ∀ ⦃x y⦄, DRel orac c.power c.toStruct x y → κ.mk' x = κ.mk' y := fun x y hxy => by
    show (x : κ.Quotient) = y
    rw [RingCon.eq, TwoSidedIdeal.rel_iff]
    exact TwoSidedIdeal.subset_span ⟨x, y, hxy, rfl⟩
  have e : ∀ x, RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) x =
      RingQuot.mkRingHom (DRel orac c.power c.toStruct) x := fun x => by
    rw [← RingQuot.mkAlgHom_coe ℤ]
    rfl
  have h2 := congrArg (RingQuot.lift ⟨κ.mk', hw⟩) h
  rw [e, e, RingQuot.lift_mkRingHom_apply, RingQuot.lift_mkRingHom_apply] at h2
  have h3 : (u : κ.Quotient) = v := h2
  rwa [RingCon.eq, TwoSidedIdeal.rel_iff] at h3

theorem isWitnessValue_of_mk_eq {orac : Bool} {u v : FreeAlgebra ℤ (c.power.Dom × c.toStruct.Dom)}
    (h : RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) u =
      RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) v)
    (hv : c.IsWitnessValue orac (c.toFreeStar v)) : c.IsWitnessValue orac (c.toFreeStar u) := by
  have h1 := c.isWitnessValue_of_mem_relIdeal (c.sub_mem_relIdeal h)
  rw [map_sub] at h1
  have h2 := h1.add hv
  rwa [sub_add_cancel] at h2

def IsCommComb (x : FreeStarAlgebra Gen) : Prop :=
  ∃ L : List (FreeStarAlgebra Gen × (Gen × Gen) × FreeStarAlgebra Gen),
    (∀ e ∈ L, IsIntComb e.1 ∧ c.IsGenCode e.2.1.1 ∧ c.IsGenCode e.2.1.2 ∧ IsIntComb e.2.2) ∧
      x = (L.map fun e => e.1 * commutator e.2.1.1 e.2.1.2 * e.2.2).sum

variable {c}

theorem IsCommComb.mul {orac : Bool} {x y : FreeStarAlgebra Gen} (hx : c.IsCommComb x)
    (hy : c.IsCommComb y) : c.IsWitnessValue orac (x * y) := by
  obtain ⟨L, hL, rfl⟩ := hx
  obtain ⟨L', hL', rfl⟩ := hy
  induction L with
  | nil => rw [List.map_nil, List.sum_nil, zero_mul]; exact IsWitnessValue.zero
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, add_mul]
    refine IsWitnessValue.add ?_ (ih fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
    obtain ⟨he1, he2, he3, he4⟩ := hL e List.mem_cons_self
    clear ih
    induction L' with
    | nil => rw [List.map_nil, List.sum_nil, mul_zero]; exact IsWitnessValue.zero
    | cons e' L' ih' =>
      rw [List.map_cons, List.sum_cons, mul_add]
      refine IsWitnessValue.add ?_ (ih' fun e'' he'' => hL' e'' (List.mem_cons_of_mem _ he''))
      obtain ⟨he1', he2', he3', he4'⟩ := hL' e' List.mem_cons_self
      have h := IsWitnessValue.square (orac := orac) he2 he3 he2' he3' he1 (he4.mul he1') he4'
      convert h using 1
      simp only [mul_assoc]

variable (c)

theorem exists_isCommComb_of_mem {orac : Bool} {l : DAlg orac c.power c.toStruct}
    (hl : l ∈ commIdeal orac c.power c.toStruct) :
    ∃ u, RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) u = l ∧
      c.IsCommComb (c.toFreeStar u) := by
  induction hl using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨x, a, y, b, rfl⟩ := hx
    refine ⟨FreeAlgebra.ι ℤ (x, a) * FreeAlgebra.ι ℤ (y, b) -
      FreeAlgebra.ι ℤ (y, b) * FreeAlgebra.ι ℤ (x, a), by simp [DAlg.gen], ?_⟩
    refine ⟨[(1, ((c.encodeElt x, Fin.val a), (c.encodeElt y, Fin.val b)), 1)], fun e he => ?_, ?_⟩
    · rw [List.mem_singleton.mp he]
      exact ⟨IsIntComb.one, ⟨c.isEltCode_encodeElt x, Fin.isLt a⟩,
        ⟨c.isEltCode_encodeElt y, Fin.isLt b⟩, IsIntComb.one⟩
    · simp [commutator, toFreeStar_ι]
  | zero => exact ⟨0, map_zero _, [], by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl, L, hL, hu⟩ := hx
    obtain ⟨v, rfl, L', hL', hv⟩ := hy
    refine ⟨u + v, map_add _ _ _, L ++ L', fun e he => ?_, ?_⟩
    · rcases List.mem_append.mp he with he | he
      · exact hL e he
      · exact hL' e he
    · rw [map_add, hu, hv, List.map_append, List.sum_append]
  | neg x _ hx =>
    obtain ⟨u, rfl, L, hL, hu⟩ := hx
    refine ⟨-u, map_neg _ _, L.map fun e => (-e.1, e.2), fun e he => ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2, h3, h4⟩ := hL e' he'
      refine ⟨?_, h2, h3, h4⟩
      have := IsIntComb.zsmul (-1) h1
      rwa [neg_one_zsmul] at this
    · rw [map_neg, hu, List.map_map, ← neg_one_zsmul, List.smul_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp_apply, neg_one_zsmul, neg_mul]
  | left_absorb a x _ hx =>
    obtain ⟨u, rfl, L, hL, hu⟩ := hx
    obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (DRel orac c.power c.toStruct) a
    refine ⟨v * u, map_mul _ _ _, L.map fun e => (c.toFreeStar v * e.1, e.2), fun e he => ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2, h3, h4⟩ := hL e' he'
      exact ⟨(c.isIntComb_toFreeStar v).mul h1, h2, h3, h4⟩
    · rw [map_mul, hu, List.map_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp [mul_assoc]
  | right_absorb b x _ hx =>
    obtain ⟨u, rfl, L, hL, hu⟩ := hx
    obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (DRel orac c.power c.toStruct) b
    refine ⟨u * v, map_mul _ _ _, L.map fun e => (e.1, e.2.1, e.2.2 * c.toFreeStar v),
      fun e he => ?_, ?_⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨h1, h2, h3, h4⟩ := hL e' he'
      exact ⟨h1, h2, h3, h4.mul (c.isIntComb_toFreeStar v)⟩
    · rw [map_mul, hu, List.map_map, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp [mul_assoc]

theorem exists_isWitnessValue_of_mem_sq {orac : Bool} {m : DAlg orac c.power c.toStruct}
    (hm : m ∈ idealSq (commIdeal orac c.power c.toStruct)) :
    ∃ u, RingQuot.mkAlgHom ℤ (DRel orac c.power c.toStruct) u = m ∧
      c.IsWitnessValue orac (c.toFreeStar u) := by
  induction hm using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, l', hl', rfl⟩ := hx
    obtain ⟨u, rfl, hu⟩ := c.exists_isCommComb_of_mem hl
    obtain ⟨u', rfl, hu'⟩ := c.exists_isCommComb_of_mem hl'
    exact ⟨u * u', map_mul _ _ _, by rw [map_mul]; exact hu.mul hu'⟩
  | zero => exact ⟨0, map_zero _, by rw [map_zero]; exact IsWitnessValue.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl, hv⟩ := hy
    exact ⟨u + v, map_add _ _ _, by rw [map_add]; exact hu.add hv⟩
  | neg x _ hx =>
    obtain ⟨u, rfl, hu⟩ := hx
    exact ⟨-u, map_neg _ _, by rw [map_neg]; exact hu.neg⟩
  | left_absorb a x _ hx =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (DRel orac c.power c.toStruct) a
    exact ⟨v * u, map_mul _ _ _, by
      rw [map_mul]; exact IsWitnessValue.intComb_mul (c.isIntComb_toFreeStar v) hu⟩
  | right_absorb b x _ hx =>
    obtain ⟨u, rfl, hu⟩ := hx
    obtain ⟨v, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ (DRel orac c.power c.toStruct) b
    exact ⟨u * v, map_mul _ _ _, by
      rw [map_mul]; exact IsWitnessValue.mul_intComb (c.isIntComb_toFreeStar v) hu⟩

theorem isWitnessValue_commutator {orac : Bool}
    (hL : commIdeal orac c.power c.toStruct = idealSq (commIdeal orac c.power c.toStruct))
    {g g' : Gen} (hg : c.IsGenCode g) (hg' : c.IsGenCode g') :
    c.IsWitnessValue orac (commutator g g') := by
  let x := c.decodeElt g.1
  let y := c.decodeElt g'.1
  let a : c.toStruct.Dom := ⟨g.2, hg.2⟩
  let b : c.toStruct.Dom := ⟨g'.2, hg'.2⟩
  have hmem : DAlg.gen orac c.power c.toStruct x a * DAlg.gen orac c.power c.toStruct y b -
      DAlg.gen orac c.power c.toStruct y b * DAlg.gen orac c.power c.toStruct x a ∈
      idealSq (commIdeal orac c.power c.toStruct) := by
    rw [← hL]
    exact TwoSidedIdeal.subset_span ⟨x, a, y, b, rfl⟩
  obtain ⟨u, hu, hw⟩ := c.exists_isWitnessValue_of_mem_sq hmem
  have h := c.isWitnessValue_of_mk_eq (u := FreeAlgebra.ι ℤ (x, a) * FreeAlgebra.ι ℤ (y, b) -
    FreeAlgebra.ι ℤ (y, b) * FreeAlgebra.ι ℤ (x, a)) (v := u) (by rw [hu]; simp [DAlg.gen]) hw
  have e1 : (c.encodeElt x, Fin.val a) = g := by
    simp only [x, a, hg.1.encodeElt_decodeElt]
  have e2 : (c.encodeElt y, Fin.val b) = g' := by
    simp only [y, b, hg'.1.encodeElt_decodeElt]
  simp only [map_sub, map_mul, toFreeStar_ι, e1, e2] at h
  exact h

end Statements.StructCode

end B0127
