module

public import B0060.Basic.Defs
public import B0127.Positivity.Polynomial
public import B0127.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.GetD

@[expose] public section

namespace B0127

open B0060.Statements FreeStarAlgebra

abbrev Gen : Type := List ℕ × ℕ

abbrev RelDesc : Type :=
  Gen ⊕ List ℕ ⊕ (ℕ × List (List ℕ) × List ℕ) ⊕ (ℕ × List (List ℕ) × ℕ × ℕ × ℕ × ℕ)

theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ a : Fin n, f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem val_map_gen {α : Type} (L : List α) (f : α → Gen) :
    Poly.val (L.map fun a => (0, [f a])) = (L.map fun a => gen (f a)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, Poly.val_cons, ih, List.map_cons, List.sum_cons, pow_zero, one_smul]
    rfl

namespace Statements.StructCode

variable (c : StructCode)

abbrev power : Struct c.sig := c.toStruct.pow (Fin c.size × Fin c.size)

def IsEltCode (l : List ℕ) : Prop := l.length = c.size * c.size ∧ ∀ e ∈ l, e < c.size

def IsGenCode (g : Gen) : Prop := c.IsEltCode g.1 ∧ g.2 < c.size

def decodeElt (l : List ℕ) : c.power.Dom := fun j =>
  (⟨l.getD (finProdFinEquiv j) 0 % c.size, Nat.mod_lt _ (Nat.zero_lt_of_lt j.1.isLt)⟩ :
    Fin c.size)

def encodeElt (x : c.power.Dom) : List ℕ :=
  List.ofFn fun i : Fin (c.size * c.size) => Fin.val (x (finProdFinEquiv.symm i))

theorem isEltCode_encodeElt (x : c.power.Dom) : c.IsEltCode (c.encodeElt x) := by
  refine ⟨List.length_ofFn, fun e he => ?_⟩
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp he
  exact Fin.isLt (x (finProdFinEquiv.symm i))

theorem getD_encodeElt (x : c.power.Dom) (j : Fin c.size × Fin c.size) :
    (c.encodeElt x).getD (finProdFinEquiv j) 0 = Fin.val (x j) := by
  have hlt : (finProdFinEquiv j : ℕ) < (c.encodeElt x).length := by
    rw [encodeElt, List.length_ofFn]
    exact (finProdFinEquiv j).isLt
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [encodeElt, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem decodeElt_encodeElt (x : c.power.Dom) : c.decodeElt (c.encodeElt x) = x := by
  funext j
  refine Fin.ext ?_
  show (c.encodeElt x).getD (finProdFinEquiv j) 0 % c.size = Fin.val (x j)
  rw [getD_encodeElt]
  exact Nat.mod_eq_of_lt (Fin.isLt (x j))

variable {c}

theorem IsEltCode.getD_lt {l : List ℕ} (hl : c.IsEltCode l) {k : ℕ} (hk : k < c.size * c.size) :
    l.getD k 0 < c.size := by
  rw [List.getD_eq_getElem _ _ (hl.1 ▸ hk)]
  exact hl.2 _ (List.getElem_mem _)

theorem IsEltCode.decodeElt_apply {l : List ℕ} (hl : c.IsEltCode l)
    (j : Fin c.size × Fin c.size) :
    Fin.val (c.decodeElt l j) = l.getD (finProdFinEquiv j) 0 :=
  Nat.mod_eq_of_lt (hl.getD_lt (finProdFinEquiv j).isLt)

theorem IsEltCode.encodeElt_decodeElt {l : List ℕ} (hl : c.IsEltCode l) :
    c.encodeElt (c.decodeElt l) = l := by
  refine List.ext_getElem (by rw [encodeElt, List.length_ofFn, hl.1]) fun i h1 h2 => ?_
  simp only [encodeElt, List.getElem_ofFn]
  rw [hl.decodeElt_apply, Equiv.apply_symm_apply,
    List.getD_eq_getElem _ _ h2]

variable (c)

theorem encodeElt_injective : Function.Injective c.encodeElt := fun x y h => by
  rw [← c.decodeElt_encodeElt x, h, decodeElt_encodeElt]

def relArity (R : ℕ) : ℕ := (c.rels.getD R (0, [])).1

def relTuples (R : ℕ) : List (List ℕ) := (c.rels.getD R (0, [])).2

theorem relArity_eq {R : ℕ} (hR : R < c.rels.length) :
    c.relArity R = c.sig.arity (⟨R, hR⟩ : Fin c.rels.length) := by
  rw [relArity, List.getD_eq_getElem _ _ hR]
  rfl

theorem relTuples_eq {R : ℕ} (hR : R < c.rels.length) :
    c.relTuples R = (c.rels.get ⟨R, hR⟩).2 := by
  rw [relTuples, List.getD_eq_getElem _ _ hR]
  rfl

def IsPowTuple (R : ℕ) (ts : List (List ℕ)) : Prop :=
  R < c.rels.length ∧ ts.length = c.relArity R ∧ (∀ t ∈ ts, c.IsEltCode t) ∧
    ∀ k < c.size * c.size, ts.map (fun t => t.getD k 0) ∈ c.relTuples R

def ValidDesc (orac : Bool) : RelDesc → Prop
  | .inl _ => True
  | .inr (.inl l) => c.IsEltCode l
  | .inr (.inr (.inl (R, ts, ss))) => c.IsPowTuple R ts ∧ ss.length = c.relArity R ∧
      (∀ a ∈ ss, a < c.size) ∧ ss ∉ c.relTuples R
  | .inr (.inr (.inr (R, ts, i, j, a, b))) => orac = true ∧ c.IsPowTuple R ts ∧
      i < c.relArity R ∧ j < c.relArity R ∧ a < c.size ∧ b < c.size

def relPoly : RelDesc → Poly Gen
  | .inl g => [(0, [g, g]), (2, [g])]
  | .inr (.inl l) => (List.range c.size).map (fun a => (0, [(l, a)])) ++ [(2, [])]
  | .inr (.inr (.inl (_, ts, ss))) => [(0, ts.zip ss)]
  | .inr (.inr (.inr (_, ts, i, j, a, b))) =>
      [(0, [(ts.getD i [], a), (ts.getD j [], b)]), (2, [(ts.getD j [], b), (ts.getD i [], a)])]

def relations (orac : Bool) : Set (FreeStarAlgebra Gen) :=
  {ρ | ∃ d, c.ValidDesc orac d ∧ ρ = (c.relPoly d).val}

theorem val_relPoly_idem (g : Gen) : (c.relPoly (.inl g)).val = gen g * gen g - gen g := by
  simp [relPoly, Poly.val_cons, Poly.val_nil, gen, ← word_append, sub_eq_add_neg]

theorem gen_mul_gen_sub_mem (orac : Bool) (g : Gen) : gen g * gen g - gen g ∈ c.relations orac :=
  ⟨.inl g, trivial, (c.val_relPoly_idem g).symm⟩

theorem relations_poly (orac : Bool) : ∀ ρ ∈ c.relations orac, ∃ p : Poly Gen, ρ = p.val := by
  rintro ρ ⟨d, -, rfl⟩
  exact ⟨_, rfl⟩

theorem val_relPoly_sum (l : List ℕ) :
    (c.relPoly (.inr (.inl l))).val = ((List.range c.size).map fun a => gen (l, a)).sum - 1 := by
  rw [relPoly, Poly.val_append, val_map_gen]
  simp [Poly.val_cons, Poly.val_nil, word_nil, sub_eq_add_neg]

theorem val_relPoly_forbid (R : ℕ) (ts : List (List ℕ)) (ss : List ℕ) :
    (c.relPoly (.inr (.inr (.inl (R, ts, ss))))).val = word (ts.zip ss) := by
  simp [relPoly, Poly.val_cons, Poly.val_nil]

theorem val_relPoly_comm (R : ℕ) (ts : List (List ℕ)) (i j a b : ℕ) :
    (c.relPoly (.inr (.inr (.inr (R, ts, i, j, a, b))))).val =
      gen (ts.getD i [], a) * gen (ts.getD j [], b) -
        gen (ts.getD j [], b) * gen (ts.getD i [], a) := by
  simp [relPoly, Poly.val_cons, Poly.val_nil, gen, ← word_append, sub_eq_add_neg]

theorem IsPowTuple.lt_length {R : ℕ} {ts : List (List ℕ)} (h : c.IsPowTuple R ts)
    (i : Fin (c.sig.arity (⟨R, h.1⟩ : Fin c.rels.length))) : (i : ℕ) < ts.length :=
  i.isLt.trans_eq ((c.relArity_eq h.1).symm.trans h.2.1.symm)

def tupleOf {R : ℕ} {ts : List (List ℕ)} (h : c.IsPowTuple R ts) :
    Fin (c.sig.arity (⟨R, h.1⟩ : Fin c.rels.length)) → c.power.Dom := fun i =>
  c.decodeElt (ts.get ⟨i, h.lt_length c i⟩)

theorem tupleOf_mem {R : ℕ} {ts : List (List ℕ)} (h : c.IsPowTuple R ts) :
    c.tupleOf h ∈ c.power.rel (⟨R, h.1⟩ : Fin c.rels.length) := by
  intro j
  show List.ofFn (fun i => Fin.val (c.tupleOf h i j)) ∈
    (c.rels.get (⟨R, h.1⟩ : Fin c.rels.length)).2
  rw [← c.relTuples_eq h.1]
  convert h.2.2.2 _ (finProdFinEquiv j).isLt using 1
  refine List.ext_getElem (by simp [h.2.1, c.relArity_eq h.1]) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, tupleOf, List.get_eq_getElem]
  exact (h.2.2.1 _ (List.getElem_mem _)).decodeElt_apply j

theorem encodeElt_tupleOf {R : ℕ} {ts : List (List ℕ)} (h : c.IsPowTuple R ts)
    (i : Fin (c.sig.arity (⟨R, h.1⟩ : Fin c.rels.length))) :
    c.encodeElt (c.tupleOf h i) = ts.getD i [] := by
  rw [tupleOf, (h.2.2.1 _ (List.get_mem _ _)).encodeElt_decodeElt,
    List.getD_eq_getElem _ _ (h.lt_length c i)]
  rfl

theorem isPowTuple_of_mem {R : c.sig.Sym} {t : Fin (c.sig.arity R) → c.power.Dom}
    (ht : t ∈ c.power.rel R) :
    c.IsPowTuple (Fin.val R) (List.ofFn fun i => c.encodeElt (t i)) := by
  refine ⟨(Fin.isLt R), by rw [List.length_ofFn, c.relArity_eq]; rfl,
    fun l hl => ?_, fun k hk => ?_⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hl
    exact c.isEltCode_encodeElt _
  · rw [c.relTuples_eq (Fin.isLt R)]
    show _ ∈ (c.rels.get R).2
    have hmem : List.ofFn (fun i => Fin.val (t i (finProdFinEquiv.symm ⟨k, hk⟩))) ∈
        (c.rels.get R).2 := ht (finProdFinEquiv.symm ⟨k, hk⟩)
    convert hmem using 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← c.getD_encodeElt (t _) (finProdFinEquiv.symm ⟨k, hk⟩), Equiv.apply_symm_apply]

section Lift

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] {orac : Bool}

open Classical in
noncomputable def genValue (p : c.power.Dom → Fin c.size → 𝒜) (g : Gen) : 𝒜 :=
  if h : c.IsGenCode g then p (c.decodeElt g.1) ⟨g.2, h.2⟩ else 0

omit [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] in
theorem genValue_encodeElt (p : c.power.Dom → Fin c.size → 𝒜) (x : c.power.Dom)
    (a : Fin c.size) : c.genValue p (c.encodeElt x, a) = p x a := by
  have h : c.IsGenCode (c.encodeElt x, Fin.val a) := ⟨c.isEltCode_encodeElt x, a.isLt⟩
  simp [genValue, h, decodeElt_encodeElt]

omit [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] in
theorem genValue_star {p : c.power.Dom → Fin c.size → 𝒜}
    (hp : IsQHom orac c.power c.toStruct p) (g : Gen) :
    star (c.genValue p g) = c.genValue p g := by
  unfold genValue
  split_ifs
  · exact hp.star_eq _ _
  · exact star_zero _

noncomputable def liftQHom {p : c.power.Dom → Fin c.size → 𝒜}
    (hp : IsQHom orac c.power c.toStruct p) : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜 :=
  lift (c.genValue p) (c.genValue_star hp)

theorem liftQHom_gen {p : c.power.Dom → Fin c.size → 𝒜}
    (hp : IsQHom orac c.power c.toStruct p) (g : Gen) : c.liftQHom hp (gen g) = c.genValue p g :=
  lift_gen _ _ g

theorem liftQHom_relations {p : c.power.Dom → Fin c.size → 𝒜}
    (hp : IsQHom orac c.power c.toStruct p) : ∀ ρ ∈ c.relations orac, c.liftQHom hp ρ = 0 := by
  rintro ρ ⟨d, hd, rfl⟩
  rcases d with g | l | ⟨R, ts, ss⟩ | ⟨R, ts, i, j, a, b⟩
  · rw [val_relPoly_idem, map_sub, map_mul, liftQHom_gen, sub_eq_zero]
    unfold genValue
    split_ifs
    · exact hp.idem _ _
    · rw [mul_zero]
  · rw [val_relPoly_sum, map_sub, map_one, map_list_sum, List.map_map, sub_eq_zero]
    have hl : c.IsEltCode l := hd
    have e : ∀ a : Fin c.size, (c.liftQHom hp ∘ fun a => gen (l, a)) a =
        p (c.decodeElt l) a := fun a => by
      rw [Function.comp_apply, liftQHom_gen]
      have h : c.IsGenCode (l, Fin.val a) := ⟨hl, a.isLt⟩
      simp [genValue, h]
    rw [list_sum_map_range]
    simp only [e]
    exact hp.sum_eq_one _
  · obtain ⟨hR, hlen, hss, hnot⟩ := hd
    rw [val_relPoly_forbid]
    have hts : ts.length = c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length) :=
      hR.2.1.trans (c.relArity_eq hR.1)
    have hss' : ss.length = c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length) :=
      hlen.trans (c.relArity_eq hR.1)
    let s : Fin (c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length)) → Fin c.size := fun i =>
      ⟨ss.get ⟨i, i.isLt.trans_eq hss'.symm⟩, hss _ (List.get_mem _ _)⟩
    have hs : s ∉ c.toStruct.rel (⟨R, hR.1⟩ : Fin c.rels.length) := by
      intro hmem
      apply hnot
      rw [c.relTuples_eq hR.1]
      have hmem' : List.ofFn (fun i => Fin.val (s i)) ∈
          (c.rels.get (⟨R, hR.1⟩ : Fin c.rels.length)).2 := hmem
      convert hmem' using 1
      refine List.ext_getElem (by simp [hss']) fun i h1 h2 => ?_
      simp [s]
    have h0 := hp.forbid (c.tupleOf_mem hR) hs
    rw [map_word, ← h0]
    congr 1
    refine List.ext_getElem (by simp [hts, hss']) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, liftQHom_gen]
    have hi : i < c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length) := by simpa using h2
    rw [← c.genValue_encodeElt p (c.tupleOf hR ⟨i, hi⟩), c.encodeElt_tupleOf hR,
      List.getD_eq_getElem _ _ (hi.trans_eq hts.symm)]
    rfl
  · obtain ⟨ho, hR, hi, hj, ha, hb⟩ := hd
    subst ho
    rw [val_relPoly_comm, map_sub, map_mul, map_mul]
    refine sub_eq_zero.mpr ?_
    simp only [liftQHom_gen]
    have hi' : i < c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length) := by
      rw [← c.relArity_eq]; exact hi
    have hj' : j < c.sig.arity (⟨R, hR.1⟩ : Fin c.rels.length) := by
      rw [← c.relArity_eq]; exact hj
    rw [← c.encodeElt_tupleOf hR ⟨i, hi'⟩, ← c.encodeElt_tupleOf hR ⟨j, hj'⟩]
    rw [show a = (⟨a, ha⟩ : Fin c.size).val from rfl,
      show b = (⟨b, hb⟩ : Fin c.size).val from rfl,
      c.genValue_encodeElt, c.genValue_encodeElt]
    exact (hp.comm (c.tupleOf_mem hR) ⟨i, hi'⟩ ⟨j, hj'⟩ ⟨a, ha⟩ ⟨b, hb⟩).eq

noncomputable def qHomOf (π : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜) : c.power.Dom → Fin c.size → 𝒜 :=
  fun x a => π (gen (c.encodeElt x, a))

omit [StarModule ℂ 𝒜] in
theorem isQHom_qHomOf (π : FreeStarAlgebra Gen →⋆ₐ[ℂ] 𝒜)
    (hπ : ∀ ρ ∈ c.relations orac, π ρ = 0) : IsQHom orac c.power c.toStruct (c.qHomOf π) := by
  refine ⟨fun x a => ⟨?_, ?_⟩, fun x => ?_, fun R t ht s hs => ?_, fun ho R t ht i j a b => ?_⟩
  · have h := hπ _ (c.gen_mul_gen_sub_mem orac (c.encodeElt x, Fin.val a))
    rw [map_sub, map_mul, sub_eq_zero] at h
    exact h
  · show star (π _) = π _
    rw [← map_star, star_gen]
  · have h := hπ _ ⟨.inr (.inl (c.encodeElt x)), c.isEltCode_encodeElt x, rfl⟩
    rw [val_relPoly_sum, map_sub, map_one, map_list_sum, List.map_map, sub_eq_zero,
      list_sum_map_range] at h
    exact h
  · have hv : c.ValidDesc orac (.inr (.inr (.inl ((Fin.val R),
        List.ofFn fun i => c.encodeElt (t i), List.ofFn fun i => Fin.val (s i))))) := by
      refine ⟨c.isPowTuple_of_mem ht, by rw [List.length_ofFn, c.relArity_eq]; rfl,
        fun a ha => ?_, fun hmem => hs ?_⟩
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        exact Fin.isLt (s i)
      · rw [c.relTuples_eq (Fin.isLt R)] at hmem
        exact hmem
    have h := hπ _ ⟨_, hv, rfl⟩
    rw [val_relPoly_forbid, map_word] at h
    rw [← h]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [qHomOf, List.getElem_zip]
  · subst ho
    have hv : c.ValidDesc true (.inr (.inr (.inr ((Fin.val R),
        List.ofFn fun i => c.encodeElt (t i), i, j, Fin.val a,
          Fin.val b)))) :=
      ⟨rfl, c.isPowTuple_of_mem ht, by rw [c.relArity_eq]; exact i.isLt,
        by rw [c.relArity_eq]; exact j.isLt, Fin.isLt a, Fin.isLt b⟩
    have h := hπ _ ⟨_, hv, rfl⟩
    rw [val_relPoly_comm, map_sub, map_mul, map_mul, sub_eq_zero] at h
    have ei : (List.ofFn fun i => c.encodeElt (t i)).getD i [] = c.encodeElt (t i) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    have ej : (List.ofFn fun i => c.encodeElt (t i)).getD j [] = c.encodeElt (t j) := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [ei, ej] at h
    exact h

end Lift

end Statements.StructCode

end B0127
