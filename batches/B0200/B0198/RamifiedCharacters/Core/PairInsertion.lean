module

public import B0198.RamifiedCharacters.Core.PairTransport
public import B0198.RamifiedCharacters.Core.PhaseDecomposition

@[expose] public section

noncomputable section

namespace B0198.Moment

open B0198.Arithmetic B0198.Twists NumberField B0198.RamifiedCharacters

theorem insertPairEquiv_symm_prod {β α γ : Type} [DecidableEq β] (U : Finset β) {p q : β}
    (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (t : (↥U → α) × α × α) (t' : (↥U → γ) × γ × γ)
    (x : ↥(insert p (insert q U))) :
    (insertPairEquiv U hp hq hpq).symm
        ((fun y => (t.1 y, t'.1 y)), (t.2.1, t'.2.1), (t.2.2, t'.2.2)) x =
      ((insertPairEquiv U hp hq hpq).symm t x, (insertPairEquiv U hp hq hpq).symm t' x) := by
  change (if h : x.1 = p then (t.2.1, t'.2.1) else if h' : x.1 = q then (t.2.2, t'.2.2) else
      (t.1 ⟨x.1, mem_of_mem_insert_insert x.2 h h'⟩, t'.1 ⟨x.1, mem_of_mem_insert_insert x.2 h h'⟩))
    = ((if h : x.1 = p then t.2.1 else if h' : x.1 = q then t.2.2 else
      t.1 ⟨x.1, mem_of_mem_insert_insert x.2 h h'⟩), (if h : x.1 = p then t'.2.1 else
        if h' : x.1 = q then t'.2.2 else t'.1 ⟨x.1, mem_of_mem_insert_insert x.2 h h'⟩))
  by_cases h : x.1 = p
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · by_cases h' : x.1 = q
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, dite_eq_left h', dite_eq_left h',
        dite_eq_left h']
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, dite_eq_right h', dite_eq_right h',
        dite_eq_right h']

variable {D : Datum}

def secondValueAt (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (x : PrimeIdeal D.F) (s v : Residue D d.lattice 1 × ZMod 2) : Residue D d.lattice 1 :=
  (zS (selPhi D.L x) + v).1 + (zS (selPhi D.L x) + v).2 • s.1 - frobeniusOffset d x s.1

theorem secondValueOn_eq (d : LowDatum D) {P : Finset (PrimeIdeal D.F)}
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (x : P)
    (m : P → Residue D d.lattice 1 × ZMod 2) :
    secondValueOn d zS x m =
      secondValueAt d zS x.1 (m x) (∑ y, sectionExtended d y.1 (m y) (selPhi D.L x.1)) :=
  rfl

theorem apply_secondValueAt (d : LowDatum D)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (x : PrimeIdeal D.F)
    (s v : Residue D d.lattice 1 × ZMod 2) (l : Residue D d.lattice 1 →+ ZMod 2) :
    l (secondValueAt d zS x s v) =
      dualLift d s.1 l (zS (selPhi D.L x)) + dualLift d s.1 l v - l (frobeniusOffset d x s.1) := by
  unfold secondValueAt
  rw [map_sub, map_add, apply_zmod_smul, ← dualLift_apply, map_add]

def insertTerm (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) (s : Residue D d.lattice 1 × ZMod 2)
    (k : Residue D d.lattice 1 →+ ZMod 2) (x : PrimeIdeal D.F) : ZMod 2 :=
  dualLift d s.1 k (zS (selPhi D.L x)) + dualLift d s.1 k (sectionExtended d x s (selPhi D.L x)) +
    dualLift d s.1 k (∑ y : ↥U, sectionExtended d y.1 (m y) (selPhi D.L x)) -
      k (frobeniusOffset d x s.1) +
    ∑ y : ↥U, dualLift d (m y).1 (l y) (sectionExtended d x s (selPhi D.L y.1))

def insertConst (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (m : ↥U → Residue D d.lattice 1 × ZMod 2)
    (l : ↥U → (Residue D d.lattice 1 →+ ZMod 2)) : ZMod 2 :=
  ∑ y : ↥U, (dualLift d (m y).1 (l y) (zS (selPhi D.L y.1) +
      ∑ y' : ↥U, sectionExtended d y'.1 (m y') (selPhi D.L y.1)) -
    l y (frobeniusOffset d y.1 (m y).1))

open scoped Classical in
theorem sum_sectionExtended_insertPair (d : LowDatum D) (U : Finset (PrimeIdeal D.F))
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)) (g : Gal(D.L/D.F)) :
    ∑ y, sectionExtended d y.1 ((insertPairEquiv U hp hq hpq).symm t y) g =
      sectionExtended d p t.2.1 g + sectionExtended d q t.2.2 g +
        ∑ y : ↥U, sectionExtended d y.1 (t.1 y) g :=
  sum_insertPair U hp hq hpq t fun y a => sectionExtended d y a g

open scoped Classical in
theorem sum_secondValueOn_insertPair (d : LowDatum D)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (U : Finset (PrimeIdeal D.F))
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2))
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) :
    ∑ x, (insertPairEquiv U hp hq hpq).symm t' x
        (secondValueOn d zS x ((insertPairEquiv U hp hq hpq).symm t)) =
      insertTerm d zS U t.1 t'.1 t.2.1 t'.2.1 p + insertTerm d zS U t.1 t'.1 t.2.2 t'.2.2 q +
        insertConst d zS U t.1 t'.1 +
        (dualLift d t.2.1.1 t'.2.1 (sectionExtended d q t.2.2 (selPhi D.L p)) +
          dualLift d t.2.2.1 t'.2.2 (sectionExtended d p t.2.1 (selPhi D.L q))) := by
  have key := sum_insertPair U hp hq hpq
    ((fun y => (t.1 y, t'.1 y)), (t.2.1, t'.2.1), (t.2.2, t'.2.2))
    (fun (z : PrimeIdeal D.F)
      (w : (Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 →+ ZMod 2)) =>
      w.2 (secondValueAt d zS z w.1 (sectionExtended d p t.2.1 (selPhi D.L z) +
        sectionExtended d q t.2.2 (selPhi D.L z) +
          ∑ y : ↥U, sectionExtended d y.1 (t.1 y) (selPhi D.L z))))
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (key.trans ?_)
  · simp only [insertPairEquiv_symm_prod, secondValueOn_eq, sum_sectionExtended_insertPair]
  · simp only [apply_secondValueAt, map_add, insertTerm, insertConst,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring

def LabelCondition (d : LowDatum D) (x : PrimeIdeal D.F) (s : Residue D d.lattice 1 × ZMod 2) :
    Prop :=
  s.2 = 1 ∧ d.column (selPhi D.L x) = residueAction D d.lattice 1 (selPhi D.L x) s.1 - s.1

def FullCondition (d : LowDatum D) (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2)
    (U : Finset (PrimeIdeal D.F)) (R : PrimeIdeal D.F → Prop)
    (m : ↥U → Residue D d.lattice 1 × ZMod 2) (a b : Residue D d.lattice 1 × ZMod 2)
    (u v : ↥U → Residue D d.lattice 1 × ZMod 2) : Prop :=
  (∀ y : ↥U, LabelCondition d y.1 (m y)) ∧
  (∀ y : ↥U, ¬ R y.1 → secondValueAt d zS y.1 (m y)
    (u y + v y + ∑ y' : ↥U, sectionExtended d y'.1 (m y') (selPhi D.L y.1)) ∈
      frobeniusImage d y.1) ∧
  AddSubgroup.closure {x | (∃ g : Gal(D.L/D.F), x = extendedAction d g a) ∨
    (∃ g : Gal(D.L/D.F), x = extendedAction d g b) ∨
    ∃ y : ↥U, R y.1 ∧ ∃ g : Gal(D.L/D.F), x = extendedAction d g (m y)} = ⊤

open scoped Classical in
theorem fullLabelsOn_insertPair_iff (d : LowDatum D)
    (zS : Gal(D.L/D.F) → Residue D d.lattice 1 × ZMod 2) (U : Finset (PrimeIdeal D.F))
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (R : PrimeIdeal D.F → Prop)
    (hRp : R p) (hRq : R q)
    (t : (↥U → Residue D d.lattice 1 × ZMod 2) × (Residue D d.lattice 1 × ZMod 2) ×
      (Residue D d.lattice 1 × ZMod 2)) :
    (insertPairEquiv U hp hq hpq).symm t ∈
        fullLabelsOn d (insert p (insert q U)) {x | x ∈ insert p (insert q U) ∧ R x} zS ↔
      LabelCondition d p t.2.1 ∧ LabelCondition d q t.2.2 ∧
        FullCondition d zS U R t.1 t.2.1 t.2.2
          (fun y => sectionExtended d p t.2.1 (selPhi D.L y.1))
          (fun y => sectionExtended d q t.2.2 (selPhi D.L y.1)) := by
  have hlab : (∀ x, ((insertPairEquiv U hp hq hpq).symm t x).2 = 1) ∧
      (∀ x : ↥(insert p (insert q U)), d.column (selPhi D.L x.1) =
        residueAction D d.lattice 1 (selPhi D.L x.1) ((insertPairEquiv U hp hq hpq).symm t x).1 -
          ((insertPairEquiv U hp hq hpq).symm t x).1) ↔
      LabelCondition d p t.2.1 ∧ LabelCondition d q t.2.2 ∧
        ∀ y : ↥U, LabelCondition d y.1 (t.1 y) := by
    have h := forall_insertPair_iff U hp hq hpq t (fun z s => LabelCondition d z s)
    constructor
    · rintro ⟨h1, h2⟩
      exact h.1 fun x => ⟨h1 x, h2 x⟩
    · intro h'
      have h'' := h.2 h'
      exact ⟨fun x => (h'' x).1, fun x => (h'' x).2⟩
  have e2 : ∀ x : ↥(insert p (insert q U)),
      secondValueOn d zS x ((insertPairEquiv U hp hq hpq).symm t) =
        secondValueAt d zS x.1 ((insertPairEquiv U hp hq hpq).symm t x)
          (sectionExtended d p t.2.1 (selPhi D.L x.1) +
            sectionExtended d q t.2.2 (selPhi D.L x.1) +
            ∑ y' : ↥U, sectionExtended d y'.1 (t.1 y') (selPhi D.L x.1)) := fun x => by
    rw [secondValueOn_eq, sum_sectionExtended_insertPair]
  have hsec : (∀ x : ↥(insert p (insert q U)),
      x.1 ∉ {x | x ∈ insert p (insert q U) ∧ R x} →
        secondValueOn d zS x ((insertPairEquiv U hp hq hpq).symm t) ∈ frobeniusImage d x.1) ↔
      ∀ y : ↥U, ¬ R y.1 → secondValueAt d zS y.1 (t.1 y)
        (sectionExtended d p t.2.1 (selPhi D.L y.1) +
          sectionExtended d q t.2.2 (selPhi D.L y.1) +
          ∑ y' : ↥U, sectionExtended d y'.1 (t.1 y') (selPhi D.L y.1)) ∈
        frobeniusImage d y.1 := by
    have h := forall_insertPair_iff U hp hq hpq t (fun z s =>
      ¬ (z ∈ insert p (insert q U) ∧ R z) → secondValueAt d zS z s
        (sectionExtended d p t.2.1 (selPhi D.L z) + sectionExtended d q t.2.2 (selPhi D.L z) +
          ∑ y' : ↥U, sectionExtended d y'.1 (t.1 y') (selPhi D.L z)) ∈ frobeniusImage d z)
    constructor
    · intro h'
      have h'' := h.1 fun x hx => (e2 x) ▸ h' x hx
      exact fun y hy => h''.2.2 y fun hy' => hy hy'.2
    · intro h' x hx
      rw [e2]
      exact (h.2 ⟨fun hp' => absurd ⟨Finset.mem_insert_self p _, hRp⟩ hp',
        fun hq' => absurd ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hRq⟩ hq',
        fun y hy => h' y fun hR => hy ⟨mem_insert_insert_of_mem y.2, hR⟩⟩) x hx
  have hcl : {x | ∃ y : ↥(insert p (insert q U)),
      y.1 ∈ {x | x ∈ insert p (insert q U) ∧ R x} ∧
        ∃ g : Gal(D.L/D.F), x = extendedAction d g ((insertPairEquiv U hp hq hpq).symm t y)} =
      {x | (∃ g : Gal(D.L/D.F), x = extendedAction d g t.2.1) ∨
        (∃ g : Gal(D.L/D.F), x = extendedAction d g t.2.2) ∨
        ∃ y : ↥U, R y.1 ∧ ∃ g : Gal(D.L/D.F), x = extendedAction d g (t.1 y)} := by
    ext x
    have h := exists_insertPair_iff U hp hq hpq t (fun z s =>
      (z ∈ insert p (insert q U) ∧ R z) ∧ ∃ g : Gal(D.L/D.F), x = extendedAction d g s)
    refine h.trans ⟨?_, ?_⟩
    · rintro (⟨-, hg⟩ | ⟨-, hg⟩ | ⟨y, hy, hg⟩)
      · exact Or.inl hg
      · exact Or.inr (Or.inl hg)
      · exact Or.inr (Or.inr ⟨y, hy.2, hg⟩)
    · rintro (hg | hg | ⟨y, hy, hg⟩)
      · exact Or.inl ⟨⟨Finset.mem_insert_self p _, hRp⟩, hg⟩
      · exact Or.inr (Or.inl ⟨⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hRq⟩, hg⟩)
      · exact Or.inr (Or.inr ⟨y, ⟨mem_insert_insert_of_mem y.2, hy⟩, hg⟩)
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    obtain ⟨hp', hq', hU⟩ := hlab.1 ⟨h1, h2⟩
    exact ⟨hp', hq', hU, hsec.1 h3, (congrArg AddSubgroup.closure hcl).symm.trans h4⟩
  · rintro ⟨hp', hq', hU, h3, h4⟩
    obtain ⟨h1, h2⟩ := hlab.2 ⟨hp', hq', hU⟩
    exact ⟨⟨h1, h2, hsec.2 h3⟩, (congrArg AddSubgroup.closure hcl).trans h4⟩

open scoped Classical in
theorem zeroExtendedDualTuples_insertPair_iff (d : LowDatum D) (U : Finset (PrimeIdeal D.F))
    {p q : PrimeIdeal D.F} (hp : p ∉ U) (hq : q ∉ U) (hpq : p ≠ q) (R : PrimeIdeal D.F → Prop)
    (hRp : R p) (hRq : R q)
    (t' : (↥U → (Residue D d.lattice 1 →+ ZMod 2)) × (Residue D d.lattice 1 →+ ZMod 2) ×
      (Residue D d.lattice 1 →+ ZMod 2)) :
    (insertPairEquiv U hp hq hpq).symm t' ∈
        zeroExtendedDualTuples d (insert p (insert q U)) {x | x ∈ insert p (insert q U) ∧ R x} ↔
      (∀ h ∈ frobeniusImage d p, t'.2.1 h = 0) ∧ (∀ h ∈ frobeniusImage d q, t'.2.2 h = 0) ∧
        ∀ y : ↥U, (R y.1 → ∀ h ∈ frobeniusImage d y.1, t'.1 y h = 0) ∧ (¬ R y.1 → t'.1 y = 0) := by
  have h := forall_insertPair_iff U hp hq hpq t' (fun z k =>
    (z ∈ insert p (insert q U) ∧ R z → ∀ h ∈ frobeniusImage d z, k h = 0) ∧
      (¬ (z ∈ insert p (insert q U) ∧ R z) → k = 0))
  have e : (insertPairEquiv U hp hq hpq).symm t' ∈
        zeroExtendedDualTuples d (insert p (insert q U)) {x | x ∈ insert p (insert q U) ∧ R x} ↔
      ∀ x : ↥(insert p (insert q U)),
        (x.1 ∈ insert p (insert q U) ∧ R x.1 →
          ∀ h ∈ frobeniusImage d x.1, (insertPairEquiv U hp hq hpq).symm t' x h = 0) ∧
        (¬ (x.1 ∈ insert p (insert q U) ∧ R x.1) →
          (insertPairEquiv U hp hq hpq).symm t' x = 0) := by
    unfold zeroExtendedDualTuples
    rw [Fintype.mem_piFinset]
    refine forall_congr' fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hx : x.1 ∈ insert p (insert q U) ∧ R x.1
    · rw [ite_eq_left (show x.1 ∈ {x | x ∈ insert p (insert q U) ∧ R x} from hx)]
      exact ⟨fun h' => ⟨fun _ => h', fun h'' => absurd hx h''⟩, fun h' => h'.1 hx⟩
    · rw [ite_eq_right (show x.1 ∉ {x | x ∈ insert p (insert q U) ∧ R x} from hx)]
      exact ⟨fun h' => ⟨fun h'' => absurd h'' hx, fun _ => h'⟩, fun h' => h'.2 hx⟩
  refine e.trans (h.trans ⟨?_, ?_⟩)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.1 ⟨Finset.mem_insert_self p _, hRp⟩,
      h2.1 ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hRq⟩,
      fun y => ⟨fun hy => (h3 y).1 ⟨mem_insert_insert_of_mem y.2, hy⟩,
        fun hy => (h3 y).2 fun hy' => hy hy'.2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun _ => h1, fun h' => absurd ⟨Finset.mem_insert_self p _, hRp⟩ h'⟩,
      ⟨fun _ => h2, fun h' =>
        absurd ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self q U), hRq⟩ h'⟩,
      fun y => ⟨fun hy => (h3 y).1 hy.2, fun hy => (h3 y).2 fun hR => hy ⟨?_, hR⟩⟩⟩
    exact mem_insert_insert_of_mem y.2

end B0198.Moment
