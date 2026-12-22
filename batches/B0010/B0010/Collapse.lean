module

public import B0010.Relative
public import B0010.Encoding.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0010

open B0010.Statements

variable {t N : ℕ}

noncomputable def representative (t : ℕ) (G : CycleUnion N) (i : Fin (t + 1)) (v : Fin N) :
    Option (Fin (numVars t G)) :=
  firstSlot t G (.inl (.flag i v))

def MomentStep (t : ℕ) (G : CycleUnion N) (k : ℕ) : Prop :=
  ∀ (i : Fin t) (j : Fin N) (S : Family (numVars t G)) (r : System (numVars t G)),
    Consistent 3 S → Subfamily S (rounds (formula t G) k 0) →
    (∀ v x, representative t G i.castSucc v = some x → Forces S x true) →
    (∃ x, representative t G i.succ j = some x ∧ Forces S x false) →
    Supported S r → Compatible 3 r → ¬ Normalized r

def UnitsForced (t : ℕ) (G : CycleUnion N) (k : ℕ) : Prop :=
  (∀ v x, representative t G 0 v = some x → Forces (rounds (formula t G) k 0) x true) ∧
    ∃ x, representative t G (Fin.last t) (root G) = some x ∧
      Forces (rounds (formula t G) k 0) x false

noncomputable def baseEmb (t : ℕ) (G : CycleUnion N) :
    Fin (numVars t G) ↪ Fin (numVars t G + t * N) :=
  ⟨Fin.castAdd (t * N), Fin.castAdd_injective _ _⟩

noncomputable def baseVar (t : ℕ) (G : CycleUnion N) (x : Fin (numVars t G)) :
    Fin (numVars t G + t * N) :=
  baseEmb t G x

noncomputable def andVar (t : ℕ) (G : CycleUnion N) (i : Fin t) (v : Fin N) :
    Fin (numVars t G + t * N) :=
  Fin.natAdd (numVars t G) (finProdFinEquiv (i, v))

def prev (q : ℕ) (v : Fin N) : Option (Fin N) :=
  if h : q ≤ v.val then some ⟨v.val - q, by have := v.isLt; omega⟩ else none

noncomputable def leaves (q : ℕ) (G : CycleUnion N) (i : Fin t) (v : Fin N) :
    Finset (Fin (numVars t G)) :=
  (Finset.univ.filter fun u : Fin N => u.val ≤ v.val ∧ u.val % q = v.val % q).biUnion
    fun u => (representative t G i.castSucc u).toFinset

noncomputable def andValue (q : ℕ) (G : CycleUnion N) (i : Fin t) (v : Fin N)
    (x : Fin (numVars t G) → Bool) : Bool :=
  decide (∀ y ∈ leaves q G i v, x y = true)

noncomputable def andAssignment (t q : ℕ) (G : CycleUnion N) (x : Fin (numVars t G) → Bool) :
    Fin (t * N) → Bool :=
  fun j => andValue q G (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 x

noncomputable def children (q : ℕ) (G : CycleUnion N) (i : Fin t) (v : Fin N) :
    List (Fin (numVars t G + t * N)) :=
  (representative t G i.castSucc v).toList.map (baseVar t G) ++
    (prev q v).toList.map (andVar t G i)

def andClauses {m : ℕ} (y : Fin m) (ch : List (Fin m)) : CNF m :=
  ((ch.map fun c => (c, false)) ++ [(y, true)]) :: ch.map fun c => [(y, false), (c, true)]

noncomputable def andFormula (q t : ℕ) (G : CycleUnion N) : CNF (numVars t G + t * N) :=
  (List.finRange t).flatMap fun i =>
    (List.finRange N).flatMap fun v => andClauses (andVar t G i v) (children q G i v)

noncomputable def tops (q : ℕ) (G : CycleUnion N) (i : Fin t) :
    Finset (Fin (numVars t G + t * N)) :=
  (Finset.univ.filter fun v : Fin N => N ≤ v.val + q).image (andVar t G i)

noncomputable def pinScope (q : ℕ) (G : CycleUnion N) (i : Fin t) (x : Fin (numVars t G)) :
    Finset (Fin (numVars t G + t * N)) :=
  insert (baseVar t G x) (tops q G i)

theorem prev_spec {q : ℕ} {v u : Fin N} : prev q v = some u ↔ q ≤ v.val ∧ u.val + q = v.val := by
  unfold prev
  by_cases h : q ≤ v.val
  · rw [dite_eq_left h]
    constructor
    · intro e
      rw [Option.some.injEq] at e
      subst e
      refine ⟨h, ?_⟩
      show v.val - q + q = v.val
      omega
    · rintro ⟨-, h2⟩
      refine congrArg some (Fin.ext ?_)
      show v.val - q = u.val
      omega
  · rw [dite_eq_right h]
    constructor
    · intro e
      exact absurd e (by simp)
    · rintro ⟨h1, -⟩
      exact absurd h1 h

theorem mem_leaves {q : ℕ} {G : CycleUnion N} {i : Fin t} {v : Fin N}
    {y : Fin (numVars t G)} :
    y ∈ leaves q G i v ↔ ∃ u : Fin N, u.val ≤ v.val ∧ u.val % q = v.val % q ∧
      representative t G i.castSucc u = some y := by
  unfold leaves
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Option.mem_toFinset, Option.mem_def, and_assoc]

theorem andValue_iff {q : ℕ} (hq : 0 < q) (G : CycleUnion N) (i : Fin t) (v : Fin N)
    (x : Fin (numVars t G) → Bool) :
    andValue q G i v x = true ↔
      (∀ g, representative t G i.castSucc v = some g → x g = true) ∧
        ∀ u, prev q v = some u → andValue q G i u x = true := by
  simp only [andValue, decide_eq_true_eq]
  constructor
  · intro H
    refine ⟨fun g hg => H g (mem_leaves.2 ⟨v, le_rfl, rfl, hg⟩), fun u hu y hy => H y ?_⟩
    obtain ⟨h1, h2⟩ := prev_spec.1 hu
    obtain ⟨w, hw1, hw2, hw3⟩ := mem_leaves.1 hy
    refine mem_leaves.2 ⟨w, by omega, ?_, hw3⟩
    rw [hw2, ← h2, Nat.add_mod_right]
  · rintro ⟨H1, H2⟩ y hy
    obtain ⟨w, hw1, hw2, hw3⟩ := mem_leaves.1 hy
    by_cases hwv : w = v
    · subst hwv
      exact H1 y hw3
    · have hlt : w.val < v.val := lt_of_le_of_ne hw1 fun e => hwv (Fin.ext e)
      have hdvd : q ∣ v.val - w.val :=
        Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hw2.symm)
      have hle : q ≤ v.val - w.val := Nat.le_of_dvd (by omega) hdvd
      have hqv : q ≤ v.val := by omega
      have hu : prev q v = some ⟨v.val - q, by have := v.isLt; omega⟩ :=
        prev_spec.2 ⟨hqv, by show v.val - q + q = v.val; omega⟩
      refine H2 _ hu y (mem_leaves.2 ⟨w, by show w.val ≤ v.val - q; omega, ?_, hw3⟩)
      show w.val % q = (v.val - q) % q
      have e : (v.val - q + q) % q = (v.val - q) % q := Nat.add_mod_right _ _
      rw [Nat.sub_add_cancel hqv] at e
      rw [hw2, e]

theorem mem_children {q : ℕ} {G : CycleUnion N} {i : Fin t} {v : Fin N}
    {c : Fin (numVars t G + t * N)} :
    c ∈ children q G i v ↔
      (∃ g, representative t G i.castSucc v = some g ∧ baseVar t G g = c) ∨
        ∃ u, prev q v = some u ∧ andVar t G i u = c := by
  unfold children
  simp only [List.mem_append, List.mem_map, Option.mem_toList]

theorem length_children_le (q : ℕ) (G : CycleUnion N) (i : Fin t) (v : Fin N) :
    (children q G i v).length ≤ 2 := by
  unfold children
  rw [List.length_append, List.length_map, List.length_map]
  have h1 : (representative t G i.castSucc v).toList.length ≤ 1 := by
    cases representative t G i.castSucc v <;> simp
  have h2 : (prev q v).toList.length ≤ 1 := by
    cases prev q v <;> simp
  omega

theorem append_baseVar (q : ℕ) (G : CycleUnion N) (x : Fin (numVars t G) → Bool)
    (y : Fin (numVars t G)) : Fin.append x (andAssignment t q G x) (baseVar t G y) = x y :=
  Fin.append_left x _ y

theorem append_andVar (q : ℕ) (G : CycleUnion N) (x : Fin (numVars t G) → Bool) (i : Fin t)
    (v : Fin N) : Fin.append x (andAssignment t q G x) (andVar t G i v) = andValue q G i v x := by
  unfold andVar
  rw [Fin.append_right]
  simp [andAssignment]

theorem andClauses_sat {m : ℕ} (X : Fin m → Bool) (y : Fin m) (ch : List (Fin m))
    (h : X y = true ↔ ∀ c ∈ ch, X c = true) : Satisfies X (andClauses y ch) := by
  intro cl hcl
  rcases List.mem_cons.1 hcl with rfl | hcl
  · by_cases hy : X y = true
    · exact ⟨(y, true), List.mem_append_right _ (List.mem_singleton_self _), hy⟩
    · have hne : ¬ ∀ c ∈ ch, X c = true := fun H => hy (h.2 H)
      push Not at hne
      obtain ⟨c, hc, hXc⟩ := hne
      refine ⟨(c, false), List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩), ?_⟩
      simpa using hXc
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    by_cases hy : X y = true
    · exact ⟨(c, true), by simp, h.1 hy c hc⟩
    · exact ⟨(y, false), by simp, by simpa using hy⟩

theorem andFormula_sat {q : ℕ} (hq : 0 < q) (G : CycleUnion N) (x : Fin (numVars t G) → Bool) :
    Satisfies (Fin.append x (andAssignment t q G x)) (andFormula q t G) := by
  intro cl hcl
  obtain ⟨i, -, hcl⟩ := List.mem_flatMap.1 hcl
  obtain ⟨v, -, hcl⟩ := List.mem_flatMap.1 hcl
  refine andClauses_sat _ _ _ ?_ cl hcl
  rw [append_andVar, andValue_iff hq]
  constructor
  · rintro ⟨h1, h2⟩ c hc
    rcases mem_children.1 hc with ⟨g, hg, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [append_baseVar]
      exact h1 g hg
    · rw [append_andVar]
      exact h2 u hu
  · intro H
    refine ⟨fun g hg => ?_, fun u hu => ?_⟩
    · have e := H _ (mem_children.2 (Or.inl ⟨g, hg, rfl⟩))
      rwa [append_baseVar] at e
    · have e := H _ (mem_children.2 (Or.inr ⟨u, hu, rfl⟩))
      rwa [append_andVar] at e

theorem card_residue_le (q : ℕ) (hq : 0 < q) (c : ℕ) :
    (Finset.univ.filter fun u : Fin N => u.val % q = c).card ≤ (N + q - 1) / q := by
  calc _ ≤ (Finset.range ((N + q - 1) / q)).card := by
        apply Finset.card_le_card_of_injOn (fun u : Fin N => u.val / q)
        · intro u _
          rw [Finset.mem_coe, Finset.mem_range]
          have hu := u.isLt
          have h1 : u.val / q ≤ (N - 1) / q := Nat.div_le_div_right (by omega)
          have h2 : (N - 1 + q) / q = (N - 1) / q + 1 := Nat.add_div_right _ hq
          have h3 : N + q - 1 = N - 1 + q := by omega
          show u.val / q < (N + q - 1) / q
          rw [h3, h2]
          omega
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          have hab' : a.val / q = b.val / q := hab
          apply Fin.ext
          rw [← Nat.div_add_mod a.val q, ← Nat.div_add_mod b.val q, hab', ha.2, hb.2]
    _ = (N + q - 1) / q := Finset.card_range _

theorem card_leaves_le {q : ℕ} (hq : 0 < q) (G : CycleUnion N) (i : Fin t) (v : Fin N) :
    (leaves q G i v).card ≤ (N + q - 1) / q := by
  have hs : leaves q G i v =
      (Finset.univ.filter fun u : Fin N => u.val ≤ v.val ∧ u.val % q = v.val % q).biUnion
        fun u => (representative t G i.castSucc u).toFinset := rfl
  rw [hs]
  refine Finset.card_biUnion_le.trans ?_
  calc _ ≤ ∑ u ∈ (Finset.univ.filter fun u : Fin N => u.val ≤ v.val ∧ u.val % q = v.val % q),
          1 := by
        refine Finset.sum_le_sum fun u _ => ?_
        cases representative t G i.castSucc u <;> simp
    _ = (Finset.univ.filter fun u : Fin N => u.val ≤ v.val ∧ u.val % q = v.val % q).card := by
        rw [Finset.card_eq_sum_ones]
    _ ≤ (Finset.univ.filter fun u : Fin N => u.val % q = v.val % q).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, hu.2.2⟩
    _ ≤ _ := card_residue_le q hq _

theorem andFormula_definitions {q : ℕ} (hq : 0 < q) (t : ℕ) (G : CycleUnion N) :
    BoundedDefinitions (numVars t G) (t * N) ((N + q - 1) / q) (andFormula q t G) := by
  refine ⟨fun j => leaves q G (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2,
    fun j x => andAssignment t q G x j, ?_, ?_, ?_⟩
  · intro j
    exact card_leaves_le hq G _ _
  · intro j x x' h
    exact decide_eq_decide.2 (forall₂_congr fun y hy => by rw [h y hy])
  · intro x
    exact andFormula_sat hq G x

theorem card_filter_top_le (q : ℕ) :
    (Finset.univ.filter fun v : Fin N => N ≤ v.val + q).card ≤ q := by
  calc _ ≤ (Finset.range q).card := by
        apply Finset.card_le_card_of_injOn (fun v : Fin N => v.val + q - N)
        · intro v hv
          rw [Finset.mem_coe, Finset.mem_filter] at hv
          rw [Finset.mem_coe, Finset.mem_range]
          have := v.isLt
          show v.val + q - N < q
          omega
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          have hab' : a.val + q - N = b.val + q - N := hab
          apply Fin.ext
          omega
    _ = q := Finset.card_range q

theorem card_pinScope_le (q : ℕ) (G : CycleUnion N) (i : Fin t) (x : Fin (numVars t G)) :
    (pinScope q G i x).card ≤ q + 1 := by
  have h1 := Finset.card_insert_le (baseVar t G x) (tops q G i)
  have h2 : (tops q G i).card ≤ q := Finset.card_image_le.trans (card_filter_top_le q)
  unfold pinScope
  omega

theorem mem_tops {q : ℕ} {G : CycleUnion N} (i : Fin t) {v : Fin N} (h : N ≤ v.val + q) :
    andVar t G i v ∈ tops q G i :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem card_scope_le {m : ℕ} (y : Fin m) (c : Clause m) :
    (insert y (c.map Prod.fst).toFinset).card ≤ c.length + 1 := by
  have h1 := Finset.card_insert_le y (c.map Prod.fst).toFinset
  have h2 := List.toFinset_card_le (c.map Prod.fst)
  rw [List.length_map] at h2
  omega

theorem mem_extend_base (q : ℕ) (G : CycleUnion N) {c : Clause (numVars t G)}
    (hc : c ∈ formula t G) :
    c.map (fun l => (baseEmb t G l.1, l.2)) ∈ extend (formula t G) (andFormula q t G) :=
  List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)

theorem mem_extend_and {q : ℕ} {G : CycleUnion N} {i : Fin t} {v : Fin N}
    {cl : Clause (numVars t G + t * N)} (h : cl ∈ andClauses (andVar t G i v) (children q G i v)) :
    cl ∈ extend (formula t G) (andFormula q t G) :=
  List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_flatMap.2 ⟨v, List.mem_finRange v, h⟩⟩)

theorem forces_child {q w : ℕ} {G : CycleUnion N} {S : Family (numVars t G + t * N)}
    (hS : Consistent w S) (hw : 3 ≤ w)
    (hF : ∀ U s, S U s → PartialSatisfies (extend (formula t G) (andFormula q t G)) U s)
    {i : Fin t} {v : Fin N} {c : Fin (numVars t G + t * N)} (hc : c ∈ children q G i v)
    (h : Forces S (andVar t G i v) true) : Forces S c true := by
  have hcl : [(andVar t G i v, false), (c, true)] ∈
      andClauses (andVar t G i v) (children q G i v) :=
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  refine forces_of_clause hS hF (mem_extend_and hcl) ?_ ?_
  · have := card_scope_le c [(andVar t G i v, false), (c, true)]
    simp only [List.length_cons, List.length_nil] at this
    omega
  · intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inr h
    · exact Or.inl rfl

theorem forces_parent {q w : ℕ} {G : CycleUnion N} {S : Family (numVars t G + t * N)}
    (hS : Consistent w S) (hw : 4 ≤ w)
    (hF : ∀ U s, S U s → PartialSatisfies (extend (formula t G) (andFormula q t G)) U s)
    {i : Fin t} {v : Fin N} (h : ∀ c ∈ children q G i v, Forces S c true) :
    Forces S (andVar t G i v) true := by
  have hcl : ((children q G i v).map fun c => (c, false)) ++ [(andVar t G i v, true)] ∈
      andClauses (andVar t G i v) (children q G i v) :=
    List.mem_cons.2 (Or.inl rfl)
  refine forces_of_clause hS hF (mem_extend_and hcl) ?_ ?_
  · have h1 := card_scope_le (andVar t G i v)
      (((children q G i v).map fun c => (c, false)) ++ [(andVar t G i v, true)])
    have h2 := length_children_le q G i v
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at h1
    omega
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
      exact Or.inr (h c hc)
    · rw [List.mem_singleton] at hl
      exact Or.inl hl

theorem not_extendable {k q : ℕ} (hq : 0 < q) (hqk : q + 4 ≤ k) {G : CycleUnion N}
    (hm : MomentStep t G k) (i : Fin t) (j : Fin N) {x : Fin (numVars t G)}
    (hx : representative t G i.succ j = some x) (α : Partial (pinScope q G i x))
    (hα : ∀ y (hy : y ∈ tops q G i), α ⟨y, Finset.mem_insert_of_mem hy⟩ = true)
    (hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false) :
    ¬ IntegerExtendable k (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α := by
  intro he
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable he
  have hR := rounds_consistent (extend (formula t G) (andFormula q t G)) k 0
  have hPc := card_pinScope_le q G i x
  have hP : (pinScope q G i x).card + 3 ≤ k := by omega
  have hPk : (pinScope q G i x).card ≤ k := by omega
  have hS := relative_consistent hR α hP
  have hSR := relative_sub hR.1 (pinScope q G i x) α
  have hSF : ∀ U s, relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α U s →
      PartialSatisfies (extend (formula t G) (andFormula q t G)) U s :=
    fun U s hs => (rounds_sub_localHom _ k 0 U s (hSR U s hs)).2
  have htop : ∀ v : Fin N, N ≤ v.val + q →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (pinScope q G i x) α) (andVar t G i v) true := by
    intro v hv
    have hy := mem_tops (G := G) i hv
    have e := relative_forces (S := rounds (extend (formula t G) (andFormula q t G)) k 0) α
      (Finset.mem_insert_of_mem hy)
    rwa [hα _ hy] at e
  have hall : ∀ d, ∀ v : Fin N, N - v.val ≤ d →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (pinScope q G i x) α) (andVar t G i v) true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have := v.isLt
      omega
    | succ d ih =>
      intro v hv
      by_cases hvq : N ≤ v.val + q
      · exact htop v hvq
      · have hw : v.val + q < N := by omega
        have h1 := ih ⟨v.val + q, hw⟩ (by show N - (v.val + q) ≤ d; omega)
        have hc : andVar t G i v ∈ children q G i ⟨v.val + q, hw⟩ :=
          mem_children.2 (Or.inr ⟨v, prev_spec.2 ⟨by show q ≤ v.val + q; omega, rfl⟩, rfl⟩)
        exact forces_child hS le_rfl hSF hc h1
  have hrep : ∀ v g, representative t G i.castSucc v = some g →
      Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
        (pinScope q G i x) α) (baseVar t G g) true := by
    intro v g hg
    exact forces_child hS le_rfl hSF (mem_children.2 (Or.inl ⟨g, hg, rfl⟩))
      (hall (N - v.val) v le_rfl)
  have hx0 : Forces (relative (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α) (baseVar t G x) false := by
    have e := relative_forces (S := rounds (extend (formula t G) (andFormula q t G)) k 0) α
      (Finset.mem_insert_self (baseVar t G x) (tops q G i))
    rwa [hα0] at e
  have hone : r (pinScope q G i x) α = 1 := by
    rw [hpin]
    simp
  refine hm i j _ _ (pullback_consistent (baseEmb t G) hS) ?_
    (fun v g hg => forces_pullback (baseEmb t G) (hrep v g hg))
    ⟨x, hx, forces_pullback (baseEmb t G) hx0⟩
    (pullSystem_supported (baseEmb t G) (condition_supported_relative hsupp _ α))
    (pullSystem_compatible (baseEmb t G) (condition_compatible hcomp α hP))
    (pullSystem_normalized (baseEmb t G) (condition_normalized hcomp hPk hone))
  intro U s hs
  exact pullback_rounds (baseEmb t G) (fun c hc => mem_extend_base q G hc) U s
    (pullback_mono (baseEmb t G) hSR U s hs)

theorem layer_step {k q : ℕ} (hq : 0 < q) (hqk : q + 4 ≤ k) {G : CycleUnion N}
    (hm : MomentStep t G k) (i : Fin t)
    (h : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (baseVar t G x) true) :
    ∀ j x, representative t G i.succ j = some x →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (baseVar t G x) true := by
  have hT := rounds_consistent (extend (formula t G) (andFormula q t G)) k 1
  have hTF : ∀ U s, rounds (extend (formula t G) (andFormula q t G)) k 1 U s →
      PartialSatisfies (extend (formula t G) (andFormula q t G)) U s :=
    fun U s hs => (rounds_sub_localHom _ k 1 U s hs).2
  have hstep : ∀ v : Fin N, (∀ u : Fin N, u.val < v.val →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i u) true) →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i v) true := by
    intro v ih
    refine forces_parent hT (by omega) hTF fun c hc => ?_
    rcases mem_children.1 hc with ⟨g, hg, rfl⟩ | ⟨u, hu, rfl⟩
    · exact h v g hg
    · have := (prev_spec.1 hu).2
      exact ih u (by omega)
  have hand : ∀ d, ∀ v : Fin N, v.val ≤ d →
      Forces (rounds (extend (formula t G) (andFormula q t G)) k 1) (andVar t G i v) true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      exact hstep v fun u hu => absurd hu (by omega)
    | succ d ih =>
      intro v hv
      exact hstep v fun u hu => ih u (by omega)
  intro j x hx U s hs hxU
  have h1 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ U :=
    Finset.singleton_subset_iff.2 hxU
  have hs1 := hT.1 _ _ h1 s hs
  have h2 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ pinScope q G i x :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have hPc := card_pinScope_le q G i x
  obtain ⟨α, hαT, hαr⟩ := exists_extension hT.2 h2 (by omega) hs1
  have hval : s ⟨baseVar t G x, hxU⟩ = α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ :=
    (congrFun hαr ⟨baseVar t G x, Finset.mem_singleton_self _⟩).symm
  rw [hval]
  by_contra hne
  have hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false := by simpa using hne
  have hαtops : ∀ y (hy : y ∈ tops q G i), α ⟨y, Finset.mem_insert_of_mem hy⟩ = true := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hand v.val v le_rfl _ α hαT _
  have hfilt : integerFilter k (rounds (extend (formula t G) (andFormula q t G)) k 0)
      (pinScope q G i x) α := closure_sub k _ _ α hαT
  exact not_extendable hq hqk hm i j hx α hαtops hα0 hfilt.2

theorem rejects_one {k : ℕ} (hk : 5 ≤ k) (G : CycleUnion N) (hm : MomentStep t G k)
    (hu : UnitsForced t G k) :
    RejectsWithin (extend (formula t G) (andFormula (k - 4) t G)) k 1 := by
  intro U0 s0 hs0
  have hq : 0 < k - 4 := by omega
  have hqk : k - 4 + 4 ≤ k := by omega
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 4) t G)) k 1
  have hTR := rounds_antitone (extend (formula t G) (andFormula (k - 4) t G)) k 0
  have hR0 := pullback_rounds (baseEmb t G) (F := formula t G) (k := k)
    (fun c hc => mem_extend_base (k - 4) G hc)
  have htrans : ∀ x b, Forces (rounds (formula t G) k 0) x b →
      Forces (rounds (extend (formula t G) (andFormula (k - 4) t G)) k 1) (baseVar t G x) b :=
    fun x b hf => Forces.mono hTR (forces_of_pullback (baseEmb t G)
      (rounds_consistent _ k 0).1 (Forces.mono hR0 hf))
  have hlayer : ∀ ℓ : ℕ, ∀ a : Fin (t + 1), a.val = ℓ → ∀ v x,
      representative t G a v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 4) t G)) k 1)
        (baseVar t G x) true := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro a ha v x hx
      obtain rfl : a = 0 := Fin.ext (by simpa using ha)
      exact htrans x true (hu.1 v x hx)
    | succ ℓ ih =>
      intro a ha v x hx
      have hℓ : ℓ < t := by have := a.isLt; omega
      have ha' : a = (⟨ℓ, hℓ⟩ : Fin t).succ := Fin.ext (by simp [ha])
      subst ha'
      exact layer_step hq hqk hm ⟨ℓ, hℓ⟩
        (fun v' x' hx' => ih _ (by simp) v' x' hx') v x hx
  obtain ⟨x, hx, hxf⟩ := hu.2
  have htrue := hlayer t (Fin.last t) (Fin.val_last t) (root G) x hx
  have hfalse := htrans x false hxf
  have hnil := hT.1 ∅ U0 (Finset.empty_subset U0) s0 hs0
  have hc : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))).card ≤ k := by
    rw [Finset.card_singleton]
    omega
  obtain ⟨s1, hs1, -⟩ := exists_extension hT.2 (Finset.empty_subset _) hc hnil
  have e1 := htrue _ s1 hs1 (Finset.mem_singleton_self _)
  have e2 := hfalse _ s1 hs1 (Finset.mem_singleton_self _)
  rw [e1] at e2
  cases e2

theorem collapse (t : ℕ) (G : CycleUnion N) {k : ℕ} (hk : 5 ≤ k) (hm : MomentStep t G k)
    (hu : UnitsForced t G k) :
    ∃ (m : ℕ) (G' : CNF (numVars t G + m)),
      BoundedDefinitions (numVars t G) m ((N + (k - 4) - 1) / (k - 4)) G' ∧
        RejectsWithin (extend (formula t G) G') k 1 :=
  ⟨t * N, andFormula (k - 4) t G, andFormula_definitions (by omega) t G,
    rejects_one hk G hm hu⟩

end B0010
