module

public import B0094.Collapse.Relative
public import B0053.Moments
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ}

noncomputable def representative (t : ℕ) (G : CycleUnion N) (a : Fin (t + 1)) (v : Fin N) :
    Option (Fin (numVars t G)) := by
  classical
  exact if h : BaseVar.flag a v ∈ allVars t G then
    some (varIndex t G (.inr (.inr ⟨.flag a v, h⟩))) else none

theorem representative_of_mem {G : CycleUnion N} {a : Fin (t + 1)} {v : Fin N}
    (h : BaseVar.flag a v ∈ allVars t G) :
    representative t G a v = some (varIndex t G (.inr (.inr ⟨.flag a v, h⟩))) := by
  unfold representative
  rw [dite_eq_left h]

theorem baseMoment_of_representative {G : CycleUnion N} (ρ : System (numVars t G))
    {a : Fin (t + 1)} {v : Fin N} {x : Fin (numVars t G)}
    (h : representative t G a v = some x) : baseMoment ρ (.flag a v) = moment ρ x := by
  unfold representative at h
  split_ifs at h with hm
  cases h
  unfold baseMoment
  rw [dite_eq_left hm]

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

theorem card_tops_le (q : ℕ) (G : CycleUnion N) (i : Fin t) : (tops q G i).card ≤ q :=
  Finset.card_image_le.trans (card_filter_top_le q)

theorem mem_tops {q : ℕ} {G : CycleUnion N} (i : Fin t) {v : Fin N} (h : N ≤ v.val + q) :
    andVar t G i v ∈ tops q G i :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem baseVar_not_mem_tops (q : ℕ) (G : CycleUnion N) (i : Fin t) (x : Fin (numVars t G)) :
    baseVar t G x ∉ tops q G i := by
  intro h
  obtain ⟨v, -, e⟩ := Finset.mem_image.1 h
  have e' := congrArg Fin.val e
  simp only [andVar, baseVar, baseEmb, Function.Embedding.coeFn_mk, Fin.val_natAdd,
    Fin.val_castAdd] at e'
  have := x.isLt
  omega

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

end B0094
