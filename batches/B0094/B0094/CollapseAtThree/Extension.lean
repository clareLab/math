module

public import B0094.CollapseAtThree.SumSites
public import B0094.Collapse.Chains
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N}

abbrev Pattern := Bool × Bool × Bool

def excluded : List Pattern :=
  [(false, false, true), (false, true, false), (false, true, true), (true, true, true),
    (true, false, false)]

abbrev SumSiteVar (t : ℕ) (G : CycleUnion N) := SumSite t G × (Pattern ⊕ Bool ⊕ Fin 3)

abbrev Input (t : ℕ) (G : CycleUnion N) := Fin (numVars t G) ⊕ SumSite t G × Pattern

noncomputable def representatives (G : CycleUnion N) (a : Fin (t + 1)) :
    List (Fin (numVars t G)) :=
  (List.finRange N).filterMap (representative t G a)

noncomputable def inputs (G : CycleUnion N) (i : Fin t) (j : Fin N) : List (Input t G) :=
  (representatives G i.castSucc).map Sum.inl ++
    (sumSitesOf G i j).flatMap fun w => excluded.map fun u => Sum.inr (w, u)

abbrev GateVar (t : ℕ) (G : CycleUnion N) :=
  Σ ij : Fin t × Fin N, Fin ((inputs G ij.1 ij.2).length + 1)

abbrev NewVar (t : ℕ) (G : CycleUnion N) := SumSiteVar t G ⊕ GateVar t G

noncomputable def numNew (t : ℕ) (G : CycleUnion N) : ℕ :=
  Fintype.card (NewVar t G)

noncomputable def newIndex (t : ℕ) (G : CycleUnion N) : NewVar t G ≃ Fin (numNew t G) :=
  Fintype.equivFin (NewVar t G)

noncomputable def originalVar (x : Fin (numVars t G)) : Fin (numVars t G + numNew t G) :=
  Fin.castAdd (numNew t G) x

noncomputable def originalLit (l : Fin (numVars t G) × Bool) :
    Fin (numVars t G + numNew t G) × Bool :=
  (originalVar l.1, l.2)

noncomputable def newVar (z : NewVar t G) : Fin (numVars t G + numNew t G) :=
  Fin.natAdd (numVars t G) (newIndex t G z)

noncomputable def indicatorVar (w : SumSite t G) (u : Pattern) : Fin (numVars t G + numNew t G) :=
  newVar (.inl (w, .inl u))

noncomputable def pairVar (w : SumSite t G) (b : Bool) : Fin (numVars t G + numNew t G) :=
  newVar (.inl (w, .inr (.inl b)))

noncomputable def productVar (w : SumSite t G) (ℓ : Fin 3) : Fin (numVars t G + numNew t G) :=
  newVar (.inl (w, .inr (.inr ℓ)))

noncomputable def gateVar (G : CycleUnion N) (i : Fin t) (j : Fin N)
    (k : Fin ((inputs G i j).length + 1)) : Fin (numVars t G + numNew t G) :=
  newVar (.inr ⟨(i, j), k⟩)

noncomputable def topGate (G : CycleUnion N) (i : Fin t) (j : Fin N) :
    Fin (numVars t G + numNew t G) :=
  gateVar G i j (Fin.last _)

noncomputable def inputLit : Input t G → Fin (numVars t G + numNew t G) × Bool
  | .inl x => (originalVar x, true)
  | .inr (w, u) => (indicatorVar w u, false)

def oriented {α : Type} (b : Bool) (l : α × Bool) : α × Bool :=
  if b then l else neg l

def conjunctionClauses {n : ℕ} (c : Fin n) (l1 l2 : Fin n × Bool) : CNF n :=
  [[(c, false), l1], [(c, false), l2], [(c, true), neg l1, neg l2]]

noncomputable def sumSiteLit (w : SumSite t G) : Fin 3 → Fin (numVars t G) × Bool :=
  ![pLit w, aLit w, bLit w]

noncomputable def indicatorClauses (w : SumSite t G) (u : Pattern) :
    CNF (numVars t G + numNew t G) :=
  [[(indicatorVar w u, false), oriented u.1 (originalLit (pLit w))],
    [(indicatorVar w u, false), oriented u.2.1 (originalLit (aLit w))],
    [(indicatorVar w u, false), oriented u.2.2 (originalLit (bLit w))]]

noncomputable def sumSiteClauses (w : SumSite t G) : CNF (numVars t G + numNew t G) :=
  (Finset.univ : Finset Pattern).toList.flatMap (indicatorClauses w) ++
    conjunctionClauses (pairVar w false) (originalLit (aLit w)) (neg (originalLit (bLit w))) ++
    conjunctionClauses (pairVar w true) (originalLit (pLit w)) (neg (originalLit (bLit w))) ++
    (Constraint.sum (pairVar w false, true) (indicatorVar w (true, true, false), true)
      (indicatorVar w (false, true, false), true)).clauses ++
    (Constraint.sum (pairVar w true, true) (indicatorVar w (true, true, false), true)
      (indicatorVar w (true, false, false), true)).clauses ++
    (List.finRange 3).flatMap (fun ℓ => conjunctionClauses (productVar w ℓ)
      (topGate G w.1.1 w.1.2.1, true) (originalLit (sumSiteLit w ℓ))) ++
    (Constraint.sum (productVar w 0, true) (productVar w 1, true) (productVar w 2, true)).clauses

noncomputable def gateClauses (G : CycleUnion N) (i : Fin t) (j : Fin N) :
    CNF (numVars t G + numNew t G) :=
  [(gateVar G i j 0, true)] :: (List.finRange (inputs G i j).length).flatMap fun k =>
    conjunctionClauses (gateVar G i j k.succ) (gateVar G i j k.castSucc, true)
      (inputLit ((inputs G i j).get k))

noncomputable def extension (t : ℕ) (G : CycleUnion N) : CNF (numVars t G + numNew t G) :=
  (Finset.univ : Finset (SumSite t G)).toList.flatMap sumSiteClauses ++
    (List.finRange t).flatMap fun i => (List.finRange N).flatMap fun j => gateClauses G i j

theorem mem_extension_sumSite (w : SumSite t G) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ sumSiteClauses w) : c ∈ extension t G :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨w, Finset.mem_toList.2 (Finset.mem_univ _), h⟩)

theorem mem_extension_gate (i : Fin t) (j : Fin N) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ gateClauses G i j) : c ∈ extension t G :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨j, List.mem_finRange _, h⟩⟩)

theorem mem_extend_original {c : Clause (numVars t G)} (h : c ∈ formula t G) :
    c.map originalLit ∈ extend (formula t G) (extension t G) :=
  List.mem_append_left _ (List.mem_map.2 ⟨c, h, rfl⟩)

theorem mem_extend_new {c : Clause (numVars t G + numNew t G)} (h : c ∈ extension t G) :
    c ∈ extend (formula t G) (extension t G) :=
  List.mem_append_right _ h

theorem indicator_mem (w : SumSite t G) (u : Pattern) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ indicatorClauses w u) : c ∈ extend (formula t G) (extension t G) := by
  refine mem_extend_new (mem_extension_sumSite w ?_)
  unfold sumSiteClauses
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (List.mem_flatMap.2
    ⟨u, Finset.mem_toList.2 (Finset.mem_univ _), h⟩))))))

theorem pair_mem (w : SumSite t G) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ conjunctionClauses (pairVar w false) (originalLit (aLit w))
      (neg (originalLit (bLit w))) ∨
      c ∈ conjunctionClauses (pairVar w true) (originalLit (pLit w))
        (neg (originalLit (bLit w)))) :
    c ∈ extend (formula t G) (extension t G) := by
  refine mem_extend_new (mem_extension_sumSite w ?_)
  unfold sumSiteClauses
  simp only [List.mem_append]
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))

theorem pairSum_mem (w : SumSite t G) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ (Constraint.sum (pairVar w false, true) (indicatorVar w (true, true, false), true)
      (indicatorVar w (false, true, false), true)).clauses ∨
      c ∈ (Constraint.sum (pairVar w true, true) (indicatorVar w (true, true, false), true)
        (indicatorVar w (true, false, false), true)).clauses) :
    c ∈ extend (formula t G) (extension t G) := by
  refine mem_extend_new (mem_extension_sumSite w ?_)
  unfold sumSiteClauses
  simp only [List.mem_append]
  rcases h with h | h
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))

theorem product_mem (w : SumSite t G) (ℓ : Fin 3) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ conjunctionClauses (productVar w ℓ) (topGate G w.1.1 w.1.2.1, true)
      (originalLit (sumSiteLit w ℓ))) :
    c ∈ extend (formula t G) (extension t G) := by
  refine mem_extend_new (mem_extension_sumSite w ?_)
  unfold sumSiteClauses
  simp only [List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.2 ⟨ℓ, List.mem_finRange _, h⟩))

theorem productSum_mem (w : SumSite t G) {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ (Constraint.sum (productVar w 0, true) (productVar w 1, true)
      (productVar w 2, true)).clauses) :
    c ∈ extend (formula t G) (extension t G) := by
  refine mem_extend_new (mem_extension_sumSite w ?_)
  unfold sumSiteClauses
  simp only [List.mem_append]
  exact Or.inr h

theorem gateUnit_mem (i : Fin t) (j : Fin N) :
    [(gateVar G i j 0, true)] ∈ extend (formula t G) (extension t G) :=
  mem_extend_new (mem_extension_gate i j List.mem_cons_self)

theorem gateStep_mem (i : Fin t) (j : Fin N) (k : Fin (inputs G i j).length)
    {c : Clause (numVars t G + numNew t G)}
    (h : c ∈ conjunctionClauses (gateVar G i j k.succ) (gateVar G i j k.castSucc, true)
      (inputLit ((inputs G i j).get k))) :
    c ∈ extend (formula t G) (extension t G) :=
  mem_extend_new (mem_extension_gate i j (List.mem_cons_of_mem _
    (List.mem_flatMap.2 ⟨k, List.mem_finRange _, h⟩)))

theorem mem_representatives {a : Fin (t + 1)} {y : Fin (numVars t G)} :
    y ∈ representatives G a ↔ ∃ v, representative t G a v = some y := by
  unfold representatives
  simp [List.mem_filterMap]

theorem inl_mem_inputs {i : Fin t} {j : Fin N} {y : Fin (numVars t G)}
    (h : y ∈ representatives G i.castSucc) : Sum.inl y ∈ inputs G i j :=
  List.mem_append_left _ (List.mem_map.2 ⟨y, h, rfl⟩)

theorem inr_mem_inputs (w : SumSite t G) {u : Pattern} (hu : u ∈ excluded) :
    Sum.inr (w, u) ∈ inputs G w.1.1 w.1.2.1 :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨w, mem_sumSitesOf w, List.mem_map.2 ⟨u, hu, rfl⟩⟩)

theorem mem_inputs {i : Fin t} {j : Fin N} {d : Input t G} (h : d ∈ inputs G i j) :
    (∃ y, y ∈ representatives G i.castSucc ∧ d = .inl y) ∨
      ∃ w u, w ∈ sumSitesOf G i j ∧ u ∈ excluded ∧ d = .inr (w, u) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨y, hy, rfl⟩
  · obtain ⟨w, hw, h⟩ := List.mem_flatMap.1 h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨w, u, hw, hu, rfl⟩

def bit {n : ℕ} (x : Fin n → Bool) (l : Fin n × Bool) : Bool :=
  decide (x l.1 = l.2)

noncomputable def sumSitePattern (x : Fin (numVars t G) → Bool) (w : SumSite t G) : Pattern :=
  (bit x (pLit w), bit x (aLit w), bit x (bLit w))

noncomputable def indicatorValue (x : Fin (numVars t G) → Bool) (w : SumSite t G) (u : Pattern) :
    Bool :=
  decide (sumSitePattern x w = u)

noncomputable def pairValue (x : Fin (numVars t G) → Bool) (w : SumSite t G) : Bool → Bool
  | false => bit x (aLit w) && !bit x (bLit w)
  | true => bit x (pLit w) && !bit x (bLit w)

noncomputable def inputValue (x : Fin (numVars t G) → Bool) : Input t G → Bool
  | .inl y => x y
  | .inr (w, u) => !indicatorValue x w u

noncomputable def gateValue (x : Fin (numVars t G) → Bool) (i : Fin t) (j : Fin N) (k : ℕ) :
    Bool :=
  ((inputs G i j).take k).all (inputValue x)

noncomputable def newValue (x : Fin (numVars t G) → Bool) : NewVar t G → Bool
  | .inl (w, .inl u) => indicatorValue x w u
  | .inl (w, .inr (.inl b)) => pairValue x w b
  | .inl (w, .inr (.inr ℓ)) =>
    gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length && bit x (sumSiteLit w ℓ)
  | .inr ⟨ij, k⟩ => gateValue x ij.1 ij.2 k.val

noncomputable def sumSiteSupport (w : SumSite t G) : Finset (Fin (numVars t G)) :=
  {(pLit w).1, (aLit w).1, (bLit w).1}

noncomputable def gateSupport (G : CycleUnion N) (i : Fin t) (j : Fin N) :
    Finset (Fin (numVars t G)) :=
  (representatives G i.castSucc).toFinset ∪ (sumSitesOf G i j).toFinset.biUnion sumSiteSupport

noncomputable def support : NewVar t G → Finset (Fin (numVars t G))
  | .inl (w, .inl _) => sumSiteSupport w
  | .inl (w, .inr (.inl _)) => sumSiteSupport w
  | .inl (w, .inr (.inr _)) => gateSupport G w.1.1 w.1.2.1
  | .inr ⟨ij, _⟩ => gateSupport G ij.1 ij.2

end B0094
