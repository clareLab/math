module

public import B0010.Encoding.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0010

namespace Encoding

open B0010.Statements

variable {t N : ℕ}

theorem sum_map_le_mul {α : Type*} (L : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ L, f x ≤ b) : (L.map f).sum ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mul_le_sum_map {α : Type*} (L : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ L, b ≤ f x) : L.length * b ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx := h x (by simp)
    have hL := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem length_flatMap_le {α β : Type*} (L : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ L, (f x).length ≤ b) : (L.flatMap f).length ≤ L.length * b := by
  rw [List.length_flatMap]
  exact sum_map_le_mul L _ b h

theorem le_length_flatMap {α β : Type*} (L : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ L, b ≤ (f x).length) : L.length * b ≤ (L.flatMap f).length := by
  rw [List.length_flatMap]
  exact mul_le_sum_map L _ b h

theorem length_flatMap_finRange_le {β : Type*} (m : ℕ) (f : Fin m → List β) (b : ℕ)
    (h : ∀ x, (f x).length ≤ b) : ((List.finRange m).flatMap f).length ≤ m * b := by
  simpa using length_flatMap_le (List.finRange m) f b fun x _ => h x

theorem le_length_flatMap_finRange {β : Type*} (m : ℕ) (f : Fin m → List β) (b : ℕ)
    (h : ∀ x, b ≤ (f x).length) : m * b ≤ ((List.finRange m).flatMap f).length := by
  simpa using le_length_flatMap (List.finRange m) f b fun x _ => h x

theorem countP_eq_sum_map {α : Type*} (L : List α) (p : α → Bool) :
    L.countP p = (L.map fun x => if p x then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem card_incident_le (G : CycleUnion N) (v : Fin N) : (incident G v).card ≤ 4 := by
  have hv := v.isLt
  have h1 := ((finRotate N).symm v).isLt
  have h2 := (G.next₂.symm v).isLt
  have hsub : incident G v ⊆ {⟨v.val, by omega⟩, ⟨v.val + N, by omega⟩,
      ⟨((finRotate N).symm v).val, by omega⟩, ⟨(G.next₂.symm v).val + N, by omega⟩} := by
    intro e he
    simp only [incident, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    rcases he with he | he
    · unfold edgeSrc at he
      split_ifs at he with h
      · have : e.val = v.val := by rw [← he]
        omega
      · have : e.val - N = v.val := by rw [← he]
        omega
    · unfold edgeDst edgeSrc at he
      split_ifs at he with h
      · have h' := (Equiv.eq_symm_apply _).2 he
        have : e.val = ((finRotate N).symm v).val := by rw [← h']
        omega
      · have h' := (Equiv.eq_symm_apply _).2 he
        have : e.val - N = (G.next₂.symm v).val := by rw [← h']
        omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_four

theorem card_tableScope_le (G : CycleUnion N) (τ : Table t N) : (tableScope G τ).card ≤ 6 := by
  unfold tableScope
  have h1 := Finset.card_union_le ((incident G τ.2.2).image (FlowVar.edge τ.1 τ.2.1))
    (if τ.2.2 = root G then ({FlowVar.flag τ.1.succ τ.2.1} : Finset (FlowVar t N)) else ∅)
  have h2 : ((incident G τ.2.2).image (FlowVar.edge τ.1 τ.2.1)).card ≤ 4 :=
    Finset.card_image_le.trans (card_incident_le G τ.2.2)
  have h3 : (if τ.2.2 = root G then ({FlowVar.flag τ.1.succ τ.2.1} : Finset (FlowVar t N))
      else ∅).card ≤ 1 := by
    split_ifs <;> simp
  have h4 := Finset.card_insert_le (FlowVar.flag τ.1.castSucc τ.2.2)
    ((incident G τ.2.2).image (FlowVar.edge τ.1 τ.2.1) ∪
      if τ.2.2 = root G then {FlowVar.flag τ.1.succ τ.2.1} else ∅)
  omega

theorem domainSize_le (x : FlowVar t N) : domainSize x ≤ 3 := by
  cases x with
  | flag i v => simp [domainSize]
  | edge i j e =>
    simp only [domainSize, modulus]
    split_ifs <;> omega

theorem code_lt (x : FlowVar t N) (w : Value x) : code x w < domainSize x := by
  cases x with
  | flag i v => exact Bool.toNat_lt w
  | edge i j e => exact ZMod.val_lt (n := modulus i.val) w

theorem rowCode_lt (G : CycleUnion N) (τ : Table t N) (a : FlowAssignment t N)
    (x : FlowVar t N) : rowCode G τ a x < 3 := by
  unfold rowCode
  split_ifs
  · exact lt_of_lt_of_le (code_lt x (a x)) (domainSize_le x)
  · omega

theorem card_rows_le (G : CycleUnion N) (τ : Table t N) : (rows G τ).card ≤ 729 := by
  classical
  let f : (FlowVar t N → ℕ) → ({x // x ∈ tableScope G τ} → Fin 3) :=
    fun ρ x => ⟨min (ρ x.1) 2, by omega⟩
  have hinj : Set.InjOn f (rows G τ) := by
    intro ρ hρ σ hσ h
    simp only [rows, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hρ hσ
    obtain ⟨a, -, rfl⟩ := hρ
    obtain ⟨b, -, rfl⟩ := hσ
    funext x
    by_cases hx : x ∈ tableScope G τ
    · have := congrArg (fun g => (g ⟨x, hx⟩).val) h
      simp only [f] at this
      have h1 := rowCode_lt G τ a x
      have h2 := rowCode_lt G τ b x
      omega
    · simp [rowCode, hx]
  calc (rows G τ).card
      ≤ (Finset.univ : Finset ({x // x ∈ tableScope G τ} → Fin 3)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = 3 ^ (tableScope G τ).card := by
        simp
    _ ≤ 3 ^ 6 := Nat.pow_le_pow_right (by norm_num) (card_tableScope_le G τ)
    _ = 729 := by norm_num

theorem length_chain_le (τ : Table t N) (tree : Option (FlowVar t N × ℕ))
    (p : Core t N × Bool) (l : List (FlowVar t N → ℕ)) :
    (chain τ tree p l).length ≤ l.length + 1 := by
  induction l generalizing p with
  | nil => simp [chain]
  | cons ρ l ih =>
    match l, ih with
    | [], _ => simp [chain]
    | [σ], _ => simp [chain]
    | σ :: σ' :: l, ih =>
      have := ih (.node τ tree (σ :: σ' :: l), true)
      simp only [List.length_cons] at this
      simp only [chain, List.length_cons]
      omega

theorem chain_sized (τ : Table t N) (tree : Option (FlowVar t N × ℕ))
    (p : Core t N × Bool) (l : List (FlowVar t N → ℕ)) :
    ∀ C ∈ chain τ tree p l, ∀ cl ∈ C.clauses, 1 ≤ cl.length ∧ cl.length ≤ 3 := by
  induction l generalizing p with
  | nil => simp [chain, Constraint.clauses]
  | cons ρ l ih =>
    match l, ih with
    | [], _ => simp [chain, Constraint.clauses]
    | [σ], _ => simp [chain, Constraint.clauses]
    | σ :: σ' :: l, ih =>
      intro C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · simp [Constraint.clauses]
      · exact ih _ C hC

theorem table_sized (G : CycleUnion N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, ∀ cl ∈ C.clauses, 1 ≤ cl.length ∧ cl.length ≤ 3 := by
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, -, c, -, hC⟩
  · simp [Constraint.clauses]
  · exact chain_sized τ none _ _ C hC
  · exact chain_sized τ _ _ _ C hC

theorem coreClauses_sized (t : ℕ) (G : CycleUnion N) :
    ∀ cl ∈ coreClauses t G, 1 ≤ cl.length ∧ cl.length ≤ 3 := by
  intro cl hcl
  simp only [coreClauses, List.mem_flatMap] at hcl
  obtain ⟨C, hC, hcl⟩ := hcl
  simp only [coreConstraints, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and] at hC
  rcases hC with (hC | ⟨i, j, e, hC⟩) | ⟨i, j, v, hC⟩
  · simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hC
    rcases hC with ⟨v, rfl⟩ | rfl
    · simp only [Constraint.clauses, List.mem_singleton] at hcl
      subst hcl
      simp
    · simp only [Constraint.clauses, List.mem_singleton] at hcl
      subst hcl
      simp
  · simp only [edgeConstraints, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range] at hC
    rcases hC with rfl | ⟨c, -, c', -, rfl⟩
    · simp only [Constraint.clauses, List.mem_singleton] at hcl
      subst hcl
      simp only [List.length_map, List.length_range, modulus]
      split_ifs <;> omega
    · simp only [Constraint.clauses, List.mem_singleton] at hcl
      subst hcl
      simp
  · exact table_sized G _ C hC cl hcl

theorem length_clauses {α : Type} (C : Constraint α) :
    1 ≤ C.clauses.length ∧ C.clauses.length ≤ 4 := by
  cases C <;> simp [Constraint.clauses]

theorem length_padClause (k : ℕ) (cl : List (Core t N × Bool)) (h1 : 1 ≤ cl.length)
    (h3 : cl.length ≤ 3) : 1 ≤ (padClause k cl).length ∧ (padClause k cl).length ≤ 4 := by
  match cl, h1, h3 with
  | [_], _, _ => simp [padClause]
  | [_, _], _, _ => simp [padClause]
  | [_, _, _], _, _ => simp [padClause]
  | [], h1, _ => simp at h1
  | _ :: _ :: _ :: _ :: _, _, h3 =>
    simp at h3
    omega

theorem clauseCount_bounds (t : ℕ) (G : CycleUnion N) :
    (coreClauses t G).length ≤ clauseCount t G ∧
      clauseCount t G ≤ 4 * (coreClauses t G).length := by
  have hmem : ∀ q ∈ (coreClauses t G).zipIdx,
      1 ≤ (padClause q.2 q.1).length ∧ (padClause q.2 q.1).length ≤ 4 := by
    intro q hq
    have := coreClauses_sized t G q.1 (List.fst_mem_of_mem_zipIdx hq)
    exact length_padClause q.2 q.1 this.1 this.2
  unfold clauseCount paddedClauses
  have h1 := le_length_flatMap _ (fun q => padClause q.2 q.1) 1 (fun q hq => (hmem q hq).1)
  have h2 := length_flatMap_le _ (fun q => padClause q.2 q.1) 4 (fun q hq => (hmem q hq).2)
  simp only [List.length_zipIdx] at h1 h2
  constructor <;> omega

theorem coreClauses_bounds (t : ℕ) (G : CycleUnion N) :
    (coreConstraints t G).length ≤ (coreClauses t G).length ∧
      (coreClauses t G).length ≤ 4 * (coreConstraints t G).length := by
  unfold coreClauses
  have h1 := le_length_flatMap (coreConstraints t G) Constraint.clauses 1
    (fun C _ => (length_clauses C).1)
  have h2 := length_flatMap_le (coreConstraints t G) Constraint.clauses 4
    (fun C _ => (length_clauses C).2)
  constructor <;> omega

theorem length_edgeConstraints (i : Fin t) (j : Fin N) (e : Fin (2 * N)) :
    1 ≤ (edgeConstraints i j e).length ∧ (edgeConstraints i j e).length ≤ 4 := by
  unfold edgeConstraints modulus
  split_ifs <;> simp [List.range_succ]

theorem length_tableConstraints_le (G : CycleUnion N) (τ : Table t N) :
    (tableConstraints G τ).length ≤ 16384 := by
  have hR : (rowList G τ).length ≤ 729 := by
    simp only [rowList, Finset.length_toList]
    exact card_rows_le G τ
  have h1 := length_chain_le τ none (.node τ none (rowList G τ), true) (rowList G τ)
  have h2 : ((tableScope G τ).toList.flatMap fun x =>
        (List.range (domainSize x)).flatMap fun c =>
          chain τ (some (x, c)) (valueLit x c) ((rowList G τ).filter fun ρ => ρ x = c)).length ≤
      (tableScope G τ).toList.length * (3 * 730) := by
    apply length_flatMap_le
    intro x _
    refine (length_flatMap_le _ _ 730 fun c _ => ?_).trans ?_
    · refine (length_chain_le _ _ _ _).trans ?_
      have := List.length_filter_le (fun ρ : FlowVar t N → ℕ => decide (ρ x = c)) (rowList G τ)
      omega
    · simp only [List.length_range]
      exact Nat.mul_le_mul_right _ (domainSize_le x)
  have h3 : (tableScope G τ).toList.length ≤ 6 := by
    simp only [Finset.length_toList]
    exact card_tableScope_le G τ
  unfold tableConstraints
  simp only [List.length_cons, List.length_append]
  have h4 : (tableScope G τ).toList.length * (3 * 730) ≤ 6 * (3 * 730) :=
    Nat.mul_le_mul_right _ h3
  omega

theorem coreConstraints_bounds (t : ℕ) (G : CycleUnion N) :
    t * (N * (2 * N * 1)) ≤ (coreConstraints t G).length ∧
      (coreConstraints t G).length ≤
        (N + 1) + t * (N * (2 * N * 4)) + t * (N * (N * 16384)) := by
  unfold coreConstraints
  have hu : (unitConstraints t G).length = N + 1 := by simp [unitConstraints]
  have he1 := le_length_flatMap_finRange t _ _ fun i =>
    le_length_flatMap_finRange N _ _ fun j =>
      le_length_flatMap_finRange (2 * N) (fun e => edgeConstraints i j e) 1 fun e =>
        (length_edgeConstraints i j e).1
  have he2 := length_flatMap_finRange_le t _ _ fun i =>
    length_flatMap_finRange_le N _ _ fun j =>
      length_flatMap_finRange_le (2 * N) (fun e => edgeConstraints i j e) 4 fun e =>
        (length_edgeConstraints i j e).2
  have ht := length_flatMap_finRange_le t _ _ fun i =>
    length_flatMap_finRange_le N _ _ fun j =>
      length_flatMap_finRange_le N (fun v => tableConstraints G (i, j, v)) 16384 fun v =>
        length_tableConstraints_le G (i, j, v)
  simp only [List.length_append]
  constructor <;> omega

def sizeConstant : ℕ := 2 ^ 22

theorem linkClauses_length_le (t : ℕ) (G : CycleUnion N) :
    (linkClauses t G).length ≤ numVars t G * 2 := by
  unfold linkClauses
  apply length_flatMap_finRange_le
  intro x
  split <;> simp

theorem length_formula (t : ℕ) (G : CycleUnion N) :
    clauseCount t G ≤ (formula t G).length ∧ (formula t G).length ≤ 7 * clauseCount t G := by
  have h := linkClauses_length_le t G
  have hn : numVars t G = clauseCount t G * 3 := rfl
  have hm : (mainClauses t G).length = clauseCount t G := by simp [mainClauses]
  rw [formula, List.length_append, hm]
  constructor <;> omega

theorem clauseCount_tN (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    t * N ^ 2 ≤ clauseCount t G ∧ clauseCount t G ≤ 2 ^ 19 * (t * N ^ 2) := by
  have hN : 1 ≤ N := G.pos
  obtain ⟨a1, a2⟩ := coreConstraints_bounds t G
  obtain ⟨b1, b2⟩ := coreClauses_bounds t G
  obtain ⟨c1, c2⟩ := clauseCount_bounds t G
  have e1 : t * (N * (2 * N * 1)) = 2 * (t * N ^ 2) := by ring
  have e2 : t * (N * (2 * N * 4)) = 8 * (t * N ^ 2) := by ring
  have e3 : t * (N * (N * 16384)) = 16384 * (t * N ^ 2) := by ring
  have hX : 1 ≤ t * N ^ 2 := Nat.mul_pos ht (pow_pos hN 2)
  have hNX : N ≤ t * N ^ 2 :=
    (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_left _ ht)
  rw [e1] at a1
  rw [e2, e3] at a2
  constructor <;> omega

theorem card_vars_bounds (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    t * N ^ 2 ≤ sizeConstant * numVars t G ∧ numVars t G ≤ sizeConstant * (t * N ^ 2) := by
  obtain ⟨h1, h2⟩ := clauseCount_tN t G ht
  simp only [numVars, sizeConstant]
  constructor <;> omega

theorem card_clauses_bounds (t : ℕ) (G : CycleUnion N) (ht : 1 ≤ t) :
    t * N ^ 2 ≤ sizeConstant * (formula t G).length ∧
      (formula t G).length ≤ sizeConstant * (t * N ^ 2) := by
  obtain ⟨h1, h2⟩ := clauseCount_tN t G ht
  obtain ⟨h3, h4⟩ := length_formula t G
  simp only [sizeConstant]
  constructor <;> omega

theorem width_le_three (t : ℕ) (G : CycleUnion N) : WidthAtMost (formula t G) 3 := by
  intro c hc
  simp only [formula, List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [mainClauses, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    simp
  · simp only [linkClauses, List.mem_flatMap] at hc
    obtain ⟨x, -, hx⟩ := hc
    split at hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp
    · simp at hx

theorem role_slot (t : ℕ) (G : CycleUnion N) (c : Fin (clauseCount t G)) (q : Fin 3) :
    role t G (slot t G c q) = (literalAt t G c q).1 := by
  simp [role, slot]

theorem nextSlot_spec (t : ℕ) (G : CycleUnion N) (x y : Fin (numVars t G)) :
    nextSlot t G x = some y ↔
      x < y ∧ role t G y = role t G x ∧ ∀ z, x < z → z < y → role t G z ≠ role t G x := by
  classical
  unfold nextSlot
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, i, hi, hy, h3⟩
    have hp' := of_decide_eq_true hp
    have hiy : i = y.val := by rw [← hy]; simp
    refine ⟨hp'.1, hp'.2, fun z hz1 hz2 hz3 => ?_⟩
    have hzi : z.val < i := by rw [hiy]; exact hz2
    have := h3 z.val hzi
    have hzv : (List.finRange (numVars t G))[z.val]'(by simp) = z := by simp
    rw [hzv] at this
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at this
    exact this hz1 hz3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by simp [h1, h2], y.val, by simp, by simp, fun j hj => ?_⟩
    have hj' : j < numVars t G := by omega
    have hzv : (List.finRange (numVars t G))[j]'(by simp; omega) = ⟨j, hj'⟩ := by simp
    rw [hzv]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and]
    intro hx hr
    exact h3 ⟨j, hj'⟩ hx (by simp [Fin.lt_def]; exact hj) hr

theorem nextSlot_unique (t : ℕ) (G : CycleUnion N) {x y y' : Fin (numVars t G)}
    (h : nextSlot t G y = some x) (h' : nextSlot t G y' = some x) : y = y' := by
  rw [nextSlot_spec] at h h'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases lt_trichotomy y y' with hl | rfl | hl
  · exact absurd (h2'.symm.trans h2) (h3 y' hl h1')
  · rfl
  · exact absurd (h2.symm.trans h2') (h3' y hl h1)

theorem occurrences_append {n : ℕ} (F F' : CNF n) (x : Fin n) :
    occurrences (F ++ F') x = occurrences F x + occurrences F' x := by
  simp [occurrences]

theorem occurrences_flatMap {n : ℕ} {α : Type*} (L : List α) (f : α → CNF n) (x : Fin n) :
    occurrences (L.flatMap f) x = (L.map fun y => occurrences (f y) x).sum := by
  induction L with
  | nil => simp [occurrences]
  | cons y L ih => simp [occurrences_append, ih]

theorem occurrences_main (t : ℕ) (G : CycleUnion N) (x : Fin (numVars t G)) :
    occurrences (mainClauses t G) x = 1 := by
  classical
  have h : occurrences (mainClauses t G) x =
      ∑ c : Fin (clauseCount t G), ∑ q : Fin 3, if slot t G c q = x then 1 else 0 := by
    simp only [occurrences, mainClauses, List.map_map]
    rw [Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, List.countP_map]
    rw [countP_eq_sum_map, Fin.sum_univ_def]
    simp
  rw [h, ← Fintype.sum_prod_type']
  rw [Finset.sum_eq_single_of_mem (occurrence t G x) (Finset.mem_univ _)]
  · simp [slot]
  · intro p _ hp
    have hpx : slot t G p.1 p.2 ≠ x := by
      intro hpx
      apply hp
      rw [← hpx]
      simp [slot]
    simp [hpx]

theorem occurrences_link_le (t : ℕ) (G : CycleUnion N) (x : Fin (numVars t G)) :
    occurrences (linkClauses t G) x ≤ 4 := by
  classical
  have hu : ∑ y : Fin (numVars t G), (if nextSlot t G y = some x then 1 else 0) ≤ 1 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_one]
    exact Finset.card_le_one.2 fun y hy y' hy' =>
      nextSlot_unique t G (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2
  have hs : ∑ y : Fin (numVars t G), (if y = x then 1 else 0) = 1 := by simp
  unfold linkClauses
  rw [occurrences_flatMap, ← Fin.sum_univ_def]
  calc _ ≤ ∑ y : Fin (numVars t G), (2 * (if y = x then 1 else 0) +
          2 * (if nextSlot t G y = some x then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro y _
        split
        · next z hzv =>
          simp only [occurrences, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.countP_cons, List.countP_nil, hzv, Option.some.injEq, decide_eq_true_eq]
          split_ifs <;> omega
        · simp [occurrences]
    _ = 2 * ∑ y : Fin (numVars t G), (if y = x then 1 else 0) +
          2 * ∑ y : Fin (numVars t G), (if nextSlot t G y = some x then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 4 := by omega

theorem occurrences_le_five (t : ℕ) (G : CycleUnion N) : OccurrencesAtMost (formula t G) 5 := by
  intro x
  rw [formula, occurrences_append, occurrences_main]
  have := occurrences_link_le t G x
  omega

theorem link_mem (t : ℕ) (G : CycleUnion N) {x y : Fin (numVars t G)}
    (h : nextSlot t G x = some y) :
    [(x, false), (y, true)] ∈ formula t G ∧ [(y, false), (x, true)] ∈ formula t G := by
  constructor <;>
  · simp only [formula, List.mem_append, linkClauses, List.mem_flatMap, List.mem_finRange,
      true_and]
    right
    refine ⟨x, ?_⟩
    rw [h]
    simp

theorem main_mem (t : ℕ) (G : CycleUnion N) (c : Fin (clauseCount t G)) :
    (List.finRange 3).map (fun q => (slot t G c q, (literalAt t G c q).2)) ∈ formula t G :=
  List.mem_append.2 (Or.inl (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩))

theorem exists_slot (t : ℕ) (G : CycleUnion N) (T : Fin 3 → Padded t N × Bool)
    (hT : T ∈ paddedClauses t G) :
    ∃ c : Fin (clauseCount t G), ∀ q, literalAt t G c q = T q := by
  obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hT
  exact ⟨c, fun q => rfl⟩

end Encoding

end B0010
