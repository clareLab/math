module

public import B0053.Encoding.Base.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0053

variable {t N : ℕ}

theorem length_flatMap_le {α β : Type*} (L : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ L, (f x).length ≤ b) : (L.flatMap f).length ≤ L.length * b := by
  rw [List.length_flatMap]
  simpa using List.sum_le_length_nsmul (L.map fun x => (f x).length) b (by simpa using h)

theorem length_flatMap_finRange_le {β : Type*} (m : ℕ) (f : Fin m → List β) (b : ℕ)
    (h : ∀ x, (f x).length ≤ b) : ((List.finRange m).flatMap f).length ≤ m * b := by
  simpa using length_flatMap_le (List.finRange m) f b fun x _ => h x

theorem card_incident_le (G : CycleUnion N) (v : Fin N) : (incident G v).card ≤ 4 := by
  have hv := v.isLt
  have h1 := ((finRotate N).symm v).isLt
  have h2 := (G.perm.symm v).isLt
  have hsub : incident G v ⊆ {⟨v.val, by omega⟩, ⟨v.val + N, by omega⟩,
      ⟨((finRotate N).symm v).val, by omega⟩, ⟨(G.perm.symm v).val + N, by omega⟩} := by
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
        have : e.val - N = (G.perm.symm v).val := by rw [← h']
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

theorem length_chain_le (τ : Table t N) (tag : Option (FlowVar t N × ℕ))
    (p : BaseVar t N × Bool) (l : List (FlowVar t N → ℕ)) :
    (chain τ tag p l).length ≤ l.length + 1 := by
  induction l generalizing p with
  | nil => simp [chain]
  | cons ρ l ih =>
    match l, ih with
    | [], _ => simp [chain]
    | [σ], _ => simp [chain]
    | σ :: σ' :: l, ih =>
      have := ih (.node τ tag (σ :: σ' :: l), true)
      simp only [List.length_cons] at this
      simp only [chain, List.length_cons]
      omega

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

theorem card_baseDep_le (G : CycleUnion N) (x : BaseVar t N) : (baseDep G x).card ≤ 6 := by
  cases x with
  | flag i v => simp [baseDep]
  | value i j e c => simp [baseDep]
  | select τ ρ => exact card_tableScope_le G τ
  | node τ tag l => exact card_tableScope_le G τ

theorem rowCode_congr (G : CycleUnion N) (τ : Table t N) (a b : FlowAssignment t N)
    (h : ∀ y ∈ tableScope G τ, a y = b y) : rowCode G τ a = rowCode G τ b := by
  funext y
  unfold rowCode
  split_ifs with hy
  · rw [h y hy]
  · rfl

theorem baseValue_congr (G : CycleUnion N) (a b : FlowAssignment t N) (x : BaseVar t N)
    (h : ∀ y ∈ baseDep G x, a y = b y) : baseValue G a x = baseValue G b x := by
  cases x with
  | flag i v =>
    simp only [baseValue, flagValue]
    exact h _ (by simp [baseDep])
  | value i j e c =>
    simp only [baseValue]
    rw [h _ (by simp [baseDep])]
  | select τ ρ =>
    simp only [baseValue]
    rw [rowCode_congr G τ a b h]
  | node τ tag l =>
    simp only [baseValue]
    rw [rowCode_congr G τ a b h]

theorem neg_true {α : Type} (val : α → Bool) (l : α × Bool) :
    val (neg l).1 = (neg l).2 ↔ ¬ val l.1 = l.2 := by
  obtain ⟨x, s⟩ := l
  simp only [neg]
  cases val x <;> cases s <;> simp

theorem sum_sat {α : Type} (val : α → Bool) (p a b : α × Bool)
    (h1 : val p.1 = p.2 ↔ val a.1 = a.2 ∨ val b.1 = b.2)
    (h2 : ¬ (val a.1 = a.2 ∧ val b.1 = b.2)) :
    ∀ cl ∈ (Constraint.sum p a b).clauses, ∃ l ∈ cl, val l.1 = l.2 := by
  intro cl hcl
  simp only [Constraint.clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · by_cases hA : val a.1 = a.2
    · exact ⟨p, by simp, h1.2 (Or.inl hA)⟩
    · exact ⟨neg a, by simp, (neg_true val a).2 hA⟩
  · by_cases hB : val b.1 = b.2
    · exact ⟨p, by simp, h1.2 (Or.inr hB)⟩
    · exact ⟨neg b, by simp, (neg_true val b).2 hB⟩
  · by_cases hA : val a.1 = a.2
    · exact ⟨neg b, by simp, (neg_true val b).2 fun hB => h2 ⟨hA, hB⟩⟩
    · exact ⟨neg a, by simp, (neg_true val a).2 hA⟩
  · by_cases hA : val a.1 = a.2
    · exact ⟨a, by simp, hA⟩
    · by_cases hB : val b.1 = b.2
      · exact ⟨b, by simp, hB⟩
      · refine ⟨neg p, by simp, (neg_true val p).2 fun hP => ?_⟩
        rcases h1.1 hP with h | h
        · exact hA h
        · exact hB h

theorem equal_sat {α : Type} (val : α → Bool) (p a : α × Bool)
    (h : val p.1 = p.2 ↔ val a.1 = a.2) :
    ∀ cl ∈ (Constraint.equal p a).clauses, ∃ l ∈ cl, val l.1 = l.2 := by
  intro cl hcl
  simp only [Constraint.clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · by_cases hA : val a.1 = a.2
    · exact ⟨p, by simp, h.2 hA⟩
    · exact ⟨neg a, by simp, (neg_true val a).2 hA⟩
  · by_cases hA : val a.1 = a.2
    · exact ⟨a, by simp, hA⟩
    · exact ⟨neg p, by simp, (neg_true val p).2 fun hP => hA (h.1 hP)⟩

theorem sum_dep {α β : Type} (d : α → β) (s : β) (p a b : α × Bool) (ha : d a.1 = s)
    (hb : d b.1 = s) : ∀ cl ∈ (Constraint.sum p a b).clauses, ∃ q ∈ cl, d q.1 = s := by
  intro cl hcl
  simp only [Constraint.clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl
  · exact ⟨neg a, by simp, ha⟩
  · exact ⟨neg b, by simp, hb⟩
  · exact ⟨neg a, by simp, ha⟩
  · exact ⟨a, by simp, ha⟩

theorem equal_dep {α β : Type} (d : α → β) (s : β) (p a : α × Bool) (ha : d a.1 = s) :
    ∀ cl ∈ (Constraint.equal p a).clauses, ∃ q ∈ cl, d q.1 = s := by
  intro cl hcl
  simp only [Constraint.clauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact ⟨neg a, by simp, ha⟩
  · exact ⟨a, by simp, ha⟩

theorem chain_sat (G : CycleUnion N) (a : FlowAssignment t N) (τ : Table t N)
    (tag : Option (FlowVar t N × ℕ)) (p : BaseVar t N × Bool) (l : List (FlowVar t N → ℕ))
    (hl : l.Nodup) (hp : baseValue G a p.1 = p.2 ↔ rowCode G τ a ∈ l) :
    ∀ C ∈ chain τ tag p l, ∀ cl ∈ C.clauses, ∃ q ∈ cl, baseValue G a q.1 = q.2 := by
  induction l generalizing p with
  | nil =>
    intro C hC cl hcl
    simp only [chain, List.mem_singleton] at hC
    subst hC
    simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    refine ⟨neg p, by simp, (neg_true _ p).2 fun h => ?_⟩
    simpa using hp.1 h
  | cons ρ l ih =>
    match l, ih, hl, hp with
    | [], _, _, hp =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      apply equal_sat
      rw [hp]
      simp [baseValue]
    | [σ], _, hl, hp =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      have hne : ρ ≠ σ := by simpa using hl
      apply sum_sat
      · rw [hp]
        simp [baseValue]
      · simp only [baseValue, decide_eq_true_eq]
        rintro ⟨h1, h2⟩
        exact hne (h1.symm.trans h2)
    | σ :: σ' :: l, ih, hl, hp =>
      intro C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · have hρ : ρ ∉ σ :: σ' :: l := (List.nodup_cons.1 hl).1
        apply sum_sat
        · rw [hp]
          simp [baseValue]
        · simp only [baseValue, decide_eq_true_eq]
          rintro ⟨h1, h2⟩
          exact hρ (h1 ▸ h2)
      · exact ih (.node τ tag (σ :: σ' :: l), true) (List.nodup_cons.1 hl).2
          (by simp [baseValue]) C hC

theorem chain_dep (G : CycleUnion N) (τ : Table t N) (tag : Option (FlowVar t N × ℕ))
    (p : BaseVar t N × Bool) (l : List (FlowVar t N → ℕ))
    (hp : l = [] → baseDep G p.1 = tableScope G τ) :
    ∀ C ∈ chain τ tag p l, ∀ cl ∈ C.clauses, ∃ q ∈ cl, baseDep G q.1 = tableScope G τ := by
  induction l generalizing p with
  | nil =>
    intro C hC cl hcl
    simp only [chain, List.mem_singleton] at hC
    subst hC
    simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact ⟨neg p, by simp, hp rfl⟩
  | cons ρ l ih =>
    match l, ih with
    | [], _ =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      exact equal_dep (baseDep G) _ _ _ rfl
    | [σ], _ =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      exact sum_dep (baseDep G) _ _ _ _ rfl rfl
    | σ :: σ' :: l, ih =>
      intro C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact sum_dep (baseDep G) _ _ _ _ rfl rfl
      · exact ih _ (fun h => absurd h (List.cons_ne_nil _ _)) C hC

theorem valueLit_true (G : CycleUnion N) (a : FlowAssignment t N) (x : FlowVar t N) (c : ℕ)
    (hc : c < domainSize x) :
    baseValue G a (valueLit x c).1 = (valueLit x c).2 ↔ code x (a x) = c := by
  cases x with
  | flag i v =>
    simp only [domainSize] at hc
    simp only [valueLit, baseValue, flagValue, code]
    have key : ∀ b : Bool, ∀ c < 2, (b = decide (c = 1) ↔ b.toNat = c) := by decide
    exact key _ c hc
  | edge i j e => simp [valueLit, baseValue]

theorem exists_code (x : FlowVar t N) (c : ℕ) (hc : c < domainSize x) :
    ∃ w : Value x, code x w = c := by
  cases x with
  | flag i v =>
    simp only [domainSize] at hc
    refine ⟨(decide (c = 1) : Bool), ?_⟩
    simp only [code]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> rfl
  | edge i j e =>
    simp only [domainSize] at hc
    refine ⟨((c : ℕ) : ZMod (modulus i.val)), ?_⟩
    simp only [code]
    exact ZMod.val_cast_of_lt hc

def constantAssignment (b : Bool) : FlowAssignment t N
  | .flag _ _ => b
  | .edge i _ _ => (0 : ZMod (modulus i.val))

theorem divergence_constant (G : CycleUnion N) (b : Bool) (i : Fin t) (j v : Fin N) :
    divergence G (flow (constantAssignment b) i j) v = 0 := by
  simp [divergence, flow, constantAssignment]

theorem exists_row (G : CycleUnion N) (τ : Table t N) (x : FlowVar t N)
    (hx : x ∈ tableScope G τ) (c : ℕ) (hc : c < domainSize x) :
    ∃ ρ ∈ rows G τ, ρ x = c := by
  classical
  obtain ⟨i, j, v⟩ := τ
  by_cases hg : x = .flag i.castSucc v ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hg
    refine ⟨rowCode G (i, j, v) (constantAssignment true), ?_, ?_⟩
    · simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨_, ?_, rfl⟩
      intro _
      rw [divergence_constant]
      simp [flagValue, constantAssignment]
    · simp [rowCode, hx, code, constantAssignment]
  · obtain ⟨w, hw⟩ := exists_code x c hc
    refine ⟨rowCode G (i, j, v) (Function.update (constantAssignment false) x w), ?_, ?_⟩
    · simp only [rows, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨_, ?_, rfl⟩
      intro hflag
      exfalso
      by_cases hxg : x = .flag i.castSucc v
      · subst hxg
        have hc0 : c = 0 := by
          simp only [domainSize] at hc
          have : c ≠ 1 := fun h => hg ⟨rfl, h⟩
          omega
        subst hc0
        simp only [flagValue, Function.update_self] at hflag
        simp [code, hflag] at hw
      · simp [flagValue, Function.update_of_ne (Ne.symm hxg), constantAssignment] at hflag
    · simp [rowCode, hx, Function.update_self, hw]

theorem table_clause_dep (G : CycleUnion N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, ∀ cl ∈ C.clauses, ∃ q ∈ cl,
      baseDep G q.1 = tableScope G τ := by
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, hx, c, hc, hC⟩
  · intro cl hcl
    simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact ⟨_, List.mem_singleton_self _, rfl⟩
  · exact chain_dep G τ none _ _ (fun _ => rfl) C hC
  · refine chain_dep G τ _ _ _ (fun hnil => ?_) C hC
    exfalso
    rw [Finset.mem_toList] at hx
    rw [List.mem_range] at hc
    obtain ⟨ρ, hρ, hρx⟩ := exists_row G τ x hx c hc
    have : ρ ∈ (rowList G τ).filter (fun ρ => ρ x = c) := by
      simp [rowList, hρ, hρx]
    rw [hnil] at this
    simp at this

theorem table_sat (G : CycleUnion N) (τ : Table t N) (a : FlowAssignment t N)
    (h : TableHolds G τ a) :
    ∀ C ∈ tableConstraints G τ, ∀ cl ∈ C.clauses, ∃ q ∈ cl, baseValue G a q.1 = q.2 := by
  have hrow : rowCode G τ a ∈ rowList G τ := by
    simp only [rowList, Finset.mem_toList, rows, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨a, h, rfl⟩
  have hnd : (rowList G τ).Nodup := Finset.nodup_toList _
  intro C hC
  simp only [tableConstraints, List.mem_cons, List.mem_append, List.mem_flatMap] at hC
  rcases hC with rfl | hC | ⟨x, hx, c, hc, hC⟩
  · intro cl hcl
    simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact ⟨_, List.mem_singleton_self _, by simpa [baseValue] using hrow⟩
  · exact chain_sat G a τ none _ _ hnd (by simp [baseValue]) C hC
  · rw [Finset.mem_toList] at hx
    rw [List.mem_range] at hc
    refine chain_sat G a τ _ _ _ (hnd.filter _) ?_ C hC
    rw [valueLit_true G a x c hc]
    simp only [List.mem_filter, hrow, true_and, decide_eq_true_eq]
    simp [rowCode, hx]

theorem edge_sat (G : CycleUnion N) (a : FlowAssignment t N) (i : Fin t) (j : Fin N)
    (e : Fin (2 * N)) :
    ∀ C ∈ edgeConstraints i j e, ∀ cl ∈ C.clauses, ∃ q ∈ cl, baseValue G a q.1 = q.2 := by
  intro C hC cl hcl
  simp only [edgeConstraints, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range] at hC
  rcases hC with rfl | ⟨c, hc, c', hc', rfl⟩
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    refine ⟨(.value i j e (code (.edge i j e) (a (.edge i j e))), true), ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range]
      exact ⟨_, code_lt _ _, rfl⟩
    · simp [baseValue]
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    by_cases hv : code (FlowVar.edge i j e) (a (.edge i j e)) = c'
    · refine ⟨(.value i j e c, false), by simp, ?_⟩
      simp only [baseValue, decide_eq_false_iff_not]
      omega
    · refine ⟨(.value i j e c', false), by simp, ?_⟩
      simp only [baseValue, decide_eq_false_iff_not]
      exact hv

theorem unit_violated (G : CycleUnion N) (a : FlowAssignment t N) (C : Constraint (BaseVar t N))
    (hC : C ∈ unitConstraints t G) (cl : List (BaseVar t N × Bool)) (hcl : cl ∈ C.clauses)
    (hv : ∀ q ∈ cl, baseValue G a q.1 ≠ q.2) : ¬ UnitsHold G a := by
  intro hU
  simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hC
  rcases hC with ⟨v, rfl⟩ | rfl
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact hv _ (List.mem_singleton_self _) (by simpa [baseValue] using hU.1 v)
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact hv _ (List.mem_singleton_self _) (by simpa [baseValue] using hU.2)

theorem base_violated (G : CycleUnion N) (a : FlowAssignment t N) (cl : List (BaseVar t N × Bool))
    (hcl : cl ∈ baseClauses t G) (hv : ∀ q ∈ cl, baseValue G a q.1 ≠ q.2) :
    ¬ UnitsHold G a ∨
      ∃ τ, ¬ TableHolds G τ a ∧ ∃ q ∈ cl, baseDep G q.1 = tableScope G τ := by
  simp only [baseClauses, List.mem_flatMap] at hcl
  obtain ⟨C, hC, hcl⟩ := hcl
  have hsat : ¬ ∃ q ∈ cl, baseValue G a q.1 = q.2 := fun ⟨q, hq, h⟩ => hv q hq h
  simp only [baseConstraints, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and] at hC
  rcases hC with (hC | ⟨i, j, e, hC⟩) | ⟨i, j, v, hC⟩
  · exact Or.inl (unit_violated G a C hC cl hcl hv)
  · exact absurd (edge_sat G a i j e C hC cl hcl) hsat
  · exact Or.inr ⟨(i, j, v), fun h => hsat (table_sat G _ a h C hC cl hcl),
      table_clause_dep G _ C hC cl hcl⟩

theorem mem_rows {G : CycleUnion N} {τ : Table t N} {σ : FlowVar t N → ℕ} :
    σ ∈ rows G τ ↔ ∃ a, TableHolds G τ a ∧ rowCode G τ a = σ := by
  classical
  unfold rows
  simp

theorem row_lt {G : CycleUnion N} {τ : Table t N} {σ : FlowVar t N → ℕ} (hσ : σ ∈ rows G τ)
    {x : FlowVar t N} (hx : x ∈ tableScope G τ) : σ x < domainSize x := by
  obtain ⟨a, -, rfl⟩ := mem_rows.1 hσ
  simp only [rowCode, ite_eq_left hx]
  exact code_lt x (a x)

end B0053
