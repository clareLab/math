module

public import B0010.Encoding

@[expose] public section

namespace B0010

namespace Encoding

open B0010.Statements

variable {t N : ℕ}

theorem card_coreDep_le (G : TwoCycle N) (x : Core t N) : (coreDep G x).card ≤ 6 := by
  cases x with
  | flag i v => simp [coreDep]
  | value i j e c => simp [coreDep]
  | select τ ρ => exact card_tableScope_le G τ
  | node τ tree l => exact card_tableScope_le G τ

theorem card_dep_le (G : TwoCycle N) (x : Fin (numVars t G)) : (dep G x).card ≤ 6 := by
  unfold dep
  cases role t G x with
  | inl c => exact card_coreDep_le G c
  | inr _ => simp [paddedDep]

theorem rowCode_congr (G : TwoCycle N) (τ : Table t N) (a b : NativeAssignment t N)
    (h : ∀ y ∈ tableScope G τ, a y = b y) : rowCode G τ a = rowCode G τ b := by
  funext y
  unfold rowCode
  split_ifs with hy
  · rw [h y hy]
  · rfl

theorem coreValue_congr (G : TwoCycle N) (a b : NativeAssignment t N) (x : Core t N)
    (h : ∀ y ∈ coreDep G x, a y = b y) : coreValue G a x = coreValue G b x := by
  cases x with
  | flag i v =>
    simp only [coreValue, flagValue]
    exact h _ (by simp [coreDep])
  | value i j e c =>
    simp only [coreValue]
    rw [h _ (by simp [coreDep])]
  | select τ ρ =>
    simp only [coreValue]
    rw [rowCode_congr G τ a b h]
  | node τ tree l =>
    simp only [coreValue]
    rw [rowCode_congr G τ a b h]

theorem lift_congr (G : TwoCycle N) (a b : NativeAssignment t N) (x : Fin (numVars t G))
    (h : ∀ y ∈ dep G x, a y = b y) : lift G a x = lift G b x := by
  unfold lift
  unfold dep at h
  revert h
  cases role t G x with
  | inl c => exact coreValue_congr G a b c
  | inr _ => intro _; rfl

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

theorem chain_sat (G : TwoCycle N) (a : NativeAssignment t N) (τ : Table t N)
    (tree : Option (NativeVar t N × ℕ)) (p : Core t N × Bool) (l : List (NativeVar t N → ℕ))
    (hl : l.Nodup) (hp : coreValue G a p.1 = p.2 ↔ rowCode G τ a ∈ l) :
    ∀ C ∈ chain τ tree p l, ∀ cl ∈ C.clauses, ∃ q ∈ cl, coreValue G a q.1 = q.2 := by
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
      simp [coreValue]
    | [σ], _, hl, hp =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      have hne : ρ ≠ σ := by simpa using hl
      apply sum_sat
      · rw [hp]
        simp [coreValue]
      · simp only [coreValue, decide_eq_true_eq]
        rintro ⟨h1, h2⟩
        exact hne (h1.symm.trans h2)
    | σ :: σ' :: l, ih, hl, hp =>
      intro C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · have hρ : ρ ∉ σ :: σ' :: l := (List.nodup_cons.1 hl).1
        apply sum_sat
        · rw [hp]
          simp [coreValue]
        · simp only [coreValue, decide_eq_true_eq]
          rintro ⟨h1, h2⟩
          exact hρ (h1 ▸ h2)
      · exact ih (.node τ tree (σ :: σ' :: l), true) (List.nodup_cons.1 hl).2
          (by simp [coreValue]) C hC

theorem chain_dep (G : TwoCycle N) (τ : Table t N) (tree : Option (NativeVar t N × ℕ))
    (p : Core t N × Bool) (l : List (NativeVar t N → ℕ))
    (hp : l = [] → coreDep G p.1 = tableScope G τ) :
    ∀ C ∈ chain τ tree p l, ∀ cl ∈ C.clauses, ∃ q ∈ cl, coreDep G q.1 = tableScope G τ := by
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
      exact equal_dep (coreDep G) _ _ _ rfl
    | [σ], _ =>
      intro C hC
      simp only [chain, List.mem_singleton] at hC
      subst hC
      exact sum_dep (coreDep G) _ _ _ _ rfl rfl
    | σ :: σ' :: l, ih =>
      intro C hC
      simp only [chain, List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact sum_dep (coreDep G) _ _ _ _ rfl rfl
      · exact ih _ (fun h => absurd h (List.cons_ne_nil _ _)) C hC

theorem valueLit_true (G : TwoCycle N) (a : NativeAssignment t N) (x : NativeVar t N) (c : ℕ)
    (hc : c < domainSize x) :
    coreValue G a (valueLit x c).1 = (valueLit x c).2 ↔ code x (a x) = c := by
  cases x with
  | flag i v =>
    simp only [domainSize] at hc
    simp only [valueLit, coreValue, flagValue, code]
    have key : ∀ b : Bool, ∀ c < 2, (b = decide (c = 1) ↔ b.toNat = c) := by decide
    exact key _ c hc
  | edge i j e => simp [valueLit, coreValue]

theorem exists_code (x : NativeVar t N) (c : ℕ) (hc : c < domainSize x) :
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

def constantAssignment (b : Bool) : NativeAssignment t N
  | .flag _ _ => b
  | .edge i _ _ => (0 : ZMod (modulus i.val))

theorem divergence_constant (G : TwoCycle N) (b : Bool) (i : Fin t) (j v : Fin N) :
    divergence G (flow (constantAssignment b) i j) v = 0 := by
  simp [divergence, flow, constantAssignment]

theorem exists_row (G : TwoCycle N) (τ : Table t N) (x : NativeVar t N)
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

theorem table_clause_dep (G : TwoCycle N) (τ : Table t N) :
    ∀ C ∈ tableConstraints G τ, ∀ cl ∈ C.clauses, ∃ q ∈ cl,
      coreDep G q.1 = tableScope G τ := by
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

theorem table_sat (G : TwoCycle N) (τ : Table t N) (a : NativeAssignment t N)
    (h : TableHolds G τ a) :
    ∀ C ∈ tableConstraints G τ, ∀ cl ∈ C.clauses, ∃ q ∈ cl, coreValue G a q.1 = q.2 := by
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
    exact ⟨_, List.mem_singleton_self _, by simpa [coreValue] using hrow⟩
  · exact chain_sat G a τ none _ _ hnd (by simp [coreValue]) C hC
  · rw [Finset.mem_toList] at hx
    rw [List.mem_range] at hc
    refine chain_sat G a τ _ _ _ (hnd.filter _) ?_ C hC
    rw [valueLit_true G a x c hc]
    simp only [List.mem_filter, hrow, true_and, decide_eq_true_eq]
    simp [rowCode, hx]

theorem edge_sat (G : TwoCycle N) (a : NativeAssignment t N) (i : Fin t) (j : Fin N)
    (e : Fin (2 * N)) :
    ∀ C ∈ edgeConstraints i j e, ∀ cl ∈ C.clauses, ∃ q ∈ cl, coreValue G a q.1 = q.2 := by
  intro C hC cl hcl
  simp only [edgeConstraints, List.mem_cons, List.mem_flatMap, List.mem_map,
    List.mem_range] at hC
  rcases hC with rfl | ⟨c, hc, c', hc', rfl⟩
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    refine ⟨(.value i j e (code (.edge i j e) (a (.edge i j e))), true), ?_, ?_⟩
    · simp only [List.mem_map, List.mem_range]
      exact ⟨_, code_lt _ _, rfl⟩
    · simp [coreValue]
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    by_cases hv : code (NativeVar.edge i j e) (a (.edge i j e)) = c'
    · refine ⟨(.value i j e c, false), by simp, ?_⟩
      simp only [coreValue, decide_eq_false_iff_not]
      omega
    · refine ⟨(.value i j e c', false), by simp, ?_⟩
      simp only [coreValue, decide_eq_false_iff_not]
      exact hv

theorem unit_violated (G : TwoCycle N) (a : NativeAssignment t N) (C : Constraint (Core t N))
    (hC : C ∈ unitConstraints t G) (cl : List (Core t N × Bool)) (hcl : cl ∈ C.clauses)
    (hv : ∀ q ∈ cl, coreValue G a q.1 ≠ q.2) : ¬ UnitsHold G a := by
  intro hU
  simp only [unitConstraints, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hC
  rcases hC with ⟨v, rfl⟩ | rfl
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact hv _ (List.mem_singleton_self _) (by simpa [coreValue] using hU.1 v)
  · simp only [Constraint.clauses, List.mem_singleton] at hcl
    subst hcl
    exact hv _ (List.mem_singleton_self _) (by simpa [coreValue] using hU.2)

theorem core_violated (G : TwoCycle N) (a : NativeAssignment t N) (cl : List (Core t N × Bool))
    (hcl : cl ∈ coreClauses t G) (hv : ∀ q ∈ cl, coreValue G a q.1 ≠ q.2) :
    ¬ UnitsHold G a ∨
      ∃ τ, ¬ TableHolds G τ a ∧ ∃ q ∈ cl, coreDep G q.1 = tableScope G τ := by
  simp only [coreClauses, List.mem_flatMap] at hcl
  obtain ⟨C, hC, hcl⟩ := hcl
  have hsat : ¬ ∃ q ∈ cl, coreValue G a q.1 = q.2 := fun ⟨q, hq, h⟩ => hv q hq h
  simp only [coreConstraints, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and] at hC
  rcases hC with (hC | ⟨i, j, e, hC⟩) | ⟨i, j, v, hC⟩
  · exact Or.inl (unit_violated G a C hC cl hcl hv)
  · exact absurd (edge_sat G a i j e C hC cl hcl) hsat
  · exact Or.inr ⟨(i, j, v), fun h => hsat (table_sat G _ a h C hC cl hcl),
      table_clause_dep G _ C hC cl hcl⟩

theorem padded_violated (G : TwoCycle N) (a : NativeAssignment t N) (k : ℕ)
    (cl : List (Core t N × Bool)) (T : Fin 3 → Padded t N × Bool) (hT : T ∈ padClause k cl)
    (hv : ∀ q, paddedValue G a (T q).1 ≠ (T q).2) :
    (∀ l ∈ cl, coreValue G a l.1 ≠ l.2) ∧ ∀ l ∈ cl, ∃ q, (T q).1 = .inl l.1 := by
  match cl, hT with
  | [l], hT =>
    simp only [padClause, List.mem_flatMap, List.mem_map] at hT
    obtain ⟨s, -, s', -, rfl⟩ := hT
    have h0 := hv 0
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by simpa [embed, paddedValue] using h0, ⟨0, by simp [embed]⟩⟩
  | [l, l'], hT =>
    simp only [padClause, List.mem_map] at hT
    obtain ⟨s, -, rfl⟩ := hT
    have h0 := hv 0
    have h1 := hv 1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by simpa [embed, paddedValue] using h0, by simpa [embed, paddedValue] using h1⟩,
      ⟨0, by simp [embed]⟩, ⟨1, by simp [embed]⟩⟩
  | [l, l', l''], hT =>
    simp only [padClause, List.mem_singleton] at hT
    subst hT
    have h0 := hv 0
    have h1 := hv 1
    have h2 := hv 2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by simpa [embed, paddedValue] using h0, by simpa [embed, paddedValue] using h1,
      by simpa [embed, paddedValue] using h2⟩,
      ⟨0, by simp [embed]⟩, ⟨1, by simp [embed]⟩, ⟨2, by simp [embed]⟩⟩
  | [], hT => simp [padClause] at hT
  | _ :: _ :: _ :: _ :: _, hT => simp [padClause] at hT

theorem lift_sat_local (G : TwoCycle N) (a : NativeAssignment t N) (c : Clause (numVars t G))
    (hc : c ∈ formula t G) (hv : ¬ ∃ l ∈ c, lift G a l.1 = l.2) :
    ¬ UnitsHold G a ∨
      ∃ τ, ¬ TableHolds G τ a ∧ ∃ l ∈ c, dep G l.1 = tableScope G τ := by
  simp only [formula, List.mem_append] at hc
  rcases hc with hc | hc
  · simp only [mainClauses, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨c', rfl⟩ := hc
    have hv' : ∀ q, paddedValue G a (((paddedClauses t G).get c') q).1 ≠
        (((paddedClauses t G).get c') q).2 := by
      intro q h
      apply hv
      refine ⟨(slot t G c' q, (literalAt t G c' q).2),
        List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩, ?_⟩
      simp only [lift, role_slot]
      exact h
    have hmem : (paddedClauses t G).get c' ∈
        (coreClauses t G).zipIdx.flatMap (fun q => padClause q.2 q.1) :=
      List.get_mem _ _
    obtain ⟨p0, hp0, hTq⟩ := List.mem_flatMap.1 hmem
    obtain ⟨hcore, hslot⟩ := padded_violated G a p0.2 p0.1 _ hTq hv'
    rcases core_violated G a p0.1 (List.fst_mem_of_mem_zipIdx hp0) hcore with h | h
    · exact Or.inl h
    · obtain ⟨τ, hτ, l, hl, hdep⟩ := h
      obtain ⟨q, hq⟩ := hslot l hl
      refine Or.inr ⟨τ, hτ, (slot t G c' q, (literalAt t G c' q).2),
        List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩, ?_⟩
      simp only [dep, role_slot]
      show paddedDep G ((paddedClauses t G).get c' q).1 = _
      rw [hq]
      exact hdep
  · simp only [linkClauses, List.mem_flatMap, List.mem_finRange, true_and] at hc
    obtain ⟨x, hx⟩ := hc
    exfalso
    apply hv
    split at hx
    · next y hy =>
      have hr := ((nextSlot_spec t G x y).1 hy).2.1
      have hl : lift G a y = lift G a x := by simp only [lift, hr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · cases h : lift G a x
        · exact ⟨(x, false), by simp, h⟩
        · exact ⟨(y, true), by simp, hl.trans h⟩
      · cases h : lift G a x
        · exact ⟨(y, false), by simp, hl.trans h⟩
        · exact ⟨(x, true), by simp, h⟩
    · simp at hx

end Encoding

end B0010
