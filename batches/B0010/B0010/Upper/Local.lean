module

public import B0010.Procedure
public import B0010.Encoding

@[expose] public section

namespace B0010

namespace Upper

open B0010.Statements B0010.Encoding

theorem fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ q, P q := by
  intro q
  rcases q with ⟨_ | _ | _ | q, hq⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

theorem bool_eq_of_links {a b : Bool} (h1 : a = false ∨ b = true) (h2 : b = false ∨ a = true) :
    b = a := by
  cases a <;> cases b <;> simp_all

section Generic

variable {n : ℕ}

def Holds (T : Family n) (U : Finset (Fin n)) (f : Fin n → Bool) : Prop :=
  T U fun x => f x.1

theorem holds_restrict {k : ℕ} {T : Family n} (hc : Consistent k T) {U W : Finset (Fin n)}
    (h : U ⊆ W) {f : Fin n → Bool} (hf : Holds T W f) : Holds T U f :=
  hc.1 U W h _ hf

theorem holds_of_mem {T : Family n} {U : Finset (Fin n)} {s : Partial U} (hs : T U s) :
    Holds T U (valueAt s) := by
  have e : (fun x : {x // x ∈ U} => valueAt s x.1) = s := funext fun x => valueAt_mem s x.2
  unfold Holds
  rw [e]
  exact hs

theorem holds_extend {k : ℕ} {T : Family n} (hc : Consistent k T) {U : Finset (Fin n)}
    {f : Fin n → Bool} (hf : Holds T U f) (hU : U.card < k) (x : Fin n) :
    ∃ g : Fin n → Bool, Holds T (insert x U) g ∧ ∀ z ∈ U, g z = f z := by
  obtain ⟨s, hs, hr⟩ := hc.2 U _ hf hU x
  refine ⟨valueAt s, holds_of_mem hs, fun z hzv => ?_⟩
  rw [valueAt_mem s (Finset.mem_insert_of_mem hzv)]
  exact congrFun hr ⟨z, hzv⟩

theorem holds_clause {F : CNF n} {k : ℕ} {T : Family n} (hT : Subfamily T (localHom F k))
    {U : Finset (Fin n)} {f : Fin n → Bool} (hf : Holds T U f) {c : Clause n} (hc : c ∈ F)
    (hU : ∀ l ∈ c, l.1 ∈ U) : ∃ l ∈ c, f l.1 = l.2 := by
  obtain ⟨l, hl, e⟩ := (hT U _ hf).2 c hc hU
  exact ⟨l, hl, e⟩

end Generic

variable {t N : ℕ} {G : CycleUnion N}

theorem nextSlot_le {x z : Fin (numVars t G)} (hxz : x < z) (hr : role t G z = role t G x) :
    ∃ w, nextSlot t G x = some w ∧ w ≤ z := by
  classical
  cases hw : nextSlot t G x with
  | none =>
    exfalso
    unfold nextSlot at hw
    have := List.find?_eq_none.1 hw z (List.mem_finRange z)
    simp [hxz, hr] at this
  | some w =>
    refine ⟨w, rfl, ?_⟩
    obtain ⟨-, -, h3⟩ := (nextSlot_spec t G x w).1 hw
    by_contra hwz
    exact h3 z hxz (not_le.1 hwz) hr

variable {k : ℕ} {T : Family (numVars t G)}

theorem same_role_pair (hT : Subfamily T (localHom (formula t G) k)) (hc : Consistent k T)
    (hk : 3 ≤ k)
    (d : ℕ) : ∀ z w : Fin (numVars t G), w.val - z.val ≤ d → z ≤ w →
      role t G z = role t G w → ∀ f, Holds T {z, w} f → f z = f w := by
  induction d with
  | zero =>
    intro z w hd hzw _ f _
    have hzw' : z.val ≤ w.val := Fin.le_iff_val_le_val.1 hzw
    have e : z = w := Fin.ext (by omega)
    rw [e]
  | succ d ih =>
    intro z w hd hzw hr f hf
    rcases eq_or_lt_of_le hzw with e | hlt
    · rw [e]
    obtain ⟨u, hu, huw⟩ := nextSlot_le hlt hr.symm
    obtain ⟨h1, h2, -⟩ := (nextSlot_spec t G z u).1 hu
    have hcard : ({z, w} : Finset (Fin (numVars t G))).card < k :=
      lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨g, hg, hgf⟩ := holds_extend hc hf hcard u
    have hl := link_mem t G hu
    have e1 := holds_clause hT hg hl.1 (by simp)
    have e2 := holds_clause hT hg hl.2 (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      at e1 e2
    have hzu : g u = g z := bool_eq_of_links e1 e2
    have hrest : Holds T {u, w} g :=
      holds_restrict hc (Finset.insert_subset_insert u (Finset.singleton_subset_iff.2 (by simp))) hg
    have hlt1 : z.val < u.val := Fin.lt_def.1 h1
    have hle : u.val ≤ w.val := Fin.le_iff_val_le_val.1 huw
    have := ih u w (by omega) huw (h2.trans hr) g hrest
    rw [← hgf z (by simp), ← hgf w (by simp), ← hzu, this]

theorem same_role_eq (hT : Subfamily T (localHom (formula t G) k)) (hc : Consistent k T)
    (hk : 3 ≤ k)
    {U : Finset (Fin (numVars t G))} {f : Fin (numVars t G) → Bool} (hf : Holds T U f)
    {x z : Fin (numVars t G)} (hx : x ∈ U) (hzv : z ∈ U) (hr : role t G x = role t G z) :
    f x = f z := by
  have hsub : ({x, z} : Finset (Fin (numVars t G))) ⊆ U :=
    Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hzv⟩
  have hf' := holds_restrict hc hsub hf
  rcases le_total x z with h | h
  · exact same_role_pair hT hc hk _ x z le_rfl h hr f hf'
  · rw [Finset.pair_comm] at hf'
    exact (same_role_pair hT hc hk _ z x le_rfl h hr.symm f hf').symm

theorem transfer (hT : Subfamily T (localHom (formula t G) k)) (hc : Consistent k T) (hk : 3 ≤ k)
    {U : Finset (Fin (numVars t G))} {f : Fin (numVars t G) → Bool} (hf : Holds T U f)
    (hU : U.card < k) {z w : Fin (numVars t G)} (hzv : z ∈ U) (hr : role t G w = role t G z) :
    ∃ g, Holds T (insert w U) g ∧ (∀ u ∈ U, g u = f u) ∧ g w = f z := by
  obtain ⟨g, hg, hgf⟩ := holds_extend hc hf hU w
  refine ⟨g, hg, hgf, ?_⟩
  have e := same_role_eq hT hc hk hg (Finset.mem_insert_self w U) (Finset.mem_insert_of_mem hzv) hr
  exact e.trans (hgf z hzv)

theorem padded_holds (hT : Subfamily T (localHom (formula t G) k)) (hc : Consistent k T)
    (hk : 4 ≤ k)
    {Cl : Fin 3 → Padded t N × Bool} (hCl : Cl ∈ paddedClauses t G)
    (z : Fin 3 → Fin (numVars t G)) (hzv : ∀ q, role t G (z q) = (Cl q).1)
    {U : Finset (Fin (numVars t G))} {f : Fin (numVars t G) → Bool} (hf : Holds T U f)
    (hU : ∀ q, z q ∈ U) : ∃ q, f (z q) = (Cl q).2 := by
  obtain ⟨c, hcl⟩ := exists_slot t G Cl hCl
  have hs : ∀ q, role t G (slot t G c q) = role t G (z q) := fun q => by
    rw [role_slot, hcl, hzv]
  have hk3 : 3 ≤ k := by omega
  have h0 : Holds T {z 0, z 1, z 2} f := by
    refine holds_restrict hc ?_ hf
    simp [Finset.insert_subset_iff, hU]
  obtain ⟨g1, hg1, e1, f1⟩ := transfer hT hc hk3 h0 (Finset.card_le_three.trans_lt (by omega))
    (by simp) (hs 0)
  have h1 : Holds T {slot t G c 0, z 1, z 2} g1 :=
    holds_restrict hc (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) hg1
  obtain ⟨g2, hg2, e2, f2⟩ := transfer hT hc hk3 h1 (Finset.card_le_three.trans_lt (by omega))
    (by simp) (hs 1)
  have h2 : Holds T {slot t G c 0, slot t G c 1, z 2} g2 := by
    refine holds_restrict hc ?_ hg2
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  obtain ⟨g3, hg3, e3, f3⟩ := transfer hT hc hk3 h2 (Finset.card_le_three.trans_lt (by omega))
    (by simp) (hs 2)
  have hv : ∀ q, g3 (slot t G c q) = f (z q) := by
    refine fin3_cases ?_ ?_ ?_
    · rw [e3 (slot t G c 0) (by simp), e2 (slot t G c 0) (by simp), f1]
    · rw [e3 (slot t G c 1) (by simp), f2, e1 (z 1) (by simp)]
    · rw [f3, e2 (z 2) (by simp), e1 (z 2) (by simp)]
  have hmem : ∀ l ∈ (List.finRange 3).map (fun q => (slot t G c q, (literalAt t G c q).2)),
      l.1 ∈ insert (slot t G c 2) ({slot t G c 0, slot t G c 1, z 2} : Finset _) := by
    intro l hl
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
    revert q
    refine fin3_cases ?_ ?_ ?_ <;> simp
  obtain ⟨l, hl, e⟩ := holds_clause hT hg3 (main_mem t G c) hmem
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hl
  refine ⟨q, ?_⟩
  rw [← hv q, ← hcl q]
  exact e

def RepMap (t : ℕ) (G : CycleUnion N) (y : Core t N → Fin (numVars t G)) : Prop :=
  ∀ cl ∈ coreClauses t G, ∀ l ∈ cl, role t G (y l.1) = .inl l.1

theorem padClause_mem {cl : List (Core t N × Bool)} (hcl : cl ∈ coreClauses t G) :
    ∃ i, ∀ Cl ∈ padClause i cl, Cl ∈ paddedClauses t G := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcl
  exact ⟨i, fun Cl h => List.mem_flatMap.2 ⟨(cl, i), List.mk_mem_zipIdx_iff_getElem?.2 hi, h⟩⟩

theorem slot_of_padded {Cl : Fin 3 → Padded t N × Bool} (hCl : Cl ∈ paddedClauses t G)
    (q : Fin 3) : ∃ w : Fin (numVars t G), role t G w = (Cl q).1 := by
  obtain ⟨c, hc⟩ := exists_slot t G Cl hCl
  exact ⟨slot t G c q, by rw [role_slot, hc]⟩

theorem exists_rep {cl : List (Core t N × Bool)} (hcl : cl ∈ coreClauses t G)
    {l : Core t N × Bool} (hl : l ∈ cl) : ∃ w : Fin (numVars t G), role t G w = .inl l.1 := by
  obtain ⟨i, hpad⟩ := padClause_mem hcl
  obtain ⟨h1, h3⟩ := coreClauses_sized t G cl hcl
  clear hcl
  match cl, hpad, hl, h1, h3 with
  | [l0], hpad, hl, _, _ =>
    have hA := hpad ![embed l0, (.inr (i, false), true), (.inr (i, true), true)]
      (by simp [padClause])
    obtain ⟨w, hw⟩ := slot_of_padded hA 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact ⟨w, by simpa [embed] using hw⟩
  | [l0, l1], hpad, hl, _, _ =>
    have hA := hpad ![embed l0, embed l1, (.inr (i, false), true)] (by simp [padClause])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨w, hw⟩ := slot_of_padded hA 0
      exact ⟨w, by simpa [embed] using hw⟩
    · obtain ⟨w, hw⟩ := slot_of_padded hA 1
      exact ⟨w, by simpa [embed] using hw⟩
  | [l0, l1, l2], hpad, hl, _, _ =>
    have hA := hpad ![embed l0, embed l1, embed l2] (by simp [padClause])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · obtain ⟨w, hw⟩ := slot_of_padded hA 0
      exact ⟨w, by simpa [embed] using hw⟩
    · obtain ⟨w, hw⟩ := slot_of_padded hA 1
      exact ⟨w, by simpa [embed] using hw⟩
    · obtain ⟨w, hw⟩ := slot_of_padded hA 2
      exact ⟨w, by simpa [embed] using hw⟩
  | [], _, _, h1, _ => simp at h1
  | _ :: _ :: _ :: _ :: _, _, _, _, h3 =>
    simp only [List.length_cons] at h3
    omega

theorem exists_repMap (w0 : Fin (numVars t G)) : ∃ y, RepMap t G y := by
  have hc : ∀ c : Core t N, ∃ w : Fin (numVars t G),
      (∃ v, role t G v = .inl c) → role t G w = .inl c := by
    intro c
    by_cases h : ∃ v, role t G v = .inl c
    · obtain ⟨v, hv⟩ := h
      exact ⟨v, fun _ => hv⟩
    · exact ⟨w0, fun h' => absurd h' h⟩
  choose y hy using hc
  exact ⟨y, fun cl hcl l hl => hy l.1 (exists_rep hcl hl)⟩

theorem core_holds (hT : Subfamily T (localHom (formula t G) k)) (hc : Consistent k T) (hk : 4 ≤ k)
    {y : Core t N → Fin (numVars t G)} (hy : RepMap t G y) {cl : List (Core t N × Bool)}
    (hcl : cl ∈ coreClauses t G) {U : Finset (Fin (numVars t G))}
    {f : Fin (numVars t G) → Bool} (hf : Holds T U f) (hU : ∀ l ∈ cl, y l.1 ∈ U) :
    ∃ l ∈ cl, f (y l.1) = l.2 := by
  obtain ⟨i, hpad⟩ := padClause_mem hcl
  have hrole := hy cl hcl
  obtain ⟨h1, h3⟩ := coreClauses_sized t G cl hcl
  clear hcl
  match cl, hpad, hrole, hU, h1, h3 with
  | [l], hpad, hrole, hU, _, _ =>
    have hyl : y l.1 ∈ U := hU l (List.mem_singleton_self l)
    have hr : role t G (y l.1) = .inl l.1 := hrole l (List.mem_singleton_self l)
    have hA := hpad ![embed l, (.inr (i, false), true), (.inr (i, true), true)]
      (by simp [padClause])
    obtain ⟨w1, hw1⟩ := slot_of_padded hA 1
    obtain ⟨w2, hw2⟩ := slot_of_padded hA 2
    have h0 : Holds T {y l.1} f := holds_restrict hc (Finset.singleton_subset_iff.2 hyl) hf
    obtain ⟨g1, hg1, e1⟩ := holds_extend hc h0 (by rw [Finset.card_singleton]; omega) w1
    obtain ⟨g2, hg2, e2⟩ := holds_extend hc hg1
      ((Finset.card_insert_le _ _).trans_lt (by rw [Finset.card_singleton]; omega)) w2
    have hB := hpad ![embed l, (.inr (i, false), !g2 w1), (.inr (i, true), !g2 w2)]
      (by cases g2 w1 <;> cases g2 w2 <;> simp [padClause])
    obtain ⟨q, hq⟩ := padded_holds hT hc hk hB ![y l.1, w1, w2]
      (fin3_cases (by simpa [embed] using hr) (by simpa using hw1) (by simpa using hw2)) hg2
      (fin3_cases (by simp) (by simp) (by simp))
    refine ⟨l, List.mem_singleton_self l, ?_⟩
    revert hq
    revert q
    refine fin3_cases ?_ ?_ ?_ <;> intro hq
    · simp [embed] at hq
      rw [← e1 (y l.1) (Finset.mem_singleton_self _), ← e2 (y l.1) (by simp)]
      exact hq
    · simp at hq
    · simp at hq
  | [l, l'], hpad, hrole, hU, _, _ =>
    have hy0 : y l.1 ∈ U := hU l (by simp)
    have hy1 : y l'.1 ∈ U := hU l' (by simp)
    have hr0 : role t G (y l.1) = .inl l.1 := hrole l (by simp)
    have hr1 : role t G (y l'.1) = .inl l'.1 := hrole l' (by simp)
    have hA := hpad ![embed l, embed l', (.inr (i, false), true)] (by simp [padClause])
    obtain ⟨w, hw⟩ := slot_of_padded hA 2
    have h0 : Holds T {y l.1, y l'.1} f :=
      holds_restrict hc (Finset.insert_subset_iff.2 ⟨hy0, Finset.singleton_subset_iff.2 hy1⟩) hf
    obtain ⟨g, hg, e⟩ := holds_extend hc h0 (Finset.card_le_two.trans_lt (by omega)) w
    have hB := hpad ![embed l, embed l', (.inr (i, false), !g w)]
      (by cases g w <;> simp [padClause])
    obtain ⟨q, hq⟩ := padded_holds hT hc hk hB ![y l.1, y l'.1, w]
      (fin3_cases (by simpa [embed] using hr0) (by simpa [embed] using hr1) (by simpa using hw))
      hg (fin3_cases (by simp) (by simp) (by simp))
    revert hq
    revert q
    refine fin3_cases ?_ ?_ ?_ <;> intro hq
    · refine ⟨l, by simp, ?_⟩
      simp [embed] at hq
      rw [← e (y l.1) (by simp)]
      exact hq
    · refine ⟨l', by simp, ?_⟩
      simp [embed] at hq
      rw [← e (y l'.1) (by simp)]
      exact hq
    · simp at hq
  | [l, l', l''], hpad, hrole, hU, _, _ =>
    have hA := hpad ![embed l, embed l', embed l''] (by simp [padClause])
    obtain ⟨q, hq⟩ := padded_holds hT hc hk hA ![y l.1, y l'.1, y l''.1]
      (fin3_cases (by simpa [embed] using hrole l (by simp))
        (by simpa [embed] using hrole l' (by simp)) (by simpa [embed] using hrole l'' (by simp)))
      hf (fin3_cases (by simpa using hU l (by simp)) (by simpa using hU l' (by simp))
        (by simpa using hU l'' (by simp)))
    revert hq
    revert q
    refine fin3_cases ?_ ?_ ?_ <;> intro hq
    · exact ⟨l, by simp, by simpa [embed] using hq⟩
    · exact ⟨l', by simp, by simpa [embed] using hq⟩
    · exact ⟨l'', by simp, by simpa [embed] using hq⟩
  | [], _, _, _, h1, _ => simp at h1
  | _ :: _ :: _ :: _ :: _, _, _, _, _, h3 =>
    simp only [List.length_cons] at h3
    omega

def Forced (T : Family (numVars t G)) (y : Core t N → Fin (numVars t G)) (c : Core t N)
    (b : Bool) : Prop :=
  ∀ U f, Holds T U f → y c ∈ U → f (y c) = b

structure Setting (k : ℕ) (T : Family (numVars t G)) (y : Core t N → Fin (numVars t G)) :
    Prop where
  sub : Subfamily T (localHom (formula t G) k)
  consistent : Consistent k T
  four : 4 ≤ k
  rep : RepMap t G y

variable {y : Core t N → Fin (numVars t G)}

theorem clause_mem {C : Constraint (Core t N)} (hC : C ∈ coreConstraints t G)
    (cl : List (Core t N × Bool)) (hcl : cl ∈ C.clauses) : cl ∈ coreClauses t G :=
  List.mem_flatMap.2 ⟨C, hC, hcl⟩

theorem forced_mono {T' : Family (numVars t G)} (hs : Subfamily T' T) {c : Core t N} {b : Bool}
    (h : Forced T y c b) : Forced T' y c b :=
  fun U f hf hU => h U f (hs U _ hf) hU

theorem forced_unit (h : Setting k T y) {c : Core t N} {b : Bool}
    (hcl : [(c, b)] ∈ coreClauses t G) : Forced T y c b := by
  intro U f hf hU
  obtain ⟨l, hl, e⟩ := core_holds h.sub h.consistent h.four h.rep hcl hf (by simpa using hU)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  exact e

theorem clause_two (h : Setting k T y) {a b : Core t N × Bool}
    (hcl : [a, b] ∈ coreClauses t G) {U : Finset (Fin (numVars t G))}
    {f : Fin (numVars t G) → Bool} (hf : Holds T U f) (ha : y a.1 ∈ U) (hb : y b.1 ∈ U) :
    f (y a.1) = a.2 ∨ f (y b.1) = b.2 := by
  obtain ⟨l, hl, e⟩ := core_holds h.sub h.consistent h.four h.rep hcl hf (by simp [ha, hb])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact Or.inl e
  · exact Or.inr e

theorem clause_three (h : Setting k T y) {a b c : Core t N × Bool}
    (hcl : [a, b, c] ∈ coreClauses t G) {U : Finset (Fin (numVars t G))}
    {f : Fin (numVars t G) → Bool} (hf : Holds T U f) (ha : y a.1 ∈ U) (hb : y b.1 ∈ U)
    (hc : y c.1 ∈ U) : f (y a.1) = a.2 ∨ f (y b.1) = b.2 ∨ f (y c.1) = c.2 := by
  obtain ⟨l, hl, e⟩ :=
    core_holds h.sub h.consistent h.four h.rep hcl hf (by simp [ha, hb, hc])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr e)

theorem bits_sum (vp sp va sa vb sb : Bool) (h1 : va = !sa ∨ vp = sp) (h2 : vb = !sb ∨ vp = sp)
    (h3 : va = !sa ∨ vb = !sb) (h4 : vp = !sp ∨ va = sa ∨ vb = sb) :
    bitValue ℤ (decide (vp = sp)) =
      bitValue ℤ (decide (va = sa)) + bitValue ℤ (decide (vb = sb)) := by
  revert h1 h2 h3 h4
  cases vp <;> cases sp <;> cases va <;> cases sa <;> cases vb <;> cases sb <;> simp [bitValue]

theorem bits_equal (vp sp va sa : Bool) (h1 : va = !sa ∨ vp = sp) (h2 : vp = !sp ∨ va = sa) :
    bitValue ℤ (decide (vp = sp)) = bitValue ℤ (decide (va = sa)) := by
  revert h1 h2
  cases vp <;> cases sp <;> cases va <;> cases sa <;> simp [bitValue]

theorem sum_bits (h : Setting k T y) {p a b : Core t N × Bool}
    (hC : Constraint.sum p a b ∈ coreConstraints t G) {U : Finset (Fin (numVars t G))}
    {f : Fin (numVars t G) → Bool} (hf : Holds T U f) (hp : y p.1 ∈ U) (ha : y a.1 ∈ U)
    (hb : y b.1 ∈ U) :
    bitValue ℤ (decide (f (y p.1) = p.2)) =
      bitValue ℤ (decide (f (y a.1) = a.2)) + bitValue ℤ (decide (f (y b.1) = b.2)) := by
  have h1 := clause_two h (clause_mem hC [neg a, p] (by simp [Constraint.clauses])) hf ha hp
  have h2 := clause_two h (clause_mem hC [neg b, p] (by simp [Constraint.clauses])) hf hb hp
  have h3 := clause_two h (clause_mem hC [neg a, neg b] (by simp [Constraint.clauses])) hf ha hb
  have h4 := clause_three h (clause_mem hC [neg p, a, b] (by simp [Constraint.clauses])) hf hp
    ha hb
  exact bits_sum _ _ _ _ _ _ h1 h2 h3 h4

theorem equal_bits (h : Setting k T y) {p a : Core t N × Bool}
    (hC : Constraint.equal p a ∈ coreConstraints t G) {U : Finset (Fin (numVars t G))}
    {f : Fin (numVars t G) → Bool} (hf : Holds T U f) (hp : y p.1 ∈ U) (ha : y a.1 ∈ U) :
    bitValue ℤ (decide (f (y p.1) = p.2)) = bitValue ℤ (decide (f (y a.1) = a.2)) := by
  have h1 := clause_two h (clause_mem hC [neg a, p] (by simp [Constraint.clauses])) hf ha hp
  have h2 := clause_two h (clause_mem hC [neg p, a] (by simp [Constraint.clauses])) hf hp ha
  exact bits_equal _ _ _ _ h1 h2

end Upper

end B0010
