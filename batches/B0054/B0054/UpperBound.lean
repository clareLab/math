module

public import B0053.UpperBound
public import B0054.LowerBound
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace B0054

open B0053

theorem moment_pullSystem {n n' : ℕ} (e : Fin n ↪ Fin n') {w : ℕ} {r : System n'}
    (hr : Compatible w r) (hw : 1 ≤ w) (y : Fin n) :
    moment (pullSystem e r) y = moment r (e y) := by
  have hy : e y ∈ ({y} : Finset (Fin n)).map e :=
    Finset.mem_map_of_mem e (Finset.mem_singleton_self y)
  have hc : (({y} : Finset (Fin n)).map e).card ≤ w := by
    rw [Finset.card_map, Finset.card_singleton]
    exact hw
  rw [moment_eq_sum hr hc hy]
  unfold moment pullSystem
  rw [sum_push_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [valueAt_mem _ (Finset.mem_singleton_self y), valueAt_mem _ hy]
  rfl

theorem forces_mono {n : ℕ} {S T : Family n} (h : Subfamily T S) {x : Fin n} {b : Bool}
    (hS : Forces S x b) : Forces T x b :=
  fun U s hs hx => hS U s (h U s hs) hx

theorem forces_of_not_mem {n : ℕ} {T : Family n} (hd : DownwardClosed T) {y : Fin n}
    (h : ¬ T {y} fun _ => false) : Forces T y true := by
  intro U s hs hy
  by_contra hne
  have hsb : s ⟨y, hy⟩ = false := by simpa using hne
  apply h
  have hr := hd _ _ (Finset.singleton_subset_iff.2 hy) s hs
  have e : (fun _ => false : Partial ({y} : Finset (Fin n))) =
      restrict (Finset.singleton_subset_iff.2 hy) s := by
    funext z
    obtain ⟨z, hz⟩ := z
    rw [Finset.mem_singleton] at hz
    subst hz
    exact hsb.symm
  rw [e]
  exact hr

theorem forces_of_clause {n k : ℕ} (hk : 2 ≤ k) {F : CNF n} {T : Family n}
    (hT : Subfamily T (partialSolutions F k)) (hc : Consistent k T) {p q : Fin n}
    (hpq : [(p, false), (q, true)] ∈ F) (h : Forces T p true) : Forces T q true := by
  intro U s hs hq
  by_contra hne
  have hsq : s ⟨q, hq⟩ = false := by simpa using hne
  have h1 := hc.1 _ _ (Finset.singleton_subset_iff.2 hq) s hs
  obtain ⟨s', hs', hr⟩ := hc.2 _ _ h1 (by rw [Finset.card_singleton]; omega) p
  have hq' : q ∈ insert p {q} := Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hp' : p ∈ insert p {q} := Finset.mem_insert_self p {q}
  have e1 : s' ⟨q, hq'⟩ = false := (congrFun hr ⟨q, Finset.mem_singleton_self q⟩).trans hsq
  have e2 : s' ⟨p, hp'⟩ = true := h _ s' hs' hp'
  obtain ⟨l, hl, hsl⟩ := (hT _ s' hs').2 _ hpq (by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hp'
    · exact hq')
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · have := e2.symm.trans hsl
    simp at this
  · have := e1.symm.trans hsl
    simp at this

section Upper

variable {t N : ℕ} {G : CycleUnion N} {m k : ℕ}

theorem clause_mem_extend (Γ : CNF (numVars t G + m)) :
    ∀ c ∈ formula t G, c.map (fun l => (Fin.castAddEmb m l.1, l.2)) ∈ extend (formula t G) Γ :=
  fun _ hc => List.mem_append_left _ (List.mem_map_of_mem hc)

def FlagsForced (G : CycleUnion N) {m : ℕ} (T : Family (numVars t G + m)) (ℓ : ℕ) : Prop :=
  ∀ (i : Fin (t + 1)) (v : Fin N) (x : Copy t G), 1 ≤ i.val → i.val < ℓ → x.2.1 = .flag i v →
    Forces T (Fin.castAddEmb m (varIndex t G (.inl x))) true

theorem FlagsForced.mono {T T' : Family (numVars t G + m)} {ℓ : ℕ} (h : Subfamily T' T)
    (hF : FlagsForced G T ℓ) : FlagsForced G T' ℓ :=
  fun i v x h1 h2 hx => forces_mono h (hF i v x h1 h2 hx)

variable {Γ : CNF (numVars t G + m)} {T : Family (numVars t G + m)}

theorem exists_integerSolution_pullback (hk : 3 ≤ k)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k))
    {C : Finset (Fin (numVars t G + m))} {s : Partial C} (hs : T C s)
    (he : IntegerExtendable k T C s) :
    ∃ ρ : System (numVars t G), IntegerSolution (pullback (Fin.castAddEmb m) T) ρ ∧
      ∀ (y : Fin (numVars t G)) (hy : Fin.castAddEmb m y ∈ C),
        moment ρ y = bitValue ℤ (s ⟨_, hy⟩) := by
  obtain ⟨r, hr, hp, hc⟩ := exists_compatible_of_integerExtendable he
  have hCk : C.card ≤ k := (hT C s hs).1
  refine ⟨pullSystem (Fin.castAddEmb m) r,
    ⟨fun U u h => (pullback_partialSolutions _ (clause_mem_extend Γ) U u
      (Exists.imp (fun s' hs' => ⟨hT _ s' hs'.1, hs'.2⟩) h)).2, pullSystem_supported _ hr,
      (pullSystem_compatible _ hc).mono hk, pullSystem_normalized _ (normalized_of_pin hc hp hCk)⟩,
    fun y hy => ?_⟩
  rw [moment_pullSystem _ hc (by omega), moment_pinned hc hCk hp hy]

theorem lower_flags_forced {i : Fin t} (hF : FlagsForced G T (i.val + 1)) :
    i.val = 0 ∨ ∀ v (x : Copy t G), x.2.1 = .flag i.castSucc v →
      Forces (pullback (Fin.castAddEmb m) T) (varIndex t G (.inl x)) true := by
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · exact Or.inl h0
  · refine Or.inr fun v x hx => ?_
    rintro U s ⟨s', hs', rfl⟩ hy
    exact hF i.castSucc v x (by rw [Fin.val_castSucc]; omega) (by rw [Fin.val_castSucc]; omega) hx
      _ s' hs' (Finset.mem_map_of_mem _ hy)

theorem flag_true_of_extendable (hk : 3 ≤ k)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k)) (i : Fin t)
    (hF : FlagsForced G T (i.val + 1)) {C : Finset (Fin (numVars t G + m))} {s : Partial C}
    (hs : T C s) (he : IntegerExtendable k T C s) (v : Fin N) (x : Copy t G)
    (hx : x.2.1 = .flag i.succ v) (hy : Fin.castAddEmb m (varIndex t G (.inl x)) ∈ C) :
    s ⟨_, hy⟩ = true := by
  obtain ⟨ρ, hw, hρ⟩ := exists_integerSolution_pullback hk hT hs he
  have hb := balance hw i (lower_flags_forced hF) v
  rw [← hx, ← moment_copy hw x, hρ _ hy] at hb
  exact bit_of_balance hb

theorem not_extendable_last (hk : 3 ≤ k) (ht : 1 ≤ t)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k)) (hF : FlagsForced G T t)
    {C : Finset (Fin (numVars t G + m))} {s : Partial C} (hs : T C s) :
    ¬ IntegerExtendable k T C s := by
  intro he
  obtain ⟨ρ, hw, -⟩ := exists_integerSolution_pullback hk hT hs he
  let i : Fin t := ⟨t - 1, by omega⟩
  have hF' : FlagsForced G T (i.val + 1) := by
    have e : i.val + 1 = t := by simp only [i]; omega
    rw [e]
    exact hF
  have hb := balance hw i (lower_flags_forced hF') (root G)
  have hlast : i.succ = Fin.last t := Fin.ext (by simp [i]; omega)
  rw [hlast] at hb
  have hu : litMoment ρ (.flag (Fin.last t) (root G), false) = 1 :=
    litMoment_unit hw (unit_mem_blocks (C := .clause [(.flag (Fin.last t) (root G), false)])
      (by simp [unitConstraints]))
  have h0 : baseMoment ρ (.flag (Fin.last t) (root G)) = 0 := by
    simp only [litMoment] at hu
    simp at hu
    omega
  rw [h0] at hb
  simp at hb

theorem forces_equivalenceClauses (hk : 2 ≤ k)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k)) (hc : Consistent k T)
    (x : Copy t G) :
    (Forces T (Fin.castAddEmb m (varIndex t G (.inl x))) true ↔
      Forces T (Fin.castAddEmb m (varIndex t G (previous x))) true) ∧
    (Forces T (Fin.castAddEmb m (varIndex t G (.inl x))) true ↔
      Forces T (Fin.castAddEmb m (varIndex t G (.inr (.inl x)))) true) := by
  have step : ∀ a b : Var t G, [(a, false), (b, true)] ∈ equivalenceClauses x →
      Forces T (Fin.castAddEmb m (varIndex t G a)) true →
        Forces T (Fin.castAddEmb m (varIndex t G b)) true := fun a b hab =>
    forces_of_clause (by omega) hT hc (p := Fin.castAddEmb m (varIndex t G a))
      (q := Fin.castAddEmb m (varIndex t G b)) (clause_mem_extend Γ _ (equivalenceClause_mem x hab))
  have h1 := step (previous x) (.inl x) (by simp [equivalenceClauses])
  have h2 := step (.inl x) (.inr (.inl x)) (by simp [equivalenceClauses])
  have h3 := step (.inr (.inl x)) (previous x) (by simp [equivalenceClauses])
  exact ⟨⟨fun h => h3 (h2 h), h1⟩, ⟨h2, fun h => h1 (h3 h)⟩⟩

theorem forces_copy_iff_usedVar (hk : 2 ≤ k)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k)) (hc : Consistent k T) :
    ∀ (j : ℕ) (x : Copy t G), x.1.val = j →
      (Forces T (Fin.castAddEmb m (varIndex t G (.inl x))) true ↔
        Forces T (Fin.castAddEmb m (varIndex t G (.inr (.inr ⟨x.2.1, mem_allVars x⟩)))) true) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx
    refine (forces_equivalenceClauses hk hT hc x).1.trans ?_
    by_cases hb : (before x).Nonempty
    · rw [previous_eq_inl hb]
      have hlt := (mem_before.1 ((before x).max'_mem hb)).1
      exact (forces_equivalenceClauses hk hT hc ⟨(before x).max' hb, x.2.1,
        (mem_before.1 ((before x).max'_mem hb)).2⟩).2.symm.trans
        (ih _ (by rw [← hx]; exact hlt) _ rfl)
    · rw [previous_eq_inr hb]

theorem forces_copies (hk : 2 ≤ k)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k)) (hc : Consistent k T)
    {x y : Copy t G} (hr : x.2.1 = y.2.1)
    (h : Forces T (Fin.castAddEmb m (varIndex t G (.inl x))) true) :
    Forces T (Fin.castAddEmb m (varIndex t G (.inl y))) true := by
  have hx := (forces_copy_iff_usedVar hk hT hc _ x rfl).1 h
  have e : (⟨x.2.1, mem_allVars x⟩ : UsedVar t G) = ⟨y.2.1, mem_allVars y⟩ := Subtype.ext hr
  rw [e] at hx
  exact (forces_copy_iff_usedVar hk hT hc _ y rfl).2 hx

theorem vertex_step (hk : 3 ≤ k) {T₀ : Family (numVars t G + m)} {q : ℕ}
    (hrun : TestRun k T₀ T q q) (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k))
    (hc : Consistent k T) (i : Fin t) (hF : FlagsForced G T (i.val + 1)) (v : Fin N) :
    ∃ (T' : Family (numVars t G + m)) (q' : ℕ), TestRun k T₀ T' q' q' ∧ q' ≤ q + 1 ∧
      Subfamily T' T ∧ Consistent k T' ∧ ∀ x : Copy t G, x.2.1 = .flag i.succ v →
        Forces T' (Fin.castAddEmb m (varIndex t G (.inl x))) true := by
  by_cases hx : ∃ x : Copy t G, x.2.1 = .flag i.succ v
  · obtain ⟨x, hx⟩ := hx
    have key : ∀ T' : Family (numVars t G + m), Subfamily T' T → Consistent k T' →
        Forces T' (Fin.castAddEmb m (varIndex t G (.inl x))) true →
        ∀ x' : Copy t G, x'.2.1 = .flag i.succ v →
          Forces T' (Fin.castAddEmb m (varIndex t G (.inl x'))) true :=
      fun T' hT' hc' h x' hx' => forces_copies (by omega) (fun U u hu => hT U u (hT' U u hu)) hc'
        (hx.trans hx'.symm) h
    by_cases hσ : T {Fin.castAddEmb m (varIndex t G (.inl x))} fun _ => false
    · have hfail : ¬ IntegerExtendable k T {Fin.castAddEmb m (varIndex t G (.inl x))}
          fun _ => false := fun he =>
        absurd (flag_true_of_extendable hk hT i hF hσ he v x hx (Finset.mem_singleton_self _))
          (by simp)
      refine ⟨_, q + 1, TestRun.fail _ _ hrun hσ hfail, le_rfl,
        fun U u hu => (closure_sub k _ U u hu).1, closure_consistent k _, key _
        (fun U u hu => (closure_sub k _ U u hu).1) (closure_consistent k _) ?_⟩
      refine forces_of_not_mem (closure_consistent k _).1 fun hm => ?_
      exact (closure_sub k _ _ _ hm).2 rfl
    · exact ⟨T, q, hrun, by omega, fun _ _ h => h, hc,
        key T (fun _ _ h => h) hc (forces_of_not_mem hc.1 hσ)⟩
  · exact ⟨T, q, hrun, by omega, fun _ _ h => h, hc, fun x hx' => absurd ⟨x, hx'⟩ hx⟩

theorem level_step (hk : 3 ≤ k) {T₀ : Family (numVars t G + m)} {q : ℕ}
    (hrun : TestRun k T₀ T q q) (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k))
    (hc : Consistent k T) (i : Fin t) (hF : FlagsForced G T (i.val + 1)) :
    ∃ (T' : Family (numVars t G + m)) (q' : ℕ), TestRun k T₀ T' q' q' ∧ q' ≤ q + N ∧
      Subfamily T' (partialSolutions (extend (formula t G) Γ) k) ∧ Consistent k T' ∧
      FlagsForced G T' (i.val + 2) := by
  have key : ∀ j, j ≤ N → ∃ (T' : Family (numVars t G + m)) (q' : ℕ), TestRun k T₀ T' q' q' ∧
      q' ≤ q + j ∧ Subfamily T' T ∧ Consistent k T' ∧ ∀ v : Fin N, v.val < j →
        ∀ x : Copy t G, x.2.1 = .flag i.succ v →
          Forces T' (Fin.castAddEmb m (varIndex t G (.inl x))) true := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨T, q, hrun, le_rfl, fun _ _ h => h, hc,
        fun v hv => absurd hv (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨T₁, q₁, hr₁, hq₁, hs₁, hc₁, hv₁⟩ := ih (by omega)
      obtain ⟨T₂, q₂, hr₂, hq₂, hs₂, hc₂, hv₂⟩ := vertex_step hk hr₁
        (fun U u hu => hT U u (hs₁ U u hu)) hc₁ i (hF.mono hs₁) ⟨j, Nat.lt_of_succ_le hj⟩
      refine ⟨T₂, q₂, hr₂, by omega, fun U u hu => hs₁ U u (hs₂ U u hu), hc₂,
        fun v hv x hx => ?_⟩
      rcases Nat.lt_or_ge v.val j with hlt | hge
      · exact forces_mono hs₂ (hv₁ v hlt x hx)
      · rw [show v = ⟨j, Nat.lt_of_succ_le hj⟩ from Fin.ext (by simp only; omega)] at hx
        exact hv₂ x hx
  obtain ⟨T', q', hr, hq, hs, hc', hv⟩ := key N le_rfl
  refine ⟨T', q', hr, hq, fun U u hu => hT U u (hs U u hu), hc', fun l v x h1 h2 hx => ?_⟩
  rcases Nat.lt_or_ge l.val (i.val + 1) with hlt | hge
  · exact forces_mono hs (hF l v x h1 hlt hx)
  · have e : l = i.succ := Fin.ext (by rw [Fin.val_succ]; omega)
    subst e
    exact hv v v.2 x hx

theorem exists_unit_last (t : ℕ) (G : CycleUnion N) :
    ∃ y : Fin (numVars t G), [(y, false)] ∈ formula t G := by
  obtain ⟨q, hq⟩ := exists_block (unit_mem_blocks (G := G)
    (C := .clause [(.flag (Fin.last t) (root G), false)]) (by simp [unitConstraints]))
  have hcl : [(BaseVar.flag (Fin.last t) (root G), false)] ∈ block t G q := by
    rw [hq]
    simp [Constraint.clauses]
  have h := mem_blockVars_of_mem hcl (List.mem_singleton_self _)
  refine ⟨varIndex t G (.inl ⟨q, _, h⟩), ?_⟩
  have hm := blockClause_mem hcl
  simp only [List.filterMap_cons, copyLiteral_of_mem h, List.filterMap_nil, List.map_cons,
    List.map_nil] at hm
  exact hm

theorem unit_false {y : Fin (numVars t G)} (hy : [(y, false)] ∈ formula t G)
    (hT : Subfamily T (partialSolutions (extend (formula t G) Γ) k))
    {C : Finset (Fin (numVars t G + m))} {u : Partial C} (hu : T C u)
    (hyC : Fin.castAddEmb m y ∈ C) : u ⟨_, hyC⟩ = false := by
  obtain ⟨l, hl, hsl⟩ := (hT C u hu).2 _ (clause_mem_extend Γ _ hy) (by
    intro l hl
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
    subst hl
    exact hyC)
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
  subst hl
  exact hsl

theorem exists_refuting_run (hk : 3 ≤ k) (ht : 1 ≤ t) (Γ : CNF (numVars t G + m)) :
    ∃ (T : Family (numVars t G + m)) (q : ℕ),
      TestRun k (rounds (extend (formula t G) Γ) k 0) T q q ∧ Vanishes T ∧
        q ≤ (t - 1) * N + 1 := by
  have levels : ∀ j, j + 1 ≤ t → ∃ (T : Family (numVars t G + m)) (q : ℕ),
      TestRun k (rounds (extend (formula t G) Γ) k 0) T q q ∧ q ≤ j * N ∧
        Subfamily T (partialSolutions (extend (formula t G) Γ) k) ∧ Consistent k T ∧
        FlagsForced G T (j + 1) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨_, 0, TestRun.start, Nat.zero_le _,
        fun U s h => closure_sub k _ U s h,
        rounds_consistent _ k 0, fun i v x h1 h2 _ => absurd h2 (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨T, q, hr, hq, hs, hc, hF⟩ := ih (by omega)
      obtain ⟨T', q', hr', hq', hs', hc', hF'⟩ := level_step hk hr hs hc ⟨j, by omega⟩ hF
      have e : (j + 1) * N = j * N + N := by ring
      exact ⟨T', q', hr', by omega, hs', hc', hF'⟩
  obtain ⟨T, q, hr, hq, hs, hc, hF⟩ := levels (t - 1) (by omega)
  have hF' : FlagsForced G T t := by
    have e : t - 1 + 1 = t := by omega
    rw [e] at hF
    exact hF
  by_cases hv : Vanishes T
  · exact ⟨T, q, hr, hv, by omega⟩
  obtain ⟨y, hy⟩ := exists_unit_last t G
  have hext : ∀ {T' : Family (numVars t G + m)}, Consistent k T' → (∃ U u, T' U u) →
      ∃ u, T' (insert (Fin.castAddEmb m y) ∅) u := by
    rintro T' hc' ⟨U, u, hu⟩
    have h0 := hc'.1 _ _ (Finset.empty_subset U) u hu
    obtain ⟨u', hu', -⟩ := hc'.2 _ _ h0 (by rw [Finset.card_empty]; omega) (Fin.castAddEmb m y)
    exact ⟨u', hu'⟩
  have hne : ∃ U u, T U u := by
    by_contra h
    exact hv fun U u hu => h ⟨U, u, hu⟩
  obtain ⟨s₀, hs₀⟩ := hext hc hne
  refine ⟨_, q + 1, TestRun.fail _ _ hr hs₀ (not_extendable_last hk ht hs hF' hs₀), ?_,
    by omega⟩
  intro U u hu
  obtain ⟨u', hu'⟩ := hext (closure_consistent k _) ⟨U, u, hu⟩
  have hu'' := closure_sub k _ _ _ hu'
  apply hu''.2
  have hzz : Fin.castAddEmb m y ∈ insert (Fin.castAddEmb m y) (∅ : Finset (Fin _)) :=
    Finset.mem_insert_self _ ∅
  have e : u' = s₀ := by
    funext w
    obtain ⟨w, hw⟩ := w
    have hw' : w = Fin.castAddEmb m y := by simpa using hw
    subst hw'
    exact (unit_false hy hs hu''.1 hzz).trans (unit_false hy hs hs₀ hzz).symm
  rw [e]

end Upper

end B0054
