module

public import B0094.CollapseAtThree.Extension

@[expose] public section

namespace B0094
open B0053

section General

variable {n : ℕ}

def Implies (S : Family n) (l l' : Fin n × Bool) : Prop :=
  ∀ U s, S U s → l.1 ∈ U → l'.1 ∈ U → valueAt s l.1 = l.2 → valueAt s l'.1 = l'.2

def SameValue (S : Family n) (y z : Fin n) : Prop :=
  ∀ U s, S U s → y ∈ U → z ∈ U → valueAt s y = valueAt s z

theorem clause_valueAt {F : CNF n} {S : Family n} (hF : ∀ U s, S U s → PartialSatisfies F U s)
    {U : Finset (Fin n)} {s : Partial U} (hs : S U s) {c : Clause n} (hc : c ∈ F)
    (hcov : ∀ l ∈ c, l.1 ∈ U) : ∃ l ∈ c, valueAt s l.1 = l.2 := by
  obtain ⟨l, hl, h⟩ := hF U s hs c hc hcov
  refine ⟨l, hl, ?_⟩
  rw [valueAt_mem _ (hcov l hl)]
  exact h

theorem implies_refl (S : Family n) (l : Fin n × Bool) : Implies S l l :=
  fun _ _ _ _ _ h => h

theorem implies_of_clause {F : CNF n} {S : Family n}
    (hF : ∀ U s, S U s → PartialSatisfies F U s) {l l' : Fin n × Bool}
    (hc : [neg l, l'] ∈ F) : Implies S l l' := by
  obtain ⟨y, b⟩ := l
  intro U s hs h1 h2 hv
  have hcov : ∀ x ∈ [neg (y, b), l'], x.1 ∈ U := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [h1, h2]
  obtain ⟨x, hx, h⟩ := clause_valueAt hF hs hc hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [neg] at h hv
    rw [hv] at h
    cases b <;> simp at h
  · exact h

theorem implies_trans {S : Family n} (hS : Consistent 3 S) {l l' l'' : Fin n × Bool}
    (h1 : Implies S l l') (h2 : Implies S l' l'') : Implies S l l'' := by
  intro U s hs hU hU'' hv
  have hV : ({l.1, l''.1} : Finset (Fin n)) ⊆ U := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    exacts [hU, hU'']
  have hs0 := hS.1 _ _ hV s hs
  have hW : ({l.1, l''.1} : Finset (Fin n)) ⊆ insert l'.1 {l.1, l''.1} :=
    Finset.subset_insert _ _
  obtain ⟨s1, hs1, hr⟩ := exists_extension hS.2 hW Finset.card_le_three hs0
  have m1 : l.1 ∈ ({l.1, l''.1} : Finset (Fin n)) := by simp
  have m2 : l''.1 ∈ ({l.1, l''.1} : Finset (Fin n)) := by simp
  have e1 : valueAt s1 l.1 = valueAt s l.1 := by
    rw [← valueAt_restrict hW s1 m1, hr, valueAt_restrict hV s m1]
  have e2 : valueAt s1 l''.1 = valueAt s l''.1 := by
    rw [← valueAt_restrict hW s1 m2, hr, valueAt_restrict hV s m2]
  rw [← e2]
  exact h2 _ s1 hs1 (Finset.mem_insert_self _ _) (hW m2)
    (h1 _ s1 hs1 (hW m1) (Finset.mem_insert_self _ _) (e1.trans hv))

theorem sameValue_of_implies {S : Family n} {y z : Fin n} (h1 : Implies S (y, true) (z, true))
    (h2 : Implies S (z, true) (y, true)) : SameValue S y z := by
  intro U s hs hy hz
  cases hvy : valueAt s y <;> cases hvz : valueAt s z
  · rfl
  · have e := h2 U s hs hz hy hvz
    rw [hvy] at e
    exact absurd e Bool.false_ne_true
  · have e := h1 U s hs hy hz hvy
    rw [hvz] at e
    exact absurd e Bool.false_ne_true
  · rfl

theorem implies_of_sameValue {S : Family n} {y z : Fin n} (h : SameValue S y z) (b : Bool) :
    Implies S (y, b) (z, b) := by
  intro U s hs hy hz hv
  rw [← h U s hs hy hz]
  exact hv

theorem sameValue_symm {S : Family n} {y z : Fin n} (h : SameValue S y z) : SameValue S z y :=
  fun U s hs hz hy => (h U s hs hy hz).symm

theorem sameValue_trans {S : Family n} (hS : Consistent 3 S) {x y z : Fin n}
    (h1 : SameValue S x y) (h2 : SameValue S y z) : SameValue S x z :=
  sameValue_of_implies (implies_trans hS (implies_of_sameValue h1 true)
      (implies_of_sameValue h2 true))
    (implies_trans hS (implies_of_sameValue (sameValue_symm h2) true)
      (implies_of_sameValue (sameValue_symm h1) true))

theorem sameValue_refl (S : Family n) (y : Fin n) : SameValue S y y :=
  fun _ _ _ _ _ => rfl

theorem false_of_implies {S : Family n} (hS : Consistent 3 S) {y : Fin n} {l : Fin n × Bool}
    (h1 : Implies S (y, true) l) (h2 : Implies S (y, true) (neg l)) {U : Finset (Fin n)}
    {s : Partial U} (hs : S U s) (hy : y ∈ U) : valueAt s y = false := by
  cases hv : valueAt s y
  · rfl
  · exfalso
    have hV : ({y} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.2 hy
    have hs0 := hS.1 _ _ hV s hs
    have hW : ({y} : Finset (Fin n)) ⊆ insert l.1 {y} := Finset.subset_insert _ _
    obtain ⟨s1, hs1, hr⟩ := exists_extension hS.2 hW
      ((Finset.card_insert_le _ _).trans (by simp)) hs0
    have m : y ∈ ({y} : Finset (Fin n)) := Finset.mem_singleton_self y
    have e : valueAt s1 y = true := by
      rw [← valueAt_restrict hW s1 m, hr, valueAt_restrict hV s m, hv]
    have a1 := h1 _ s1 hs1 (hW m) (Finset.mem_insert_self _ _) e
    have a2 := h2 _ s1 hs1 (hW m) (Finset.mem_insert_self _ _) e
    obtain ⟨z, b⟩ := l
    simp only [neg] at a1 a2
    rw [a1] at a2
    cases b <;> simp at a2

end General

variable {t N : ℕ} {G : CycleUnion N}

noncomputable abbrev Extended (t : ℕ) (G : CycleUnion N) := extend (formula t G) (extension t G)

variable {S : Family (numVars t G + numNew t G)}

theorem implies_original (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s)
    {l l' : Fin (numVars t G) × Bool} (hc : [neg l, l'] ∈ formula t G) :
    Implies S (originalLit l) (originalLit l') :=
  implies_of_clause hF (mem_extend_original hc)

theorem implies_new (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s)
    {l l' : Fin (numVars t G + numNew t G) × Bool} (hc : [neg l, l'] ∈ extension t G) :
    Implies S l l' :=
  implies_of_clause hF (mem_extend_new hc)

theorem sameValue_of_equivalenceClauses (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (x : Copy t G) :
    SameValue S (originalVar (varIndex t G (previous x))) (originalVar (varIndex t G (.inl x))) ∧
      SameValue S (originalVar (varIndex t G (.inl x)))
        (originalVar (varIndex t G (.inr (.inl x)))) := by
  have c1 : Implies S (originalVar (varIndex t G (previous x)), true)
      (originalVar (varIndex t G (.inl x)), true) :=
    implies_original (l := (varIndex t G (previous x), true))
      (l' := (varIndex t G (.inl x), true)) hF
      (equivalenceClause_mem x (cl := [(previous x, false), (.inl x, true)])
        (by simp [equivalenceClauses]))
  have c2 : Implies S (originalVar (varIndex t G (.inl x)), true)
      (originalVar (varIndex t G (.inr (.inl x))), true) :=
    implies_original (l := (varIndex t G (.inl x), true))
      (l' := (varIndex t G (.inr (.inl x)), true)) hF
      (equivalenceClause_mem x (cl := [(.inl x, false), (.inr (.inl x), true)])
        (by simp [equivalenceClauses]))
  have c3 : Implies S (originalVar (varIndex t G (.inr (.inl x))), true)
      (originalVar (varIndex t G (previous x)), true) :=
    implies_original (l := (varIndex t G (.inr (.inl x)), true))
      (l' := (varIndex t G (previous x), true)) hF
      (equivalenceClause_mem x (cl := [(.inr (.inl x), false), (previous x, true)])
        (by simp [equivalenceClauses]))
  exact ⟨sameValue_of_implies c1 (implies_trans hS c2 c3),
    sameValue_of_implies c2 (implies_trans hS c3 c1)⟩

theorem node_sameValue (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) {c : BaseVar t N}
    (hc : c ∈ allVars t G) :
    ∀ (m : ℕ) (x : Copy t G), x.1.val = m → x.2.1 = c →
      SameValue S (originalVar (varIndex t G (.inr (.inr ⟨c, hc⟩))))
          (originalVar (varIndex t G (.inl x))) ∧
        SameValue S (originalVar (varIndex t G (.inr (.inr ⟨c, hc⟩))))
          (originalVar (varIndex t G (.inr (.inl x)))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hxc
    have hp : SameValue S (originalVar (varIndex t G (.inr (.inr ⟨c, hc⟩))))
        (originalVar (varIndex t G (previous x))) := by
      by_cases hb : (before x).Nonempty
      · rw [previous_eq_inl hb]
        have hlt := (mem_before.1 ((before x).max'_mem hb)).1
        exact (ih _ (by rw [← hx]; exact hlt) ⟨(before x).max' hb, x.2.1,
          (mem_before.1 ((before x).max'_mem hb)).2⟩ rfl hxc).2
      · rw [previous_eq_inr hb]
        subst hxc
        exact sameValue_refl _ _
    have h1 := sameValue_trans hS hp (sameValue_of_equivalenceClauses hS hF x).1
    exact ⟨h1, sameValue_trans hS h1 (sameValue_of_equivalenceClauses hS hF x).2⟩

theorem gate_step (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (i : Fin t)
    (j : Fin N) (k : Fin (inputs G i j).length) :
    Implies S (gateVar G i j k.succ, true) (gateVar G i j k.castSucc, true) ∧
      Implies S (gateVar G i j k.succ, true) (inputLit ((inputs G i j).get k)) := by
  refine ⟨implies_of_clause (l := (gateVar G i j k.succ, true)) hF
    (gateStep_mem i j k (by simp [conjunctionClauses, neg])), implies_of_clause
    (l := (gateVar G i j k.succ, true)) hF (gateStep_mem i j k (by simp [conjunctionClauses, neg]))⟩

theorem top_implies_gate (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (i : Fin t) (j : Fin N) :
    ∀ (d : ℕ) (k : Fin ((inputs G i j).length + 1)), k.val + d = (inputs G i j).length →
      Implies S (topGate G i j, true) (gateVar G i j k, true) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have e : k = Fin.last _ := Fin.ext (by simpa using hk)
    subst e
    exact implies_refl _ _
  | succ d ih =>
    intro k hk
    have hlt : k.val < (inputs G i j).length := by omega
    have e : k = (⟨k.val, hlt⟩ : Fin (inputs G i j).length).castSucc := Fin.ext rfl
    rw [e]
    exact implies_trans hS (ih _ (by simp; omega)) (gate_step hF i j ⟨k.val, hlt⟩).1

theorem top_implies_input (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (i : Fin t) (j : Fin N)
    (k : Fin (inputs G i j).length) :
    Implies S (topGate G i j, true) (inputLit ((inputs G i j).get k)) :=
  implies_trans hS (top_implies_gate hS hF i j ((inputs G i j).length - (k.val + 1)) k.succ
    (by have := k.isLt; simp only [Fin.val_succ]; omega)) (gate_step hF i j k).2

theorem top_implies_copy (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (i : Fin t) (j v : Fin N)
    (x : Copy t G) (hx : x.2.1 = .flag i.castSucc v) :
    Implies S (topGate G i j, true) (originalVar (varIndex t G (.inl x)), true) := by
  have hmem : BaseVar.flag i.castSucc v ∈ allVars t G := hx ▸ mem_allVars x
  have hrep : varIndex t G (.inr (.inr ⟨.flag i.castSucc v, hmem⟩)) ∈
      representatives G i.castSucc :=
    mem_representatives.2 ⟨v, representative_of_mem hmem⟩
  obtain ⟨k, hk⟩ := List.get_of_mem (inl_mem_inputs (j := j) hrep)
  have h1 := top_implies_input hS hF i j k
  rw [hk] at h1
  exact implies_trans hS h1
    (implies_of_sameValue (node_sameValue hS hF hmem _ x rfl hx).1 true)

end B0094
