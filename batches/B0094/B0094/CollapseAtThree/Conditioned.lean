module

public import B0094.CollapseAtThree.Implications
public import B0094.CollapseAtThree.TableBalance
public import B0094.CollapseAtThree.Definitions

@[expose] public section

namespace B0094
open B0053

section General

variable {n : ℕ} {r : System n}

theorem mem_pair_left {α : Type*} [DecidableEq α] (a b : α) : a ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_self _ _

theorem mem_pair_right {α : Type*} [DecidableEq α] (a b : α) : b ∈ ({a, b} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem mem_triple_one {α : Type*} [DecidableEq α] (a b c : α) : a ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_self _ _

theorem mem_triple_two {α : Type*} [DecidableEq α] (a b c : α) : b ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem mem_triple_three {α : Type*} [DecidableEq α] (a b c : α) :
    c ∈ ({a, b, c} : Finset α) :=
  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem card_pair_le (a b : Fin n) : ({a, b} : Finset (Fin n)).card ≤ 3 :=
  Finset.card_le_two.trans (by norm_num)

theorem clause_one {F : CNF n} {S : Family n} (hF : ∀ U s, S U s → PartialSatisfies F U s)
    {U : Finset (Fin n)} {s : Partial U} (hs : S U s) {l : Fin n × Bool} (hc : [l] ∈ F)
    (hl : l.1 ∈ U) : valueAt s l.1 = l.2 := by
  obtain ⟨x, hx, h⟩ := clause_valueAt hF hs hc (by simpa using hl)
  rw [List.mem_singleton] at hx
  subst hx
  exact h

theorem clause_two {F : CNF n} {S : Family n} (hF : ∀ U s, S U s → PartialSatisfies F U s)
    {U : Finset (Fin n)} {s : Partial U} (hs : S U s) {l1 l2 : Fin n × Bool}
    (hc : [l1, l2] ∈ F) (h1 : l1.1 ∈ U) (h2 : l2.1 ∈ U) :
    valueAt s l1.1 = l1.2 ∨ valueAt s l2.1 = l2.2 := by
  have hcov : ∀ l ∈ [l1, l2], l.1 ∈ U := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    exacts [h1, h2]
  obtain ⟨x, hx, h⟩ := clause_valueAt hF hs hc hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  exacts [Or.inl h, Or.inr h]

theorem clause_three {F : CNF n} {S : Family n} (hF : ∀ U s, S U s → PartialSatisfies F U s)
    {U : Finset (Fin n)} {s : Partial U} (hs : S U s) {l1 l2 l3 : Fin n × Bool}
    (hc : [l1, l2, l3] ∈ F) (h1 : l1.1 ∈ U) (h2 : l2.1 ∈ U) (h3 : l3.1 ∈ U) :
    valueAt s l1.1 = l1.2 ∨ valueAt s l2.1 = l2.2 ∨ valueAt s l3.1 = l3.2 := by
  have hcov : ∀ l ∈ [l1, l2, l3], l.1 ∈ U := by
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    exacts [h1, h2, h3]
  obtain ⟨x, hx, h⟩ := clause_valueAt hF hs hc hcov
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem equal_bits {v1 v2 b1 b2 : Bool} (c1 : v2 = !b2 ∨ v1 = b1) (c2 : v1 = !b1 ∨ v2 = b2) :
    decide (v1 = b1) = decide (v2 = b2) := by
  cases v1 <;> cases v2 <;> cases b1 <;> cases b2 <;> simp_all

theorem conjunction_bits {vc v1 v2 b1 b2 : Bool} (c1 : vc = false ∨ v1 = b1)
    (c2 : vc = false ∨ v2 = b2) (c3 : vc = true ∨ v1 = !b1 ∨ v2 = !b2) :
    vc = (decide (v1 = b1) && decide (v2 = b2)) := by
  cases vc <;> cases v1 <;> cases v2 <;> cases b1 <;> cases b2 <;> simp_all

theorem sum_sumSite (hr : Compatible 3 r) {U V : Finset (Fin n)} (h : U ⊆ V) (hV : V.card ≤ 3)
    (F : (Fin n → Bool) → ℤ)
    (hF : ∀ g g' : Fin n → Bool, (∀ y ∈ U, g y = g' y) → F g = F g') :
    ∑ s : Partial V, r V s * F (valueAt s) = ∑ s : Partial U, r U s * F (valueAt s) := by
  rw [← hr U V h hV, sum_marginal_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF (valueAt (restrict h s)) (valueAt s) fun y hy => valueAt_restrict h s hy]

theorem sum_congr_support {S : Family n} (hs : Supported S r) {V : Finset (Fin n)}
    (F F' : Partial V → ℤ) (h : ∀ s, S V s → F s = F' s) :
    ∑ s : Partial V, r V s * F s = ∑ s : Partial V, r V s * F' s :=
  Finset.sum_congr rfl fun s _ => by
    by_cases h0 : r V s = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [h s (hs V s h0)]

theorem moment_sum_of_clauses {F : CNF n} {S : Family n}
    (hF : ∀ U s, S U s → PartialSatisfies F U s) (hs : Supported S r) (hr : Compatible 3 r)
    {x y z : Fin n}
    (hcl : ∀ cl ∈ (Constraint.sum (x, true) (y, true) (z, true)).clauses, cl ∈ F) :
    moment r x = moment r y + moment r z := by
  have hV : ({x, y, z} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  rw [moment_eq_sum hr hV (mem_triple_one x y z), moment_eq_sum hr hV (mem_triple_two x y z),
    moment_eq_sum hr hV (mem_triple_three x y z), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h0 : r {x, y, z} s = 0
  · simp [h0]
  · have hS := hs _ _ h0
    have c1 := clause_two hF hS (hcl _ (by simp [Constraint.clauses]) : [neg (y, true),
      (x, true)] ∈ F) (mem_triple_two x y z) (mem_triple_one x y z)
    have c2 := clause_two hF hS (hcl _ (by simp [Constraint.clauses]) : [neg (z, true),
      (x, true)] ∈ F) (mem_triple_three x y z) (mem_triple_one x y z)
    have c3 := clause_two hF hS (hcl _ (by simp [Constraint.clauses]) : [neg (y, true),
      neg (z, true)] ∈ F) (mem_triple_two x y z) (mem_triple_three x y z)
    have c4 := clause_three hF hS (hcl _ (by simp [Constraint.clauses]) : [neg (x, true),
      (y, true), (z, true)] ∈ F) (mem_triple_one x y z) (mem_triple_two x y z)
      (mem_triple_three x y z)
    simp only [neg] at c1 c2 c3 c4
    have e := bits_sum _ true _ true _ true c1 c2 c3 c4
    simp only [Bool.decide_eq_true] at e
    rw [e, mul_add]

def conditionalMoment (r : System n) (A : Fin n) (l : Fin n × Bool) : ℤ :=
  ∑ s : Partial ({A, l.1} : Finset (Fin n)), r {A, l.1} s *
    (bitValue ℤ (valueAt s A) * bitValue ℤ (decide (valueAt s l.1 = l.2)))

theorem conditionalMoment_eq (hr : Compatible 3 r) {A : Fin n} {l : Fin n × Bool}
    {V : Finset (Fin n)} (hV : V.card ≤ 3) (hA : A ∈ V) (hl : l.1 ∈ V) :
    conditionalMoment r A l = ∑ s : Partial V, r V s *
      (bitValue ℤ (valueAt s A) * bitValue ℤ (decide (valueAt s l.1 = l.2))) :=
  (sum_sumSite hr (Finset.insert_subset_iff.2 ⟨hA, Finset.singleton_subset_iff.2 hl⟩) hV
    (fun g => bitValue ℤ (g A) * bitValue ℤ (decide (g l.1 = l.2)))
    (fun g g' h => by rw [h A (mem_pair_left _ _), h l.1 (mem_pair_right _ _)])).symm

theorem conditionalMoment_const {S : Family n} (hr : Compatible 3 r) (hs : Supported S r)
    {A : Fin n} (hA1 : moment r A = 1) {l : Fin n × Bool} {V : Finset (Fin n)} (hV : V.card ≤ 3)
    (hA : A ∈ V) (hl : l.1 ∈ V) {b : Bool}
    (h : ∀ s : Partial V, S V s → valueAt s A = true → decide (valueAt s l.1 = l.2) = b) :
    conditionalMoment r A l = bitValue ℤ b := by
  rw [conditionalMoment_eq hr hV hA hl]
  calc ∑ s : Partial V, r V s *
        (bitValue ℤ (valueAt s A) * bitValue ℤ (decide (valueAt s l.1 = l.2)))
      = ∑ s : Partial V, r V s * (bitValue ℤ (valueAt s A) * bitValue ℤ b) :=
        sum_congr_support hs _ _ fun s hsS => by
          cases hsA : valueAt s A
          · simp [bitValue]
          · rw [h s hsS hsA]
    _ = (∑ s : Partial V, r V s * bitValue ℤ (valueAt s A)) * bitValue ℤ b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = bitValue ℤ b := by rw [← moment_eq_sum hr hV hA, hA1, one_mul]

theorem conditionalMoment_congr {S : Family n} (hr : Compatible 3 r) (hs : Supported S r)
    {A : Fin n} {l l' : Fin n × Bool} {V : Finset (Fin n)} (hV : V.card ≤ 3) (hA : A ∈ V)
    (hl : l.1 ∈ V) (hl' : l'.1 ∈ V)
    (h : ∀ s : Partial V, S V s → valueAt s A = true →
      decide (valueAt s l.1 = l.2) = decide (valueAt s l'.1 = l'.2)) :
    conditionalMoment r A l = conditionalMoment r A l' := by
  rw [conditionalMoment_eq hr hV hA hl, conditionalMoment_eq hr hV hA hl']
  exact sum_congr_support hs _ _ fun s hsS => by
    cases hsA : valueAt s A
    · simp [bitValue]
    · rw [h s hsS hsA]

theorem conditionalMoment_neg (hr : Compatible 3 r) {A : Fin n} (hA1 : moment r A = 1)
    (l : Fin n × Bool) : conditionalMoment r A (neg l) = 1 - conditionalMoment r A l := by
  obtain ⟨y, b⟩ := l
  have hV := card_pair_le A y
  rw [conditionalMoment_eq hr hV (mem_pair_left A y) (l := neg (y, b)) (mem_pair_right A y),
    conditionalMoment_eq hr hV (mem_pair_left A y) (l := (y, b)) (mem_pair_right A y)]
  rw [moment_eq_sum hr hV (mem_pair_left A y)] at hA1
  rw [← hA1, ← Finset.sum_sub_distrib]
  have key : ∀ (a v c : Bool) (R : ℤ), R * (bitValue ℤ a * bitValue ℤ (decide (v = !c))) =
      R * bitValue ℤ a - R * (bitValue ℤ a * bitValue ℤ (decide (v = c))) := by
    intro a v c R
    cases a <;> cases v <;> cases c <;> simp [bitValue]
  exact Finset.sum_congr rfl fun s _ => key _ _ _ _

end General

variable {t N : ℕ} {G : CycleUnion N}

structure ConditionedSolution (S : Family (numVars t G + numNew t G))
    (r : System (numVars t G + numNew t G)) (A : Fin (numVars t G + numNew t G)) : Prop where
  consistent : Consistent 3 S
  sat : ∀ U s, S U s → PartialSatisfies (Extended t G) U s
  supported : Supported S r
  compatible : Compatible 3 r
  top : moment r A = 1

noncomputable def conditionalBaseMoment (G : CycleUnion N) (r : System (numVars t G + numNew t G))
    (A : Fin (numVars t G + numNew t G)) (c : BaseVar t N) : ℤ := by
  classical
  exact if h : c ∈ allVars t G then
    conditionalMoment r A (originalVar (varIndex t G (.inr (.inr ⟨c, h⟩))), true) else 0

variable {S : Family (numVars t G + numNew t G)} {r : System (numVars t G + numNew t G)}
  {A : Fin (numVars t G + numNew t G)}

theorem conditionalBaseMoment_eq (c : BaseVar t N) (h : c ∈ allVars t G) :
    conditionalBaseMoment G r A c =
      conditionalMoment r A (originalVar (varIndex t G (.inr (.inr ⟨c, h⟩))), true) := by
  unfold conditionalBaseMoment
  rw [dite_eq_left h]

theorem conditionalMoment_copy (hc : ConditionedSolution S r A) (x : Copy t G) (b : Bool) :
    conditionalMoment r A (originalVar (varIndex t G (.inl x)), b) =
      literalMoment (conditionalBaseMoment G r A) (x.2.1, b) := by
  have htrue : conditionalMoment r A (originalVar (varIndex t G (.inl x)), true) =
      conditionalBaseMoment G r A x.2.1 := by
    rw [conditionalBaseMoment_eq _ (mem_allVars x)]
    have hsame := (node_sameValue hc.consistent hc.sat (mem_allVars x) _ x rfl rfl).1
    refine conditionalMoment_congr hc.compatible hc.supported Finset.card_le_three
      (mem_triple_one A (originalVar (varIndex t G (.inl x)))
        (originalVar (varIndex t G (.inr (.inr ⟨x.2.1, mem_allVars x⟩)))))
      (mem_triple_two _ _ _) (mem_triple_three _ _ _) fun s hsS _ => ?_
    rw [hsame _ s hsS (mem_triple_three _ _ _) (mem_triple_two _ _ _)]
  cases b
  · show _ = 1 - conditionalBaseMoment G r A x.2.1
    rw [← htrue]
    exact conditionalMoment_neg hc.compatible hc.top (originalVar (varIndex t G (.inl x)), true)
  · exact htrue

theorem conditionalMoment_copyLit (hc : ConditionedSolution S r A) {q : Fin (blocks t G).length}
    {l : BaseVar t N × Bool} (h : l.1 ∈ blockVars (block t G q)) :
    conditionalMoment r A (originalLit (copyLit q l h)) =
      literalMoment (conditionalBaseMoment G r A) l :=
  conditionalMoment_copy hc ⟨q, l.1, h⟩ l.2

theorem conditional_unit (hc : ConditionedSolution S r A) {l : BaseVar t N × Bool}
    (hK : [[l]] ∈ blocks t G) : literalMoment (conditionalBaseMoment G r A) l = 1 := by
  obtain ⟨q, hq⟩ := exists_block hK
  have hcl : [l] ∈ block t G q := by
    rw [hq]
    exact List.mem_singleton_self _
  have hm : l.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem hcl (List.mem_singleton_self _)
  have hf : [originalLit (copyLit q l hm)] ∈ Extended t G :=
    mem_extend_original (unit_mem_formula hcl)
  rw [← conditionalMoment_copyLit hc hm]
  exact conditionalMoment_const hc.compatible hc.supported hc.top (b := true) (card_pair_le _ _)
    (mem_pair_left _ _) (mem_pair_right _ _) fun s hsS _ => by
      rw [clause_one hc.sat hsS hf (mem_pair_right _ _)]
      simp

theorem conditional_equal (hc : ConditionedSolution S r A) {p a : BaseVar t N × Bool}
    (hK : (Constraint.equal p a).clauses ∈ blocks t G) :
    literalMoment (conditionalBaseMoment G r A) p =
      literalMoment (conditionalBaseMoment G r A) a := by
  obtain ⟨q, hq⟩ := exists_block hK
  have h1 : [neg a, p] ∈ block t G q := by
    rw [hq]
    simp [Constraint.clauses]
  have h2 : [neg p, a] ∈ block t G q := by
    rw [hq]
    simp [Constraint.clauses]
  have hp : p.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem h1 (by simp)
  have ha : a.1 ∈ blockVars (block t G q) := mem_blockVars_of_mem h2 (by simp)
  have f1 : [neg (originalLit (copyLit q a ha)), originalLit (copyLit q p hp)] ∈
      Extended t G := mem_extend_original (pair_mem_formula h1)
  have f2 : [neg (originalLit (copyLit q p hp)), originalLit (copyLit q a ha)] ∈
      Extended t G := mem_extend_original (pair_mem_formula h2)
  rw [← conditionalMoment_copyLit hc hp, ← conditionalMoment_copyLit hc ha]
  refine conditionalMoment_congr hc.compatible hc.supported Finset.card_le_three
    (mem_triple_one A (originalLit (copyLit q p hp)).1 (originalLit (copyLit q a ha)).1)
    (mem_triple_two _ _ _) (mem_triple_three _ _ _) fun s hsS _ => ?_
  have c1 := clause_two hc.sat hsS f1 (mem_triple_three _ _ _) (mem_triple_two _ _ _)
  have c2 := clause_two hc.sat hsS f2 (mem_triple_two _ _ _) (mem_triple_three _ _ _)
  simp only [neg] at c1 c2
  exact equal_bits c1 c2

theorem conditional_guard (hc : ConditionedSolution S r A) {τ : Table t N} {σ : FlowVar t N → ℕ}
    (hσ : σ ∈ flagZeroRows G τ)
    (himp : ∀ x : Copy t G, x.2.1 = .flag τ.1.castSucc τ.2.2 →
      Implies S (A, true) (originalVar (varIndex t G (.inl x)), true)) :
    conditionalBaseMoment G r A (.select τ σ) = 0 := by
  obtain ⟨q, hq⟩ := exists_block (selectorClause_mem_blocks hσ)
  have hcl : [(BaseVar.select τ σ, false), (BaseVar.flag τ.1.castSucc τ.2.2, false)] ∈
      block t G q := by
    rw [hq]
    exact List.mem_singleton_self _
  have hs' : (BaseVar.select τ σ, false).1 ∈ blockVars (block t G q) :=
    mem_blockVars_of_mem hcl (by simp)
  have hf' : (BaseVar.flag τ.1.castSucc τ.2.2, false).1 ∈ blockVars (block t G q) :=
    mem_blockVars_of_mem hcl (by simp)
  have f : [originalLit (copyLit q _ hs'), originalLit (copyLit q _ hf')] ∈ Extended t G :=
    mem_extend_original (pair_mem_formula hcl)
  have e := conditionalMoment_copy hc ⟨q, .select τ σ, hs'⟩ true
  have hzero :
      conditionalMoment r A (originalVar (varIndex t G (.inl ⟨q, .select τ σ, hs'⟩)), true) =
        bitValue ℤ false := by
    refine conditionalMoment_const hc.compatible hc.supported hc.top (b := false)
      (l := (originalVar (varIndex t G (.inl ⟨q, .select τ σ, hs'⟩)), true)) Finset.card_le_three
      (mem_triple_one A (originalLit (copyLit q _ hs')).1 (originalLit (copyLit q _ hf')).1)
      (mem_triple_two _ _ _) fun s hsS hsA => ?_
    have hfl := himp ⟨q, _, hf'⟩ rfl _ s hsS (mem_triple_one _ _ _) (mem_triple_three _ _ _) hsA
    have c := clause_two hc.sat hsS f (mem_triple_two _ _ _) (mem_triple_three _ _ _)
    have hfl' : valueAt s (originalLit (copyLit q _ hf')).1 = true := hfl
    rw [hfl'] at c
    simp only [copyLit, originalLit] at c
    simp only [Bool.true_eq_false, or_false] at c
    have c' : valueAt s (originalVar (varIndex t G (.inl ⟨q, .select τ σ, hs'⟩))) = false := c
    simp [c']
  rw [hzero] at e
  simpa [literalMoment, bitValue] using e.symm

theorem conditional_sum (w : SumSite t G) (hc : ConditionedSolution S r (topGate G w.1.1 w.1.2.1)) :
    literalMoment (conditionalBaseMoment G r (topGate G w.1.1 w.1.2.1)) (sumP w) =
      literalMoment (conditionalBaseMoment G r (topGate G w.1.1 w.1.2.1)) (sumA w) +
        literalMoment (conditionalBaseMoment G r (topGate G w.1.1 w.1.2.1)) (sumB w) := by
  have hprod : ∀ ℓ : Fin 3, moment r (productVar w ℓ) =
      conditionalMoment r (topGate G w.1.1 w.1.2.1) (originalLit (sumSiteLit w ℓ)) := by
    intro ℓ
    have hV : ({productVar w ℓ, topGate G w.1.1 w.1.2.1, (originalLit (sumSiteLit w ℓ)).1} :
        Finset _).card ≤ 3 := Finset.card_le_three
    rw [moment_eq_sum hc.compatible hV (mem_triple_one _ _ _),
      conditionalMoment_eq hc.compatible hV (mem_triple_two _ _ _) (mem_triple_three _ _ _)]
    refine sum_congr_support hc.supported _ _ fun s hsS => ?_
    have c1 := clause_two hc.sat hsS (product_mem w ℓ List.mem_cons_self)
      (mem_triple_one _ _ _) (mem_triple_two _ _ _)
    have c2 := clause_two hc.sat hsS (product_mem w ℓ (List.mem_cons_of_mem _ List.mem_cons_self))
      (mem_triple_one _ _ _) (mem_triple_three _ _ _)
    have c3 := clause_three hc.sat hsS (product_mem w ℓ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (mem_triple_one _ _ _)
      (mem_triple_two _ _ _) (mem_triple_three _ _ _)
    simp only [neg] at c1 c2 c3
    rw [conjunction_bits c1 c2 c3]
    have key : ∀ (a d : Bool), bitValue ℤ (decide (a = true) && d) =
        bitValue ℤ a * bitValue ℤ d := by
      intro a d
      cases a <;> cases d <;> simp [bitValue]
    exact key _ _
  have hsum := moment_sum_of_clauses hc.sat hc.supported hc.compatible
    (x := productVar w 0) (y := productVar w 1) (z := productVar w 2)
    fun cl hcl => productSum_mem w hcl
  rw [hprod, hprod, hprod, sumSiteLit_zero, sumSiteLit_one, sumSiteLit_two] at hsum
  rw [← conditionalMoment_copyLit hc, ← conditionalMoment_copyLit hc,
    ← conditionalMoment_copyLit hc]
  exact hsum

theorem tableMoments {i : Fin t} {j : Fin N}
    (hc : ConditionedSolution S r (topGate G i j)) :
    TableMoments G i j (conditionalBaseMoment G r (topGate G i j)) where
  unit v l h := conditional_unit hc (table_mem_blocks h)
  equal v p a h := conditional_equal hc (table_mem_blocks h)
  sum v p a b h := by
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := exists_sumSite h
    have hc' : ConditionedSolution S r (topGate G w.1.1 w.1.2.1) := by
      rw [hw]
      exact hc
    have e := conditional_sum w hc'
    rw [hw] at e
    exact e
  flagZero v σ hσ := conditional_guard hc hσ fun x hx =>
    top_implies_copy hc.consistent hc.sat i j v x hx

end B0094
