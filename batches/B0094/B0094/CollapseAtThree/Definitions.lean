module

public import B0094.CollapseAtThree.Extension

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N}

theorem conjunction_sat {n : ℕ} (X : Fin n → Bool) (c : Fin n) (l1 l2 : Fin n × Bool)
    (h : X c = (decide (X l1.1 = l1.2) && decide (X l2.1 = l2.2))) :
    ∀ cl ∈ conjunctionClauses c l1 l2, ∃ l ∈ cl, X l.1 = l.2 := by
  obtain ⟨y1, b1⟩ := l1
  obtain ⟨y2, b2⟩ := l2
  intro cl hcl
  simp only [conjunctionClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl <;>
    simp only [neg, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left] <;>
    revert h <;> cases X c <;> cases X y1 <;> cases X y2 <;> cases b1 <;> cases b2 <;> simp

theorem truth_oriented {n : ℕ} (X : Fin n → Bool) (b : Bool) (l : Fin n × Bool) :
    X (oriented b l).1 = (oriented b l).2 ↔ decide (X l.1 = l.2) = b := by
  obtain ⟨y, c⟩ := l
  cases b <;> cases h : X y <;> cases c <;> simp [oriented, neg, h]

theorem allowed_of_not_excluded (u : Pattern) (h : ∀ v ∈ excluded, u ≠ v) :
    u = (false, false, false) ∨ u = (true, true, false) ∨ u = (true, false, true) := by
  obtain ⟨a, b, c⟩ := u
  cases a <;> cases b <;> cases c <;> simp_all [excluded]

theorem pairSum_left (bp ba bb : Bool) :
    (ba && !bb) = true ↔ decide ((bp, ba, bb) = (true, true, false)) = true ∨
      decide ((bp, ba, bb) = (false, true, false)) = true := by
  revert bp ba bb
  decide

theorem pairSum_right (bp ba bb : Bool) :
    (bp && !bb) = true ↔ decide ((bp, ba, bb) = (true, true, false)) = true ∨
      decide ((bp, ba, bb) = (true, false, false)) = true := by
  revert bp ba bb
  decide

theorem decide_disjoint (P : Pattern) {u v : Pattern} (huv : u ≠ v) :
    ¬ (decide (P = u) = true ∧ decide (P = v) = true) :=
  fun h => huv ((of_decide_eq_true h.1).symm.trans (of_decide_eq_true h.2))

noncomputable def assignment (x : Fin (numVars t G) → Bool) :
    Fin (numVars t G + numNew t G) → Bool :=
  Fin.append x fun j => newValue x ((newIndex t G).symm j)

theorem assignment_original (x : Fin (numVars t G) → Bool) (y : Fin (numVars t G)) :
    assignment x (originalVar y) = x y :=
  Fin.append_left _ _ y

theorem assignment_new (x : Fin (numVars t G) → Bool) (z : NewVar t G) :
    assignment x (newVar z) = newValue x z := by
  unfold assignment newVar
  rw [Fin.append_right, Equiv.symm_apply_apply]

theorem assignment_indicator (x : Fin (numVars t G) → Bool) (w : SumSite t G) (u : Pattern) :
    assignment x (indicatorVar w u) = indicatorValue x w u :=
  assignment_new x _

theorem assignment_pair (x : Fin (numVars t G) → Bool) (w : SumSite t G) (b : Bool) :
    assignment x (pairVar w b) = pairValue x w b :=
  assignment_new x _

theorem assignment_product (x : Fin (numVars t G) → Bool) (w : SumSite t G) (ℓ : Fin 3) :
    assignment x (productVar w ℓ) = (gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length &&
      bit x (sumSiteLit w ℓ)) :=
  assignment_new x _

theorem assignment_gate (x : Fin (numVars t G) → Bool) (i : Fin t) (j : Fin N)
    (k : Fin ((inputs G i j).length + 1)) :
    assignment x (gateVar G i j k) = gateValue x i j k.val :=
  assignment_new x _

theorem truth_original (x : Fin (numVars t G) → Bool) (l : Fin (numVars t G) × Bool) :
    decide (assignment x (originalLit l).1 = (originalLit l).2) = bit x l := by
  unfold originalLit bit
  rw [assignment_original]

theorem truth_neg_original (x : Fin (numVars t G) → Bool) (l : Fin (numVars t G) × Bool) :
    decide (assignment x (neg (originalLit l)).1 = (neg (originalLit l)).2) = !bit x l := by
  obtain ⟨y, c⟩ := l
  unfold originalLit bit neg
  rw [assignment_original]
  cases x y <;> cases c <;> rfl

theorem truth_inputLit (x : Fin (numVars t G) → Bool) (d : Input t G) :
    decide (assignment x (inputLit d).1 = (inputLit d).2) = inputValue x d := by
  rcases d with y | ⟨w, u⟩
  · simp only [inputLit, inputValue, assignment_original]
    cases x y <;> rfl
  · simp only [inputLit, inputValue, assignment_indicator]
    cases indicatorValue x w u <;> rfl

theorem sumSiteLit_zero (w : SumSite t G) : sumSiteLit w 0 = pLit w := rfl

theorem sumSiteLit_one (w : SumSite t G) : sumSiteLit w 1 = aLit w := rfl

theorem sumSiteLit_two (w : SumSite t G) : sumSiteLit w 2 = bLit w := rfl

theorem gateValue_zero (x : Fin (numVars t G) → Bool) (i : Fin t) (j : Fin N) :
    gateValue x i j 0 = true := by
  simp [gateValue]

theorem gateValue_succ (x : Fin (numVars t G) → Bool) (i : Fin t) (j : Fin N)
    (k : Fin (inputs G i j).length) :
    gateValue x i j (k.val + 1) = (gateValue x i j k.val &&
      inputValue x ((inputs G i j).get k)) := by
  unfold gateValue
  rw [List.take_add_one, List.all_append, List.getElem?_eq_getElem k.isLt]
  simp

theorem inputs_true_of_gate {x : Fin (numVars t G) → Bool} {i : Fin t} {j : Fin N}
    (h : gateValue x i j (inputs G i j).length = true) :
    ∀ d ∈ inputs G i j, inputValue x d = true := by
  unfold gateValue at h
  rw [List.take_length] at h
  exact List.all_eq_true.1 h

theorem pattern_allowed {x : Fin (numVars t G) → Bool} {w : SumSite t G}
    (h : gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length = true) :
    sumSitePattern x w = (false, false, false) ∨ sumSitePattern x w = (true, true, false) ∨
      sumSitePattern x w = (true, false, true) := by
  refine allowed_of_not_excluded _ fun u hu he => ?_
  have hd := inputs_true_of_gate h _ (inr_mem_inputs w hu)
  simp only [inputValue, indicatorValue, he, decide_true, Bool.not_true] at hd
  exact Bool.false_ne_true hd

theorem sumSiteClauses_sat (x : Fin (numVars t G) → Bool) (w : SumSite t G) :
    ∀ cl ∈ sumSiteClauses w, ∃ l ∈ cl, assignment x l.1 = l.2 := by
  intro cl hcl
  unfold sumSiteClauses at hcl
  simp only [List.mem_append] at hcl
  rcases hcl with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨u, -, h⟩ := List.mem_flatMap.1 h
    simp only [indicatorClauses, List.mem_cons, List.not_mem_nil, or_false] at h
    by_cases he : indicatorValue x w u = true
    · have hu : sumSitePattern x w = u := of_decide_eq_true he
      rcases h with rfl | rfl | rfl
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (truth_oriented _ _ _).2 ?_⟩
        rw [truth_original, ← hu]
        rfl
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (truth_oriented _ _ _).2 ?_⟩
        rw [truth_original, ← hu]
        rfl
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (truth_oriented _ _ _).2 ?_⟩
        rw [truth_original, ← hu]
        rfl
    · have he' : assignment x (indicatorVar w u) = false := by
        rw [assignment_indicator]
        simpa using he
      rcases h with rfl | rfl | rfl <;> exact ⟨_, List.mem_cons_self, he'⟩
  · refine conjunction_sat _ _ _ _ ?_ cl h
    rw [assignment_pair, truth_original, truth_neg_original]
    rfl
  · refine conjunction_sat _ _ _ _ ?_ cl h
    rw [assignment_pair, truth_original, truth_neg_original]
    rfl
  · refine sum_sat _ _ _ _ ?_ ?_ cl h <;>
      simp only [assignment_pair, assignment_indicator, pairValue, indicatorValue, sumSitePattern]
    · exact pairSum_left _ _ _
    · exact decide_disjoint _ (by decide)
  · refine sum_sat _ _ _ _ ?_ ?_ cl h <;>
      simp only [assignment_pair, assignment_indicator, pairValue, indicatorValue, sumSitePattern]
    · exact pairSum_right _ _ _
    · exact decide_disjoint _ (by decide)
  · obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.1 h
    refine conjunction_sat _ _ _ _ ?_ cl h
    rw [assignment_product, truth_original]
    unfold topGate
    rw [assignment_gate, Fin.val_last]
    cases gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length <;> rfl
  · have e : ∀ ℓ : Fin 3, (assignment x (productVar w ℓ) = true) ↔
        (gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length = true ∧
          bit x (sumSiteLit w ℓ) = true) := by
      intro ℓ
      rw [assignment_product, Bool.and_eq_true]
    refine sum_sat _ _ _ _ ?_ ?_ cl h
    · simp only [e, sumSiteLit_zero, sumSiteLit_one, sumSiteLit_two]
      by_cases hg : gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length = true
      · have ha := pattern_allowed hg
        simp only [sumSitePattern, Prod.mk.injEq] at ha
        rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [hg, h1, h2, h3]
      · simp [hg]
    · simp only [e, sumSiteLit_one, sumSiteLit_two]
      by_cases hg : gateValue x w.1.1 w.1.2.1 (inputs G w.1.1 w.1.2.1).length = true
      · have ha := pattern_allowed hg
        simp only [sumSitePattern, Prod.mk.injEq] at ha
        rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [hg, h2, h3]
      · simp [hg]

theorem gateClauses_sat (x : Fin (numVars t G) → Bool) (i : Fin t) (j : Fin N) :
    ∀ cl ∈ gateClauses G i j, ∃ l ∈ cl, assignment x l.1 = l.2 := by
  intro cl hcl
  rcases List.mem_cons.1 hcl with rfl | h
  · refine ⟨_, List.mem_cons_self, ?_⟩
    rw [assignment_gate]
    exact gateValue_zero x i j
  · obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h
    refine conjunction_sat _ _ _ _ ?_ cl h
    rw [assignment_gate, assignment_gate, truth_inputLit, Fin.val_succ, Fin.val_castSucc,
      gateValue_succ]
    cases gateValue x i j k.val <;> rfl

theorem extension_sat (x : Fin (numVars t G) → Bool) :
    Satisfies (assignment x) (extension t G) := by
  intro cl hcl
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨w, -, h⟩ := List.mem_flatMap.1 h
    exact sumSiteClauses_sat x w cl h
  · obtain ⟨i, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨j, -, h⟩ := List.mem_flatMap.1 h
    exact gateClauses_sat x i j cl h

theorem all_eq_all {α : Type*} (L : List α) (f g : α → Bool) (h : ∀ a ∈ L, f a = g a) :
    L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem bit_congr {x x' : Fin (numVars t G) → Bool} {l : Fin (numVars t G) × Bool}
    (h : x l.1 = x' l.1) : bit x l = bit x' l := by
  unfold bit
  rw [h]

theorem sumSitePattern_congr {x x' : Fin (numVars t G) → Bool} {w : SumSite t G}
    (h : ∀ y ∈ sumSiteSupport w, x y = x' y) : sumSitePattern x w = sumSitePattern x' w := by
  unfold sumSitePattern
  rw [bit_congr (h _ (by simp [sumSiteSupport])), bit_congr (h _ (by simp [sumSiteSupport])),
    bit_congr (h _ (by simp [sumSiteSupport]))]

theorem sumSiteSupport_sub {w : SumSite t G} :
    sumSiteSupport w ⊆ gateSupport G w.1.1 w.1.2.1 := by
  intro y hy
  unfold gateSupport
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨w, List.mem_toFinset.2 (mem_sumSitesOf w), hy⟩)

theorem gateValue_congr {x x' : Fin (numVars t G) → Bool} {i : Fin t} {j : Fin N}
    (h : ∀ y ∈ gateSupport G i j, x y = x' y) (k : ℕ) :
    gateValue x i j k = gateValue x' i j k := by
  unfold gateValue
  refine all_eq_all _ _ _ fun d hd => ?_
  rcases mem_inputs (List.mem_of_mem_take hd) with ⟨y, hy, rfl⟩ | ⟨w, u, hw, -, rfl⟩
  · exact h y (Finset.mem_union_left _ (List.mem_toFinset.2 hy))
  · simp only [inputValue, indicatorValue]
    rw [sumSitePattern_congr fun y hy => h y (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨w, List.mem_toFinset.2 hw, hy⟩))]

theorem newValue_congr {x x' : Fin (numVars t G) → Bool} (z : NewVar t G)
    (h : ∀ y ∈ support z, x y = x' y) : newValue x z = newValue x' z := by
  rcases z with ⟨w, u | b | ℓ⟩ | ⟨ij, k⟩
  · simp only [newValue, indicatorValue]
    rw [sumSitePattern_congr h]
  · cases b <;> simp only [newValue, pairValue] <;>
      rw [bit_congr (h _ (by simp [support, sumSiteSupport])),
        bit_congr (h _ (by simp [support, sumSiteSupport]))]
  · simp only [newValue]
    have hs : ∀ y ∈ gateSupport G w.1.1 w.1.2.1, x y = x' y := h
    rw [gateValue_congr hs]
    have hl : (sumSiteLit w ℓ).1 ∈ sumSiteSupport w := by
      fin_cases ℓ <;> simp [sumSiteSupport, sumSiteLit_zero, sumSiteLit_one, sumSiteLit_two]
    rw [bit_congr (hs _ (sumSiteSupport_sub hl))]
  · exact gateValue_congr h k.val

theorem card_sumSiteSupport_le (w : SumSite t G) : (sumSiteSupport w).card ≤ 3 :=
  Finset.card_le_three

theorem card_gateSupport_le (i : Fin t) (j : Fin N) :
    (gateSupport G i j).card ≤ 49153 * N := by
  unfold gateSupport
  have h1 : (representatives G i.castSucc).toFinset.card ≤ N := by
    refine (List.toFinset_card_le _).trans ?_
    unfold representatives
    exact (List.length_filterMap_le _ _).trans (by simp)
  have h2 : ((sumSitesOf G i j).toFinset.biUnion sumSiteSupport).card ≤ 3 * (N * 16384) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ w ∈ (sumSitesOf G i j).toFinset, (sumSiteSupport w).card
        ≤ ∑ _w ∈ (sumSitesOf G i j).toFinset, 3 :=
          Finset.sum_le_sum fun w _ => card_sumSiteSupport_le w
      _ = 3 * (sumSitesOf G i j).toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 3 * (N * 16384) := Nat.mul_le_mul_left _
          ((List.toFinset_card_le _).trans (length_sumSitesOf_le i j))
  have h3 := Finset.card_union_le (representatives G i.castSucc).toFinset
    ((sumSitesOf G i j).toFinset.biUnion sumSiteSupport)
  omega

theorem card_support_le (z : NewVar t G) : (support z).card ≤ 49153 * N := by
  have hN : 1 ≤ N := G.pos
  rcases z with ⟨w, u | b | ℓ⟩ | ⟨ij, k⟩
  · have := card_sumSiteSupport_le w
    simp only [support]
    omega
  · have := card_sumSiteSupport_le w
    simp only [support]
    omega
  · have := card_gateSupport_le (G := G) w.1.1 w.1.2.1
    simp only [support]
    omega
  · have := card_gateSupport_le (G := G) ij.1 ij.2
    simp only [support]
    omega

theorem length_inputs_le (i : Fin t) (j : Fin N) :
    (inputs G i j).length ≤ 81921 * N := by
  unfold inputs
  rw [List.length_append, List.length_map]
  have h1 : (representatives G i.castSucc).length ≤ N := by
    unfold representatives
    exact (List.length_filterMap_le _ _).trans (by simp)
  have h2 := length_flatMap_le (sumSitesOf G i j)
    (fun w => excluded.map fun u => (Sum.inr (w, u) : Input t G)) 5 (fun w _ => by
      simp [excluded])
  have h3 := length_sumSitesOf_le (G := G) i j
  have h4 : (sumSitesOf G i j).length * 5 ≤ N * 16384 * 5 := Nat.mul_le_mul_right _ h3
  omega

theorem numNew_le (t : ℕ) (G : CycleUnion N) : numNew t G ≤ 294914 * (t * N ^ 2) := by
  have hN : 1 ≤ N := G.pos
  unfold numNew
  rw [Fintype.card_sum, Fintype.card_prod]
  have hw := card_sumSite_le t G
  have hc : Fintype.card (Pattern ⊕ Bool ⊕ Fin 3) = 13 := by simp
  have hg : Fintype.card (GateVar t G) ≤ t * N * (81921 * N + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ ij : Fin t × Fin N, Fintype.card (Fin ((inputs G ij.1 ij.2).length + 1))
        ≤ ∑ _ij : Fin t × Fin N, (81921 * N + 1) := Finset.sum_le_sum fun ij _ => by
          rw [Fintype.card_fin]
          have := length_inputs_le (G := G) ij.1 ij.2
          omega
      _ = t * N * (81921 * N + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
  have hNN : t * N ≤ t * N ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N)
  have e1 : t * N * (81921 * N + 1) = 81921 * (t * N ^ 2) + t * N := by ring
  rw [hc]
  have e2 : Fintype.card (SumSite t G) * 13 ≤ 16384 * (t * N ^ 2) * 13 :=
    Nat.mul_le_mul_right _ hw
  omega

theorem extension_definitions (t : ℕ) (G : CycleUnion N) :
    BoundedDefinitions (numVars t G) (numNew t G) (49153 * N) (extension t G) :=
  ⟨fun j => support ((newIndex t G).symm j), fun j x => newValue x ((newIndex t G).symm j),
    fun _ => card_support_le _, fun _ _ _ h => newValue_congr _ h, fun x => extension_sat x⟩

end B0094
