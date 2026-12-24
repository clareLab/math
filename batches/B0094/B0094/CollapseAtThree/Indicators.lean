module

public import B0094.CollapseAtThree.Conditioned
public import B0053.UpperBound

@[expose] public section

namespace B0094
open B0053

section General

variable {n : ℕ} {r : System n}

theorem moment_conjunction {F : CNF n} {S : Family n}
    (hF : ∀ U s, S U s → PartialSatisfies F U s) (hs : Supported S r) (hr : Compatible 3 r)
    {c : Fin n} {l1 l2 : Fin n × Bool} (hcl : ∀ cl ∈ conjunctionClauses c l1 l2, cl ∈ F)
    {W : Finset (Fin n)} (hW : W.card ≤ 3) (h1 : l1.1 ∈ W) (h2 : l2.1 ∈ W) :
    moment r c = ∑ s : Partial W, r W s *
      bitValue ℤ (decide (valueAt s l1.1 = l1.2) && decide (valueAt s l2.1 = l2.2)) := by
  have hV : ({c, l1.1, l2.1} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  have hU1 : ({l1.1, l2.1} : Finset (Fin n)) ⊆ {c, l1.1, l2.1} :=
    Finset.insert_subset_iff.2 ⟨mem_triple_two _ _ _,
      Finset.singleton_subset_iff.2 (mem_triple_three _ _ _)⟩
  have hU2 : ({l1.1, l2.1} : Finset (Fin n)) ⊆ W :=
    Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩
  have hFc : ∀ g g' : Fin n → Bool, (∀ y ∈ ({l1.1, l2.1} : Finset (Fin n)), g y = g' y) →
      bitValue ℤ (decide (g l1.1 = l1.2) && decide (g l2.1 = l2.2)) =
        bitValue ℤ (decide (g' l1.1 = l1.2) && decide (g' l2.1 = l2.2)) := fun g g' h => by
    rw [h l1.1 (mem_pair_left _ _), h l2.1 (mem_pair_right _ _)]
  calc moment r c
      = ∑ s : Partial ({c, l1.1, l2.1} : Finset (Fin n)), r _ s * bitValue ℤ (valueAt s c) :=
        moment_eq_sum hr hV (mem_triple_one _ _ _)
    _ = ∑ s : Partial ({c, l1.1, l2.1} : Finset (Fin n)), r _ s *
          bitValue ℤ (decide (valueAt s l1.1 = l1.2) && decide (valueAt s l2.1 = l2.2)) :=
        sum_congr_support hs _ _ fun s hsS => by
          have c1 := clause_two hF hsS (hcl _ List.mem_cons_self) (mem_triple_one _ _ _)
            (mem_triple_two _ _ _)
          have c2 := clause_two hF hsS (hcl _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (mem_triple_one _ _ _) (mem_triple_three _ _ _)
          have c3 := clause_three hF hsS (hcl _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))) (mem_triple_one _ _ _)
            (mem_triple_two _ _ _) (mem_triple_three _ _ _)
          simp only [neg] at c1 c2 c3
          rw [conjunction_bits c1 c2 c3]
    _ = ∑ s : Partial ({l1.1, l2.1} : Finset (Fin n)), r _ s *
          bitValue ℤ (decide (valueAt s l1.1 = l1.2) && decide (valueAt s l2.1 = l2.2)) :=
        sum_sumSite hr hU1 hV (fun g => bitValue ℤ (decide (g l1.1 = l1.2) &&
          decide (g l2.1 = l2.2))) hFc
    _ = ∑ s : Partial W, r W s *
          bitValue ℤ (decide (valueAt s l1.1 = l1.2) && decide (valueAt s l2.1 = l2.2)) :=
        (sum_sumSite hr hU2 hW (fun g => bitValue ℤ (decide (g l1.1 = l1.2) &&
          decide (g l2.1 = l2.2))) hFc).symm

theorem allowed_bits {vp sp va sa vb sb : Bool} (h1 : va = !sa ∨ vp = sp)
    (h2 : vb = !sb ∨ vp = sp) (h3 : va = !sa ∨ vb = !sb) (h4 : vp = !sp ∨ va = sa ∨ vb = sb) :
    (decide (va = sa) && decide (vb = !sb)) = (decide (vp = sp) && decide (vb = !sb)) := by
  cases vp <;> cases sp <;> cases va <;> cases sa <;> cases vb <;> cases sb <;> simp_all

end General

variable {t N : ℕ} {G : CycleUnion N} {S : Family (numVars t G + numNew t G)}

theorem indicator_implies (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s)
    (w : SumSite t G) (u : Pattern) :
    Implies S (indicatorVar w u, true) (oriented u.1 (originalLit (pLit w))) ∧
      Implies S (indicatorVar w u, true) (oriented u.2.1 (originalLit (aLit w))) ∧
      Implies S (indicatorVar w u, true) (oriented u.2.2 (originalLit (bLit w))) :=
  ⟨implies_of_clause hF (indicator_mem w u List.mem_cons_self),
    implies_of_clause hF (indicator_mem w u (List.mem_cons_of_mem _ List.mem_cons_self)),
    implies_of_clause hF (indicator_mem w u
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

theorem indicator_false (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s) (w : SumSite t G) {u : Pattern}
    (hu : u ∈ excluded) (hne : u ≠ (true, false, false))
    {U : Finset (Fin (numVars t G + numNew t G))} {s : Partial U} (hs : S U s)
    (he : indicatorVar w u ∈ U) : valueAt s (indicatorVar w u) = false := by
  obtain ⟨h1, h2, h3⟩ := indicator_implies hF w u
  have ap : Implies S (originalLit (aLit w)) (originalLit (pLit w)) :=
    implies_original hF (sumSite_formula w).1
  have bp : Implies S (originalLit (bLit w)) (originalLit (pLit w)) :=
    implies_original hF (sumSite_formula w).2.1
  have ab : Implies S (originalLit (aLit w)) (neg (originalLit (bLit w))) :=
    implies_original (l' := neg (bLit w)) hF (sumSite_formula w).2.2.1
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact false_of_implies hS (implies_trans hS h3 bp) h1 hs he
  · exact false_of_implies hS (implies_trans hS h2 ap) h1 hs he
  · exact false_of_implies hS (implies_trans hS h2 ap) h1 hs he
  · exact false_of_implies hS h3 (implies_trans hS h2 ab) hs he
  · exact absurd rfl hne

theorem moment_indicator_eq_zero (hS : Consistent 3 S)
    (hF : ∀ U s, S U s → PartialSatisfies (Extended t G) U s)
    {r : System (numVars t G + numNew t G)} (hs : Supported S r) (hr : Compatible 3 r)
    (w : SumSite t G) : moment r (indicatorVar w (true, false, false)) = 0 := by
  have h010 : moment r (indicatorVar w (false, true, false)) = 0 := by
    unfold moment
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h0 : r {indicatorVar w (false, true, false)} s = 0
    · rw [h0, zero_mul]
    · rw [indicator_false hS hF w (by simp [excluded]) (by decide) (hs _ _ h0)
        (Finset.mem_singleton_self _)]
      simp [bitValue]
  have s1 := moment_sum_of_clauses hF hs hr (x := pairVar w false)
    (y := indicatorVar w (true, true, false)) (z := indicatorVar w (false, true, false))
    fun cl hcl => pairSum_mem w (Or.inl hcl)
  have s2 := moment_sum_of_clauses hF hs hr (x := pairVar w true)
    (y := indicatorVar w (true, true, false)) (z := indicatorVar w (true, false, false))
    fun cl hcl => pairSum_mem w (Or.inr hcl)
  have hW : ({(originalLit (pLit w)).1, (originalLit (aLit w)).1, (originalLit (bLit w)).1} :
      Finset _).card ≤ 3 := Finset.card_le_three
  have m1 := moment_conjunction hF hs hr (fun cl hcl => pair_mem w (Or.inl hcl)) hW
    (mem_triple_two _ _ _) (mem_triple_three _ _ _)
  have m2 := moment_conjunction hF hs hr (fun cl hcl => pair_mem w (Or.inr hcl)) hW
    (mem_triple_one _ _ _) (mem_triple_three _ _ _)
  have e12 : moment r (pairVar w false) = moment r (pairVar w true) := by
    rw [m1, m2]
    refine sum_congr_support hs _ _ fun s hsS => ?_
    have f1 : [neg (originalLit (aLit w)), originalLit (pLit w)] ∈ Extended t G :=
      mem_extend_original (sumSite_formula w).1
    have f2 : [neg (originalLit (bLit w)), originalLit (pLit w)] ∈ Extended t G :=
      mem_extend_original (sumSite_formula w).2.1
    have f3 : [neg (originalLit (aLit w)), neg (originalLit (bLit w))] ∈ Extended t G :=
      mem_extend_original (sumSite_formula w).2.2.1
    have f4 : [neg (originalLit (pLit w)), originalLit (aLit w), originalLit (bLit w)] ∈
        Extended t G := mem_extend_original (sumSite_formula w).2.2.2
    have c1 := clause_two hF hsS f1 (mem_triple_two _ _ _) (mem_triple_one _ _ _)
    have c2 := clause_two hF hsS f2 (mem_triple_three _ _ _) (mem_triple_one _ _ _)
    have c3 := clause_two hF hsS f3 (mem_triple_two _ _ _) (mem_triple_three _ _ _)
    have c4 := clause_three hF hsS f4 (mem_triple_one _ _ _) (mem_triple_two _ _ _)
      (mem_triple_three _ _ _)
    simp only [neg] at c1 c2 c3 c4
    exact congrArg (bitValue ℤ) (allowed_bits c1 c2 c3 c4)
  omega

theorem rounds_sat (k : ℕ) :
    ∀ U s, rounds (Extended t G) 3 k U s → PartialSatisfies (Extended t G) U s :=
  fun U s hs => (rounds_sub_partialSolutions _ 3 k U s hs).2

theorem rounds_one_indicator_false (w : SumSite t G) {u : Pattern} (hu : u ∈ excluded) :
    Forces (rounds (Extended t G) 3 1) (indicatorVar w u) false := by
  intro U s hs hx
  have hR0 := rounds_consistent (Extended t G) 3 0
  by_cases hne : u = (true, false, false)
  · subst hne
    by_contra hv
    have hv' : s ⟨indicatorVar w (true, false, false), hx⟩ = true := by simpa using hv
    have hT := rounds_consistent (Extended t G) 3 1
    have h1 : ({indicatorVar w (true, false, false)} : Finset _) ⊆ U :=
      Finset.singleton_subset_iff.2 hx
    have hs1 := hT.1 _ _ h1 s hs
    have hfilt := closure_sub 3 _ _ _ hs1
    obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable hfilt.2
    have hm := moment_pinned hcomp (by simp) hpin (Finset.mem_singleton_self _)
    rw [moment_indicator_eq_zero hR0 (rounds_sat 0) hsupp hcomp w] at hm
    have hb : bitValue ℤ (restrict h1 s ⟨indicatorVar w (true, false, false),
        Finset.mem_singleton_self _⟩) = 1 := by
      unfold restrict
      rw [hv']
      rfl
    rw [hb] at hm
    exact absurd hm (by norm_num)
  · have hs0 := rounds_antitone (Extended t G) 3 0 U s hs
    rw [← valueAt_mem s hx]
    exact indicator_false hR0 (rounds_sat 0) w hu hne hs0 hx

end B0094
