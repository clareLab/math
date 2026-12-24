module

public import B0094.CollapseAtThree.Indicators

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N}

theorem card_clause_le {m : ℕ} (y : Fin m) (c : Clause m) (b : Bool) (hy : (y, b) ∈ c) :
    (insert y (c.map Prod.fst).toFinset).card ≤ c.length := by
  have hm : y ∈ (c.map Prod.fst).toFinset := List.mem_toFinset.2 (List.mem_map.2 ⟨_, hy, rfl⟩)
  rw [Finset.insert_eq_of_mem hm]
  exact (List.toFinset_card_le _).trans (by simp)

theorem forces_of_sameValue {n : ℕ} {S : Family n} (hS : Consistent 3 S) {y z : Fin n}
    (h : SameValue S y z) (hz : Forces S z true) : Forces S y true := by
  intro U s hs hy
  have h1 : ({y} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.2 hy
  have hs1 := hS.1 _ _ h1 s hs
  have hW : ({y} : Finset (Fin n)) ⊆ {y, z} := Finset.singleton_subset_iff.2 (mem_pair_left _ _)
  obtain ⟨s2, hs2, hr⟩ := exists_extension hS.2 hW (card_pair_le _ _) hs1
  have e1 : valueAt s2 y = valueAt s y := by
    rw [← valueAt_restrict hW s2 (Finset.mem_singleton_self y), hr,
      valueAt_restrict h1 s (Finset.mem_singleton_self y)]
  have e2 : valueAt s2 z = true := by
    rw [valueAt_mem _ (mem_pair_right y z)]
    exact hz _ s2 hs2 _
  rw [← valueAt_mem s hy, ← e1, h _ s2 hs2 (mem_pair_left _ _) (mem_pair_right _ _), e2]

theorem gates_forced (i : Fin t) (j : Fin N)
    (hrep : ∀ y ∈ representatives G i.castSucc,
      Forces (rounds (Extended t G) 3 1) (originalVar y) true) :
    ∀ (k : ℕ) (hk : k < (inputs G i j).length + 1),
      Forces (rounds (Extended t G) 3 1) (gateVar G i j ⟨k, hk⟩) true := by
  have hT := rounds_consistent (Extended t G) 3 1
  intro k
  induction k with
  | zero =>
    intro hk
    have e : (⟨0, hk⟩ : Fin ((inputs G i j).length + 1)) = 0 := Fin.ext (by simp)
    rw [e]
    exact forces_of_clause hT (rounds_sat 1) (gateUnit_mem i j)
      ((card_clause_le _ _ true List.mem_cons_self).trans (by simp))
      fun l hl => Or.inl (List.mem_singleton.1 hl)
  | succ k ih =>
    intro hk
    have hk' : k < (inputs G i j).length := by omega
    have hcl : [(gateVar G i j (⟨k, hk'⟩ : Fin _).succ, true),
        neg (gateVar G i j (⟨k, hk'⟩ : Fin _).castSucc, true),
        neg (inputLit ((inputs G i j).get ⟨k, hk'⟩))] ∈ Extended t G :=
      gateStep_mem i j ⟨k, hk'⟩
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine forces_of_clause hT (rounds_sat 1) hcl
      ((card_clause_le _ _ true List.mem_cons_self).trans (by simp)) fun l hl => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ih (by omega))
    · right
      rcases mem_inputs (List.get_mem (inputs G i j) ⟨k, hk'⟩) with ⟨y, hy, hd⟩ |
        ⟨w, u, -, hu, hd⟩
      · rw [hd]
        exact hrep y hy
      · rw [hd]
        exact rounds_one_indicator_false w hu

theorem top_forced (i : Fin t) (j : Fin N)
    (hrep : ∀ y ∈ representatives G i.castSucc,
      Forces (rounds (Extended t G) 3 1) (originalVar y) true) :
    Forces (rounds (Extended t G) 3 1) (topGate G i j) true :=
  gates_forced i j hrep _ (Nat.lt_succ_self _)

theorem representative_spec {a : Fin (t + 1)} {v : Fin N} {y : Fin (numVars t G)}
    (hy : representative t G a v = some y) :
    ∃ hm : BaseVar.flag a v ∈ allVars t G, y = varIndex t G (.inr (.inr ⟨_, hm⟩)) := by
  unfold representative at hy
  split_ifs at hy with hm
  exact ⟨hm, (Option.some.inj hy).symm⟩

theorem forced_level_zero (v : Fin N) (y : Fin (numVars t G))
    (hy : representative t G 0 v = some y) :
    Forces (rounds (Extended t G) 3 1) (originalVar y) true := by
  obtain ⟨hm, rfl⟩ := representative_spec hy
  have hR0 := rounds_consistent (Extended t G) 3 0
  have hK : [[(BaseVar.flag (0 : Fin (t + 1)) v, true)]] ∈ blocks t G :=
    unit_mem_blocks (C := .clause [(.flag 0 v, true)]) (by simp [unitConstraints])
  obtain ⟨q, hq⟩ := exists_block hK
  have hcl : [(BaseVar.flag (0 : Fin (t + 1)) v, true)] ∈ block t G q := by
    rw [hq]
    exact List.mem_singleton_self _
  have hmq : (BaseVar.flag (0 : Fin (t + 1)) v, true).1 ∈ blockVars (block t G q) :=
    mem_blockVars_of_mem hcl (List.mem_singleton_self _)
  have hf : [originalLit (copyLit q _ hmq)] ∈ Extended t G :=
    mem_extend_original (unit_mem_formula hcl)
  have hcopy : Forces (rounds (Extended t G) 3 0) (originalLit (copyLit q _ hmq)).1 true :=
    forces_of_clause hR0 (rounds_sat 0) hf
      ((card_clause_le _ _ true List.mem_cons_self).trans (by simp))
      fun l hl => Or.inl (by rw [List.mem_singleton.1 hl]; rfl)
  have hsame := (node_sameValue hR0 (rounds_sat 0) hm _ ⟨q, _, hmq⟩ rfl rfl).1
  exact Forces.mono (rounds_antitone (Extended t G) 3 0)
    (forces_of_sameValue hR0 hsame hcopy)

theorem forced_level_step (i : Fin t)
    (hrep : ∀ y ∈ representatives G i.castSucc,
      Forces (rounds (Extended t G) 3 1) (originalVar y) true)
    (j : Fin N) (y : Fin (numVars t G)) (hy : representative t G i.succ j = some y) :
    Forces (rounds (Extended t G) 3 1) (originalVar y) true := by
  intro U s hs hxU
  have hT := rounds_consistent (Extended t G) 3 1
  have h1 : ({originalVar y} : Finset (Fin (numVars t G + numNew t G))) ⊆ U :=
    Finset.singleton_subset_iff.2 hxU
  have hs1 := hT.1 _ _ h1 s hs
  have hW : ({originalVar y} : Finset (Fin (numVars t G + numNew t G))) ⊆
      {originalVar y, topGate G i j} := Finset.singleton_subset_iff.2 (mem_pair_left _ _)
  obtain ⟨α, hα, hαr⟩ := exists_extension hT.2 hW (card_pair_le _ _) hs1
  have hval : s ⟨originalVar y, hxU⟩ = α ⟨originalVar y, mem_pair_left _ _⟩ :=
    (congrFun hαr ⟨originalVar y, Finset.mem_singleton_self _⟩).symm
  rw [hval]
  by_contra hne
  have hα0 : α ⟨originalVar y, mem_pair_left _ _⟩ = false := by simpa using hne
  have hA : α ⟨topGate G i j, mem_pair_right _ _⟩ = true :=
    top_forced i j hrep _ α hα _
  have hfilt := closure_sub 3 _ _ _ hα
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable hfilt.2
  have hc : ConditionedSolution (rounds (Extended t G) 3 0) r (topGate G i j) :=
    ⟨rounds_consistent _ 3 0, rounds_sat 0, hsupp, hcomp, by
      rw [moment_pinned hcomp (card_pair_le _ _) hpin (mem_pair_right _ _), hA]
      rfl⟩
  have hb := (tableMoments hc).flag_eq_one
  obtain ⟨hm, hyv⟩ := representative_spec hy
  rw [conditionalBaseMoment_eq _ hm, ← hyv] at hb
  have hz : conditionalMoment r (topGate G i j) (originalVar y, true) = 0 := by
    rw [conditionalMoment_eq hcomp (card_pair_le (originalVar y) (topGate G i j))
      (mem_pair_right _ _) (mem_pair_left _ _)]
    simp only [hpin, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [valueAt_mem _ (mem_pair_left (originalVar y) (topGate G i j)),
      valueAt_mem _ (mem_pair_right (originalVar y) (topGate G i j)), hα0, hA, bitValue]
  rw [hz] at hb
  simp at hb

theorem rounds_one_vanish_three (ht : 1 ≤ t) (G : CycleUnion N) :
    Vanishes (rounds (Extended t G) 3 1) := by
  intro U0 s0 hs0
  have hlayer : ∀ ℓ : ℕ, ∀ a : Fin (t + 1), a.val = ℓ → ∀ v y,
      representative t G a v = some y →
      Forces (rounds (Extended t G) 3 1) (originalVar y) true := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro a ha v y hy
      obtain rfl : a = 0 := Fin.ext (by simpa using ha)
      exact forced_level_zero v y hy
    | succ ℓ ih =>
      intro a ha v y hy
      have hℓ : ℓ < t := by
        have := a.isLt
        omega
      have ha' : a = (⟨ℓ, hℓ⟩ : Fin t).succ := Fin.ext (by simp [ha])
      subst ha'
      refine forced_level_step ⟨ℓ, hℓ⟩ (fun y' hy' => ?_) v y hy
      obtain ⟨v', hv'⟩ := mem_representatives.1 hy'
      exact ih _ (by simp) v' y' hv'
  let i : Fin t := ⟨t - 1, by omega⟩
  have hrep : ∀ y ∈ representatives G i.castSucc,
      Forces (rounds (Extended t G) 3 1) (originalVar y) true := fun y hy => by
    obtain ⟨v, hv⟩ := mem_representatives.1 hy
    exact hlayer (t - 1) _ (by simp [i]) v y hv
  have hT := rounds_consistent (Extended t G) 3 1
  have hnil := hT.1 ∅ U0 (Finset.empty_subset U0) s0 hs0
  have hsub : (∅ : Finset (Fin (numVars t G + numNew t G))) ⊆ {topGate G i (root G)} :=
    Finset.empty_subset _
  obtain ⟨α, hα, -⟩ := exists_extension hT.2 hsub (by simp) hnil
  have hA : α ⟨topGate G i (root G), Finset.mem_singleton_self _⟩ = true :=
    top_forced i (root G) hrep _ α hα _
  have hfilt := closure_sub 3 _ _ _ hα
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable hfilt.2
  have hc : ConditionedSolution (rounds (Extended t G) 3 0) r (topGate G i (root G)) :=
    ⟨rounds_consistent _ 3 0, rounds_sat 0, hsupp, hcomp, by
      rw [moment_pinned hcomp (by simp) hpin (Finset.mem_singleton_self _), hA]
      rfl⟩
  have hb := (tableMoments hc).flag_eq_one
  have hlast : i.succ = Fin.last t := Fin.ext (by simp [i]; omega)
  rw [hlast] at hb
  have hu := conditional_unit hc (l := (.flag (Fin.last t) (root G), false))
    (unit_mem_blocks (C := .clause [(.flag (Fin.last t) (root G), false)])
      (by simp [unitConstraints]))
  have h0 : conditionalBaseMoment G r (topGate G i (root G)) (.flag (Fin.last t) (root G)) = 0 := by
    simp only [literalMoment] at hu
    simp at hu
    omega
  rw [h0] at hb
  simp at hb

end B0094
