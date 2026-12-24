module

public import B0094.Collapse.Chains
public import B0053.Balance
public import B0053.UpperBound

@[expose] public section

namespace B0094
open B0053

variable {t N : ℕ} {G : CycleUnion N} {k : ℕ}

theorem copies_of_node {T : Family (numVars t G)} (hT : Consistent 3 T)
    (hF : ∀ U s, T U s → PartialSatisfies (formula t G) U s) {c : BaseVar t N}
    (hc : c ∈ allVars t G) (h : Forces T (varIndex t G (.inr (.inr ⟨c, hc⟩))) true) :
    ∀ (m : ℕ) (x : Copy t G), x.1.val = m → x.2.1 = c →
      Forces T (varIndex t G (.inl x)) true ∧
        Forces T (varIndex t G (.inr (.inl x))) true := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x hx hxc
    have hp : Forces T (varIndex t G (previous x)) true := by
      by_cases hb : (before x).Nonempty
      · rw [previous_eq_inl hb]
        have hlt := (mem_before.1 ((before x).max'_mem hb)).1
        exact (ih _ (by rw [← hx]; exact hlt) ⟨(before x).max' hb, x.2.1,
          (mem_before.1 ((before x).max'_mem hb)).2⟩ rfl hxc).2
      · rw [previous_eq_inr hb]
        subst hxc
        exact h
    have h1 : Forces T (varIndex t G (.inl x)) true := by
      refine forces_of_clause hT hF (equivalenceClause_mem x
        (cl := [(previous x, false), (.inl x, true)]) (by simp [equivalenceClauses])) ?_ ?_
      · exact (card_scope_le _ _).trans (by simp)
      · intro l hl
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inr hp
        · exact Or.inl rfl
    refine ⟨h1, ?_⟩
    refine forces_of_clause hT hF (equivalenceClause_mem x
      (cl := [(.inl x, false), (.inr (.inl x), true)]) (by simp [equivalenceClauses])) ?_ ?_
    · exact (card_scope_le _ _).trans (by simp)
    · intro l hl
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr h1
      · exact Or.inl rfl

theorem sat_of_sub {S : Family (numVars t G + t * N)}
    (hS : Subfamily S (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)) :
    ∀ U s, pullback (baseEmb t G) S U s → PartialSatisfies (formula t G) U s :=
  fun U s hs => (pullback_partialSolutions (baseEmb t G)
    (fun _ hc => mem_extend_base (k - 3) G hc) U s
    (pullback_mono _ (fun U s hs => rounds_sub_partialSolutions _ k 0 U s (hS U s hs))
      U s hs)).2

theorem tops_forced (hk : 4 ≤ k) (i : Fin t)
    (h : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) true)
    (v : Fin N) :
    Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (andVar t G i v) true := by
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 1
  have hTF : ∀ U s, rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1 U s →
      PartialSatisfies (extend (formula t G) (andFormula (k - 3) t G)) U s :=
    fun U s hs => (rounds_sub_partialSolutions _ k 1 U s hs).2
  have hstep : ∀ v : Fin N, (∀ u : Fin N, u.val < v.val →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (andVar t G i u)
        true) →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (andVar t G i v)
        true := by
    intro v ih
    refine forces_parent hT hk hTF fun c hc => ?_
    rcases mem_children.1 hc with ⟨g, hg, rfl⟩ | ⟨u, hu, rfl⟩
    · exact h v g hg
    · have := (prev_spec.1 hu).2
      exact ih u (by omega)
  have hand : ∀ d, ∀ v : Fin N, v.val ≤ d →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (andVar t G i v)
        true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      exact hstep v fun u hu => absurd hu (by omega)
    | succ d ih =>
      intro v hv
      exact hstep v fun u hu => ih u (by omega)
  exact hand v.val v le_rfl

theorem conditioned_solution (hk : 4 ≤ k) (i : Fin t)
    (h : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) true)
    {W : Finset (Fin (numVars t G + t * N))} (hPW : tops (k - 3) G i ⊆ W) (hW : W.card ≤ k)
    {α : Partial W} (hα : rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1 W α) :
    ∃ r : System (numVars t G + t * N), Compatible k r ∧
      (∀ u, r W u = if u = α then 1 else 0) ∧ ∃ S : Family (numVars t G),
        IntegerSolution S
          (pullSystem (baseEmb t G) (condition r (tops (k - 3) G i) (restrict hPW α))) ∧
        ∀ v (x : Copy t G), x.2.1 = .flag i.castSucc v →
          Forces S (varIndex t G (.inl x)) true := by
  have hfilt : integerFilter k (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
      W α := closure_sub k _ W α hα
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable hfilt.2
  refine ⟨r, hcomp, hpin, ?_⟩
  have hPc := card_tops_le (k - 3) G i
  have hP3 : (tops (k - 3) G i).card + 3 ≤ k := by omega
  have hPk : (tops (k - 3) G i).card ≤ k := by omega
  have hR0 := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 0
  have hS := relative_consistent hR0 (restrict hPW α) hP3
  have hSR := relative_sub hR0.1 (tops (k - 3) G i) (restrict hPW α)
  have hSF : ∀ U s, relative (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
      (tops (k - 3) G i) (restrict hPW α) U s →
      PartialSatisfies (extend (formula t G) (andFormula (k - 3) t G)) U s :=
    fun U s hs => (rounds_sub_partialSolutions _ k 0 U s (hSR U s hs)).2
  have htop : ∀ v : Fin N, N ≤ v.val + (k - 3) →
      Forces (relative (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
        (tops (k - 3) G i) (restrict hPW α)) (andVar t G i v) true := by
    intro v hv
    have hy := mem_tops (G := G) i hv
    have e := relative_forces (S := rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
      (restrict hPW α) hy
    have hval : restrict hPW α ⟨andVar t G i v, hy⟩ = true :=
      tops_forced hk i h v W α hα (hPW hy)
    rwa [hval] at e
  have hall : ∀ d, ∀ v : Fin N, N - v.val ≤ d →
      Forces (relative (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
        (tops (k - 3) G i) (restrict hPW α)) (andVar t G i v) true := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have := v.isLt
      omega
    | succ d ih =>
      intro v hv
      by_cases hvq : N ≤ v.val + (k - 3)
      · exact htop v hvq
      · have hw : v.val + (k - 3) < N := by omega
        have h1 := ih ⟨v.val + (k - 3), hw⟩ (by show N - (v.val + (k - 3)) ≤ d; omega)
        have hc : andVar t G i v ∈ children (k - 3) G i ⟨v.val + (k - 3), hw⟩ :=
          mem_children.2 (Or.inr ⟨v, prev_spec.2 ⟨by show k - 3 ≤ v.val + (k - 3); omega, rfl⟩,
            rfl⟩)
        exact forces_child hS le_rfl hSF hc h1
  have hrep : ∀ v g, representative t G i.castSucc v = some g →
      Forces (relative (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0)
        (tops (k - 3) G i) (restrict hPW α)) (baseVar t G g) true := by
    intro v g hg
    exact forces_child hS le_rfl hSF (mem_children.2 (Or.inl ⟨g, hg, rfl⟩))
      (hall (N - v.val) v le_rfl)
  have hTF := sat_of_sub hSR
  refine ⟨pullback (baseEmb t G) (relative (rounds (extend (formula t G)
    (andFormula (k - 3) t G)) k 0) (tops (k - 3) G i) (restrict hPW α)),
    ⟨hTF, pullSystem_supported (baseEmb t G) (condition_supported_relative hsupp _ _),
      pullSystem_compatible (baseEmb t G) (condition_compatible hcomp _ hP3),
      pullSystem_normalized (baseEmb t G)
        (condition_normalized hcomp hPk (pinned_mass hcomp hW hPW hpin))⟩, ?_⟩
  intro v x hx
  have hmem : BaseVar.flag i.castSucc v ∈ allVars t G := hx ▸ mem_allVars x
  have hnode := forces_pullback (baseEmb t G) (x := varIndex t G (.inr (.inr ⟨_, hmem⟩)))
    (hrep v _ (representative_of_mem hmem))
  exact (copies_of_node (pullback_consistent _ hS) hTF hmem hnode _ x rfl hx).1

theorem level_step (hk : 4 ≤ k) (i : Fin t)
    (h : ∀ v x, representative t G i.castSucc v = some x →
      Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) true)
    (j : Fin N) (x : Fin (numVars t G)) (hx : representative t G i.succ j = some x) :
    Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) true := by
  intro U s hs hxU
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 1
  have h1 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ U :=
    Finset.singleton_subset_iff.2 hxU
  have hs1 := hT.1 _ _ h1 s hs
  have h2 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆
      insert (baseVar t G x) (tops (k - 3) G i) :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  have hWc : (insert (baseVar t G x) (tops (k - 3) G i)).card ≤ k := by
    have := Finset.card_insert_le (baseVar t G x) (tops (k - 3) G i)
    have := card_tops_le (k - 3) G i
    omega
  obtain ⟨α, hαT, hαr⟩ := exists_extension hT.2 h2 hWc hs1
  have hval : s ⟨baseVar t G x, hxU⟩ = α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ :=
    (congrFun hαr ⟨baseVar t G x, Finset.mem_singleton_self _⟩).symm
  rw [hval]
  by_contra hne
  have hα0 : α ⟨baseVar t G x, Finset.mem_insert_self _ _⟩ = false := by simpa using hne
  have hPW : tops (k - 3) G i ⊆ insert (baseVar t G x) (tops (k - 3) G i) :=
    Finset.subset_insert _ _
  obtain ⟨r, hcomp, hpin, S, hw, hcop⟩ := conditioned_solution hk i h hPW hWc hαT
  have hb := balance hw i (Or.inr hcop) j
  have hP3 : (tops (k - 3) G i).card + 3 ≤ k := by
    have := card_tops_le (k - 3) G i
    omega
  have hPx : tops (k - 3) G i ∪ {baseVar t G x} ⊆ insert (baseVar t G x) (tops (k - 3) G i) := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_singleton] at hy
    rw [Finset.mem_insert]
    tauto
  have hz := moment_condition_eq_zero hcomp hWc hpin (restrict hPW α) hPx
    (Finset.mem_insert_self _ _) hα0
  rw [baseMoment_of_representative _ hx,
    moment_pullSystem (baseEmb t G) (by omega) (condition_compatible hcomp _ hP3) x] at hb
  change ((moment (condition r (tops (k - 3) G i) (restrict hPW α)) (baseVar t G x) : ℤ) :
    ZMod (modulus i.val)) = 1 at hb
  rw [hz] at hb
  simp at hb

theorem level_zero (hk : 4 ≤ k) (v : Fin N) (x : Fin (numVars t G))
    (hx : representative t G 0 v = some x) :
    Forces (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 1) (baseVar t G x) true := by
  intro U s hs hxU
  by_contra hne
  have hT := rounds_consistent (extend (formula t G) (andFormula (k - 3) t G)) k 1
  have h1 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))) ⊆ U :=
    Finset.singleton_subset_iff.2 hxU
  have hs1 := hT.1 _ _ h1 s hs
  have hfilt := closure_sub k _ _ _ hs1
  obtain ⟨r, hsupp, hpin, hcomp⟩ := exists_compatible_of_integerExtendable hfilt.2
  have hc1 : ({baseVar t G x} : Finset (Fin (numVars t G + t * N))).card ≤ k := by
    rw [Finset.card_singleton]
    omega
  have hw : IntegerSolution
      (pullback (baseEmb t G) (rounds (extend (formula t G) (andFormula (k - 3) t G)) k 0))
      (pullSystem (baseEmb t G) r) :=
    ⟨sat_of_sub (k := k) (G := G) fun _ _ hs => hs, pullSystem_supported _ hsupp,
      (pullSystem_compatible _ hcomp).mono (by omega),
      pullSystem_normalized _ (normalized_of_pin hcomp hpin hc1)⟩
  have hu := litMoment_unit hw (l := (.flag 0 v, true))
    (unit_mem_blocks (C := .clause [(.flag 0 v, true)]) (by simp [unitConstraints]))
  have hu' : baseMoment (pullSystem (baseEmb t G) r) (.flag 0 v) = 1 := by
    simpa [litMoment] using hu
  rw [baseMoment_of_representative _ hx, moment_pullSystem (baseEmb t G) (by omega) hcomp x,
    show (baseEmb t G) x = baseVar t G x from rfl,
    moment_pinned hcomp hc1 hpin (Finset.mem_singleton_self _)] at hu'
  have hf : restrict h1 s ⟨baseVar t G x, Finset.mem_singleton_self _⟩ = false := by
    show s ⟨baseVar t G x, hxU⟩ = false
    simpa using hne
  rw [hf] at hu'
  simp [bitValue] at hu'

end B0094
