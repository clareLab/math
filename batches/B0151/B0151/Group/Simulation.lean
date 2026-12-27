module

public import B0151.Group.Layers
public import B0151.Group.Operations
public import B0151.Machine.Counter
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace B0151

variable {G : Type*} [Group G] {K : ℕ}

def starWord (u v : G) : List (G × Bool) := [(1, false), (u, true), (u⁻¹, false), (v⁻¹, true)]

def flagWord (u : G) : List (G × Bool) := [(1, false), (u, true)]

def exponentList (ε : Fin K → ℕ) : List (Fin K) :=
  (List.finRange K).flatMap fun n => List.replicate (ε n) n

def sortedList (S : Finset (Fin K)) : List (Fin K) := (List.finRange K).filter fun n => n ∈ S

def flagSet (E : Finset (Fin K)) : Finset (Fin (K + 1)) := insert 0 (E.map (Fin.succEmb K))

section Lists

theorem nodup_sortedList (S : Finset (Fin K)) : (sortedList S).Nodup :=
  (List.nodup_finRange K).filter _

theorem mem_sortedList {S : Finset (Fin K)} {n : Fin K} : n ∈ sortedList S ↔ n ∈ S := by
  simp [sortedList]

theorem count_sortedList (S : Finset (Fin K)) (m : Fin K) :
    (sortedList S).count m = if m ∈ S then 1 else 0 := by
  rw [(nodup_sortedList S).count]
  simp only [mem_sortedList]

theorem count_finRange (m : Fin K) : (List.finRange K).count m = 1 := by
  rw [(List.nodup_finRange K).count]
  simp

theorem count_exponentList (ε : Fin K → ℕ) (m : Fin K) : (exponentList ε).count m = ε m := by
  rw [exponentList, List.count_flatMap, ← Fin.sum_univ_def]
  simp [List.count_replicate]

theorem mem_exponentList {ε : Fin K → ℕ} {m : Fin K} (h : m ∈ exponentList ε) : ε m ≠ 0 := by
  have := List.count_pos_iff.mpr h
  rw [count_exponentList] at this
  omega

theorem exponentList_perm (ε : Fin K → ℕ) (S : Finset (Fin K)) :
    (exponentList fun n => ε n + if n ∈ S then 1 else 0).Perm
      (exponentList ε ++ sortedList S) := by
  rw [List.perm_iff_count]
  intro m
  rw [List.count_append, count_exponentList, count_exponentList, count_sortedList]

theorem finRange_perm (E : Finset (Fin K)) :
    (List.finRange K).Perm (sortedList Eᶜ ++ sortedList E) := by
  rw [List.perm_iff_count]
  intro m
  rw [List.count_append, count_finRange, count_sortedList, count_sortedList]
  by_cases h : m ∈ E <;> simp [h]

end Lists

section Letters

theorem starWord_mem {H : Subgroup G} {u v : G} (hu : u ∈ H) (hv : v ∈ H) :
    ∀ p ∈ starWord u v, p.1 ∈ H := by
  intro p hp
  simp only [starWord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact one_mem H
  · exact hu
  · exact inv_mem hu
  · exact inv_mem hv

theorem flagWord_mem {H : Subgroup G} {u : G} (hu : u ∈ H) : ∀ p ∈ flagWord u, p.1 ∈ H := by
  intro p hp
  simp only [flagWord, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact one_mem H
  · exact hu

theorem commute_of_mem_closures {s s' : Set G} (h : ∀ g ∈ s, ∀ g' ∈ s', Commute g g') {g g' : G}
    (hg : g ∈ Subgroup.closure s) (hg' : g' ∈ Subgroup.closure s') : Commute g g' :=
  commute_of_mem_closure_left (fun u hu =>
    (commute_of_mem_closure_left (fun u' hu' => (h u hu u' hu').symm) hg').symm) hg

end Letters

variable (x : ℕ → Finset (Fin (K + 1)) → G) (a b c d : Fin K → G) (A : Fin (K + 1) → G)

def starOp (n : Fin K) (f : G) : G := conjugateWord (starWord (a n) (b n)) f

def flagOp (n : Fin K) (f : G) : G := conjugateWord (flagWord (A n.succ)) f

def configElement (κ : CounterConfig K) : G :=
  composeList (flagOp A) (List.finRange K) (composeList (starOp a b) (exponentList κ.2) (x κ.1 {0}))

def MachineRelations (M : List (CounterCommand K)) : Prop :=
  (∀ θ ∈ M, composeList (starOp a b) (sortedList θ.decrement) (x θ.source (flagSet θ.zeroTest)) =
    composeList (starOp a b) (sortedList θ.increment) (x θ.target (flagSet θ.zeroTest))) ∧
  x 0 {0} = 1

def IsValidMachine (M : List (CounterCommand K)) : Prop :=
  ∀ θ ∈ M, Disjoint θ.zeroTest θ.decrement ∧ Disjoint θ.zeroTest θ.increment

variable {x a b c d A}

namespace ModuleRelations

variable (R : ModuleRelations x a b c d A)

include R

theorem flagged_comm' : ∀ u ∈ flaggedSubgroup x a b A, ∀ v ∈ flaggedSubgroup x a b A,
    Commute u v := fun _ hu _ hv => R.flagged_comm hu hv

omit R in
theorem a_mem_letter (n : Fin K) : a n ∈ letterSubgroup a b A :=
  Subgroup.subset_closure (Or.inl (Or.inl ⟨n, rfl⟩))

omit R in
theorem b_mem_letter (n : Fin K) : b n ∈ letterSubgroup a b A :=
  Subgroup.subset_closure (Or.inl (Or.inr ⟨n, rfl⟩))

omit R in
theorem A_mem_letter (n : Fin K) : A n.succ ∈ letterSubgroup a b A :=
  Subgroup.subset_closure (Or.inr ⟨n, rfl⟩)

omit R in
theorem starWord_invariant (n : Fin K) :
    ∀ p ∈ starWord (a n) (b n), ∀ u ∈ flaggedSubgroup x a b A,
      conjugate u p.1 ∈ flaggedSubgroup x a b A :=
  fun p hp _ hu => conjugate_flagged_mem (starWord_mem (a_mem_letter n) (b_mem_letter n) p hp) hu

omit R in
theorem flagWord_invariant (n : Fin K) :
    ∀ p ∈ flagWord (A n.succ), ∀ u ∈ flaggedSubgroup x a b A,
      conjugate u p.1 ∈ flaggedSubgroup x a b A :=
  fun p hp _ hu => conjugate_flagged_mem (flagWord_mem (A_mem_letter n) p hp) hu

omit R in
theorem starOp_mem (n : Fin K) {f : G} (hf : f ∈ flaggedSubgroup x a b A) :
    starOp a b n f ∈ flaggedSubgroup x a b A :=
  conjugateWord_mem (starWord_invariant n) hf

omit R in
theorem flagOp_mem (n : Fin K) {f : G} (hf : f ∈ flaggedSubgroup x a b A) :
    flagOp A n f ∈ flaggedSubgroup x a b A :=
  conjugateWord_mem (flagWord_invariant n) hf

theorem starOp_comm (n m : Fin K) {f : G} (hf : f ∈ flaggedSubgroup x a b A) :
    starOp a b n (starOp a b m f) = starOp a b m (starOp a b n f) := by
  refine conjugateWord_comm R.flagged_comm' (starWord_invariant n) (starWord_invariant m)
    (fun p hp p' hp' => ?_) hf
  refine commute_of_mem_closures (s := {a m, b m}) (s' := {a n, b n}) ?_
    (starWord_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) p' hp')
    (starWord_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) p hp)
  intro g hg g' hg'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hg'
  refine R.comm_ab_ab ?_ ?_
  · rcases hg with rfl | rfl
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr ⟨m, rfl⟩
  · rcases hg' with rfl | rfl
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr ⟨n, rfl⟩

theorem flagOp_comm (n m : Fin K) {f : G} (hf : f ∈ flaggedSubgroup x a b A) :
    flagOp A n (flagOp A m f) = flagOp A m (flagOp A n f) := by
  refine conjugateWord_comm R.flagged_comm' (flagWord_invariant n) (flagWord_invariant m)
    (fun p hp p' hp' => ?_) hf
  refine commute_of_mem_closures (s := {A m.succ}) (s' := {A n.succ}) ?_
    (flagWord_mem (Subgroup.subset_closure (by simp)) p' hp')
    (flagWord_mem (Subgroup.subset_closure (by simp)) p hp)
  intro g hg g' hg'
  simp only [Set.mem_singleton_iff] at hg hg'
  subst hg hg'
  exact R.comm_A_A _ _

theorem flagOp_starOp_comm {n m : Fin K} (hnm : m ≠ n) {f : G}
    (hf : f ∈ flaggedSubgroup x a b A) :
    flagOp A n (starOp a b m f) = starOp a b m (flagOp A n f) := by
  refine conjugateWord_comm R.flagged_comm' (flagWord_invariant n) (starWord_invariant m)
    (fun p hp p' hp' => ?_) hf
  refine commute_of_mem_closures (s := {a m, b m}) (s' := {A n.succ}) ?_
    (starWord_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)) p' hp')
    (flagWord_mem (Subgroup.subset_closure (by simp)) p hp)
  intro g hg g' hg'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hg'
  subst hg'
  rcases hg with rfl | rfl
  · exact (R.comm_A_a n m hnm).symm
  · exact (R.comm_A_b n m hnm).symm

omit R in
theorem flagOp_generator {i : ℕ} {β : Finset (Fin (K + 1))} {n : Fin K}
    (hA : conjugate (x i β) (A n.succ) = x i β * x i (insert n.succ β)) :
    flagOp A n (x i β) = x i (insert n.succ β) := by
  simp [flagOp, conjugateWord, flagWord, conjugate_one, hA]

theorem composeList_flagOp_generator (i : ℕ) (l : List (Fin K)) (hl : l.Nodup)
    (β : Finset (Fin (K + 1))) (hβ : ∀ n ∈ l, n.succ ∉ β) :
    composeList (flagOp A) l (x i β) = x i (β ∪ (l.map Fin.succ).toFinset) := by
  induction l with
  | nil => simp [composeList_nil]
  | cons n l ih =>
    rw [List.nodup_cons] at hl
    rw [composeList_cons, ih hl.2 fun m hm => hβ m (List.mem_cons_of_mem n hm)]
    have hn : n.succ ∉ β ∪ (l.map Fin.succ).toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨hβ n List.mem_cons_self, fun m hm e => hl.1 (Fin.succ_injective _ e ▸ hm)⟩
    rw [flagOp_generator (R.conj_A i _ n.succ hn)]
    congr 1
    ext f
    simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map,
      List.mem_cons]
    constructor
    · rintro (rfl | h | ⟨m, hm, rfl⟩)
      · exact Or.inr ⟨n, Or.inl rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, Or.inr hm, rfl⟩
    · rintro (h | ⟨m, rfl | hm, rfl⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨m, hm, rfl⟩)

theorem configElement_split (E S : Finset (Fin K)) (hES : Disjoint E S) (i : ℕ)
    (ε : Fin K → ℕ) (hε : ∀ n ∈ E, ε n = 0) :
    configElement x a b A (i, fun n => ε n + if n ∈ S then 1 else 0) =
      composeList (flagOp A) (sortedList Eᶜ) (composeList (starOp a b) (exponentList ε)
        (composeList (starOp a b) (sortedList S) (x i (flagSet E)))) := by
  have h0 : x i {0} ∈ flaggedSubgroup x a b A :=
    generator_mem_flagged (Finset.mem_singleton_self 0)
  have hstar : ∀ n, ∀ f ∈ (flaggedSubgroup x a b A : Set G), starOp a b n f ∈
      (flaggedSubgroup x a b A : Set G) := fun n f hf => starOp_mem n hf
  have hflag : ∀ n, ∀ f ∈ (flaggedSubgroup x a b A : Set G), flagOp A n f ∈
      (flaggedSubgroup x a b A : Set G) := fun n f hf => flagOp_mem n hf
  have hcross : ∀ n ∈ sortedList E, ∀ m ∈ exponentList ε ++ sortedList S,
      ∀ f ∈ (flaggedSubgroup x a b A : Set G),
        flagOp A n (starOp a b m f) = starOp a b m (flagOp A n f) := by
    intro n hn m hm f hf
    refine R.flagOp_starOp_comm (fun e => ?_) hf
    subst e
    rw [mem_sortedList] at hn
    rcases List.mem_append.mp hm with hm | hm
    · exact mem_exponentList hm (hε _ hn)
    · exact Finset.disjoint_left.mp hES hn (mem_sortedList.mp hm)
  have hβ : ∀ n ∈ sortedList E, n.succ ∉ ({0} : Finset (Fin (K + 1))) := by
    intro n _
    simp only [Finset.mem_singleton]
    exact Fin.succ_ne_zero n
  have hset : ({0} : Finset (Fin (K + 1))) ∪ ((sortedList E).map Fin.succ).toFinset =
      flagSet E := by
    ext f
    simp [flagSet, mem_sortedList]
  rw [configElement]
  dsimp only
  rw [composeList_perm hstar (fun n m f hf => R.starOp_comm n m hf) (exponentList_perm ε S) h0,
    composeList_perm hflag (fun n m f hf => R.flagOp_comm n m hf) (finRange_perm E)
      (composeList_mem hstar _ h0),
    composeList_append (flagOp A) (sortedList Eᶜ) (sortedList E),
    composeList_comm hflag hstar (sortedList E) _ hcross h0,
    composeList_append (starOp a b) (exponentList ε) (sortedList S),
    R.composeList_flagOp_generator i _ (nodup_sortedList E) {0} hβ, hset]

theorem configElement_step {M : List (CounterCommand K)} (hM : MachineRelations x a b M)
    (hv : IsValidMachine M) {θ : CounterCommand K} (hθ : θ ∈ M) {κ : CounterConfig K}
    (h : θ.Applies κ) : configElement x a b A κ = configElement x a b A (θ.apply κ) := by
  obtain ⟨h1, h2, h3⟩ := h
  let ε : Fin K → ℕ := fun n => κ.2 n - if n ∈ θ.decrement then 1 else 0
  have hε : ∀ n ∈ θ.zeroTest, ε n = 0 := fun n hn => by
    simp only [ε, h2 n hn, zero_tsub]
  have hκ : κ = (θ.source, fun n => ε n + if n ∈ θ.decrement then 1 else 0) := by
    refine Prod.ext h1 (funext fun n => ?_)
    by_cases hn : n ∈ θ.decrement
    · have := h3 n hn
      simp only [ε, hn, ite_true]
      omega
    · simp only [ε, hn, ite_false]
      omega
  have hθκ : θ.apply κ = (θ.target, fun n => ε n + if n ∈ θ.increment then 1 else 0) := rfl
  rw [hθκ, hκ, R.configElement_split _ _ (hv θ hθ).1 _ _ hε,
    R.configElement_split _ _ (hv θ hθ).2 _ _ hε, hM.1 θ hθ]

omit R in
theorem composeList_one {φ : Fin K → G → G} (hφ : ∀ n, φ n 1 = 1) (l : List (Fin K)) :
    composeList φ l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [composeList_cons, ih, hφ]

theorem configElement_eq_of_eqvGen {M : List (CounterCommand K)}
    (hM : MachineRelations x a b M) (hv : IsValidMachine M) {κ κ' : CounterConfig K}
    (h : Relation.EqvGen (CounterStep M) κ κ') :
    configElement x a b A κ = configElement x a b A κ' := by
  induction h with
  | rel κ κ' h =>
    obtain ⟨θ, hθ, ha, rfl⟩ := h
    exact R.configElement_step hM hv hθ ha
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem configElement_eq_one {M : List (CounterCommand K)} (hM : MachineRelations x a b M)
    (hv : IsValidMachine M) {κ : CounterConfig K} (h : IsAccepted M κ) :
    configElement x a b A κ = 1 := by
  obtain ⟨δ, hδ⟩ := h
  rw [R.configElement_eq_of_eqvGen hM hv hδ, configElement]
  dsimp only
  rw [hM.2, composeList_one (φ := starOp a b) (fun n => conjugateWord_one _) _,
    composeList_one (φ := flagOp A) (fun n => conjugateWord_one _) _]

end ModuleRelations

end B0151
