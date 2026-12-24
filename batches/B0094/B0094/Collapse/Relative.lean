module

public import B0053.Pullback
public import B0053.Rounds

@[expose] public section

namespace B0094
open B0053

variable {n n' : ℕ}

theorem Forces.mono {S T : Family n} (h : Subfamily T S) {x : Fin n} {b : Bool}
    (hS : Forces S x b) : Forces T x b :=
  fun U s hs hx => hS U s (h U s hs) hx

theorem exists_extension_aux {w : ℕ} {S : Family n} (hS : Forth w S) {U : Finset (Fin n)}
    {s : Partial U} (hs : S U s) (D : Finset (Fin n)) :
    ∀ (W : Finset (Fin n)) (h : U ⊆ W), U ∪ D = W → W.card ≤ w →
      ∃ s' : Partial W, S W s' ∧ restrict h s' = s := by
  refine Finset.induction_on D ?_ ?_
  · intro W h hW _
    rw [Finset.union_empty] at hW
    subst hW
    exact ⟨s, hs, rfl⟩
  · intro a D _ ih W h hW hc
    have hsub : U ∪ D ⊆ W := by
      rw [← hW]
      exact Finset.union_subset_union (Finset.Subset.refl U) (Finset.subset_insert a D)
    obtain ⟨s0, hs0, hr0⟩ :=
      ih (U ∪ D) Finset.subset_union_left rfl ((Finset.card_le_card hsub).trans hc)
    by_cases haD : a ∈ U ∪ D
    · have hWe : W = U ∪ D := by
        rw [← hW]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert] at haD ⊢
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact haD
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      subst hWe
      exact ⟨s0, hs0, hr0⟩
    · have hWe : W = insert a (U ∪ D) := by
        rw [← hW]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      subst hWe
      have hlt : (U ∪ D).card < w := by
        rw [Finset.card_insert_of_notMem haD] at hc
        omega
      obtain ⟨s1, hs1, hr1⟩ := hS (U ∪ D) s0 hs0 hlt a
      refine ⟨s1, hs1, ?_⟩
      rw [← hr0, ← hr1]
      rfl

theorem exists_extension {w : ℕ} {S : Family n} (hS : Forth w S) {U W : Finset (Fin n)}
    (h : U ⊆ W) (hW : W.card ≤ w) {s : Partial U} (hs : S U s) :
    ∃ s' : Partial W, S W s' ∧ restrict h s' = s :=
  exists_extension_aux hS hs W W h (Finset.union_eq_right.2 h) hW

theorem forces_of_clause {w : ℕ} {F : CNF n} {S : Family n} (hS : Consistent w S)
    (hF : ∀ U s, S U s → PartialSatisfies F U s) {c : Clause n} (hc : c ∈ F) {y : Fin n}
    (hcard : (insert y (c.map Prod.fst).toFinset).card ≤ w)
    (hl : ∀ l ∈ c, l = (y, true) ∨ Forces S l.1 (!l.2)) : Forces S y true := by
  intro U s hs hy
  have h1 : ({y} : Finset (Fin n)) ⊆ U := Finset.singleton_subset_iff.2 hy
  have hs1 := hS.1 {y} U h1 s hs
  have h2 : ({y} : Finset (Fin n)) ⊆ insert y (c.map Prod.fst).toFinset :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)
  obtain ⟨s', hs', hr⟩ := exists_extension hS.2 h2 hcard hs1
  have hmem : ∀ l ∈ c, l.1 ∈ insert y (c.map Prod.fst).toFinset := by
    intro l hl
    exact Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map_of_mem hl))
  obtain ⟨l, hlc, hsl⟩ := hF _ s' hs' c hc hmem
  have hval : s ⟨y, hy⟩ = s' ⟨y, Finset.mem_insert_self _ _⟩ := by
    have e := congrFun hr ⟨y, Finset.mem_singleton_self y⟩
    exact e.symm
  rw [hval]
  rcases hl l hlc with rfl | hfl
  · exact hsl
  · have e := hfl _ s' hs' (hmem l hlc)
    rw [e] at hsl
    cases h : l.2 <;> simp [h] at hsl

def relative (S : Family n) (P : Finset (Fin n)) (α : Partial P) : Family n :=
  fun U s => ∃ ρ : Partial (P ∪ U), S (P ∪ U) ρ ∧
    restrict Finset.subset_union_left ρ = α ∧ restrict Finset.subset_union_right ρ = s

theorem relative_sub {S : Family n} (hS : DownwardClosed S) (P : Finset (Fin n))
    (α : Partial P) : Subfamily (relative S P α) S := by
  rintro U s ⟨ρ, hρ, -, rfl⟩
  exact hS U (P ∪ U) Finset.subset_union_right ρ hρ

theorem relative_consistent {k w : ℕ} {S : Family n} (hS : Consistent k S)
    {P : Finset (Fin n)} (α : Partial P) (hw : P.card + w ≤ k) :
    Consistent w (relative S P α) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨ρ, hρ, hα, rfl⟩
    have hPU : P ∪ U ⊆ P ∪ W := Finset.union_subset_union (Finset.Subset.refl P) h
    refine ⟨restrict hPU ρ, hS.1 _ _ hPU ρ hρ, ?_, rfl⟩
    rw [← hα]
    rfl
  · rintro U s ⟨ρ, hρ, hα, rfl⟩ hU x
    have hPU : P ∪ U ⊆ P ∪ insert x U :=
      Finset.union_subset_union (Finset.Subset.refl P) (Finset.subset_insert x U)
    have hc : (P ∪ insert x U).card ≤ k := by
      have e1 := Finset.card_union_le P (insert x U)
      have e2 := Finset.card_insert_le x U
      omega
    obtain ⟨ρ', hρ', hr⟩ := exists_extension hS.2 hPU hc hρ
    refine ⟨restrict Finset.subset_union_right ρ', ⟨ρ', hρ', ?_, rfl⟩, ?_⟩
    · rw [← hα, ← hr]
      rfl
    · rw [← hr]
      rfl

theorem relative_forces {S : Family n} {P : Finset (Fin n)} (α : Partial P) {y : Fin n}
    (hy : y ∈ P) : Forces (relative S P α) y (α ⟨y, hy⟩) := by
  rintro U s ⟨ρ, -, hα, rfl⟩ hyU
  rw [← hα]
  rfl

theorem marginal_marginal {U V W : Finset (Fin n)} (h : U ⊆ V) (h' : V ⊆ W)
    (f : Partial W → ℤ) : marginal h (marginal h' f) = marginal (h.trans h') f := by
  funext u
  rw [marginal_eq h, sum_marginal_mul, marginal_eq (h.trans h')]
  rfl

def pinned (r : System n) (P : Finset (Fin n)) (α : Partial P) (U : Finset (Fin n)) :
    Partial (P ∪ U) → ℤ :=
  fun ρ => if restrict Finset.subset_union_left ρ = α then r (P ∪ U) ρ else 0

def condition (r : System n) (P : Finset (Fin n)) (α : Partial P) : System n :=
  fun U => marginal Finset.subset_union_right (pinned r P α U)

theorem marginal_ite {P V W : Finset (Fin n)} (h : V ⊆ W) (hP : P ⊆ V) (α : Partial P)
    (f : Partial W → ℤ) :
    marginal h (fun w => if restrict (hP.trans h) w = α then f w else 0) =
      fun v => if restrict hP v = α then marginal h f v else 0 := by
  funext v
  unfold marginal
  by_cases hv : restrict hP v = α
  · rw [ite_eq_left hv]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only
    by_cases hw : restrict h w = v
    · have hw' : restrict (hP.trans h) w = α := (congrArg (restrict hP) hw).trans hv
      rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw']
    · rw [ite_eq_right hw, ite_eq_right hw]
  · rw [ite_eq_right hv]
    refine Finset.sum_eq_zero fun w _ => ?_
    dsimp only
    by_cases hw : restrict h w = v
    · have hw' : ¬ restrict (hP.trans h) w = α :=
        fun e => hv ((congrArg (restrict hP) hw).symm.trans e)
      rw [ite_eq_left hw, ite_eq_right hw']
    · rw [ite_eq_right hw]

theorem condition_compatible {k : ℕ} {r : System n} (hr : Compatible k r)
    {P : Finset (Fin n)} (α : Partial P) {w : ℕ} (hw : P.card + w ≤ k) :
    Compatible w (condition r P α) := by
  intro U W h hW
  have hPW : (P ∪ W).card ≤ k := (Finset.card_union_le P W).trans (by omega)
  have hPU : P ∪ U ⊆ P ∪ W := Finset.union_subset_union (Finset.Subset.refl P) h
  have hpin : marginal hPU (pinned r P α W) = pinned r P α U := by
    have e := marginal_ite hPU (Finset.subset_union_left : P ⊆ P ∪ U) α (r (P ∪ W))
    rw [hr (P ∪ U) (P ∪ W) hPU hPW] at e
    exact e
  show marginal h (marginal Finset.subset_union_right (pinned r P α W)) =
    marginal Finset.subset_union_right (pinned r P α U)
  rw [marginal_marginal, ← hpin, marginal_marginal]

theorem condition_normalized {k : ℕ} {r : System n} (hr : Compatible k r)
    {P : Finset (Fin n)} {α : Partial P} (hP : P.card ≤ k) (hα : r P α = 1) :
    Normalized (condition r P α) := by
  have hPe : (P ∪ ∅).card ≤ k := by
    rw [Finset.union_empty]
    exact hP
  have e := congrFun (hr P (P ∪ ∅) Finset.subset_union_left hPe) α
  rw [hα] at e
  show ∑ s : Partial ∅, marginal Finset.subset_union_right (pinned r P α ∅) s = 1
  rw [sum_marginal]
  exact e

theorem condition_supported {S : Family n} {r : System n} (hs : Supported S r)
    {P : Finset (Fin n)} {α : Partial P} (U : Finset (Fin n)) (s : Partial U)
    (h : condition r P α U s ≠ 0) :
    ∃ ρ : Partial (P ∪ U), restrict Finset.subset_union_left ρ = α ∧
      restrict Finset.subset_union_right ρ = s ∧ S (P ∪ U) ρ := by
  have h' : ∑ ρ : Partial (P ∪ U),
      (if restrict Finset.subset_union_right ρ = s then pinned r P α U ρ else 0) ≠ 0 := h
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  by_cases h1 : restrict Finset.subset_union_right ρ = s
  · rw [ite_eq_left h1] at hρ
    by_cases h2 : restrict Finset.subset_union_left ρ = α
    · refine ⟨ρ, h2, h1, hs _ _ ?_⟩
      unfold pinned at hρ
      rwa [ite_eq_left h2] at hρ
    · unfold pinned at hρ
      rw [ite_eq_right h2] at hρ
      exact absurd rfl hρ
  · rw [ite_eq_right h1] at hρ
    exact absurd rfl hρ

theorem condition_supported_relative {S : Family n} {r : System n} (hs : Supported S r)
    (P : Finset (Fin n)) (α : Partial P) : Supported (relative S P α) (condition r P α) := by
  intro U s h
  obtain ⟨ρ, h1, h2, h3⟩ := condition_supported hs U s h
  exact ⟨ρ, h3, h1, h2⟩

theorem pinned_mass {k : ℕ} {r : System n} (hr : Compatible k r) {W P : Finset (Fin n)}
    (hW : W.card ≤ k) (hPW : P ⊆ W) {α : Partial W}
    (hpin : ∀ u, r W u = if u = α then 1 else 0) : r P (restrict hPW α) = 1 := by
  rw [← hr P W hPW hW]
  unfold marginal
  rw [Finset.sum_eq_single α]
  · simp [hpin]
  · intro u _ hu
    simp [hpin, hu]
  · simp

theorem moment_condition_eq_zero {k : ℕ} {r : System n} (hr : Compatible k r)
    {W P : Finset (Fin n)} (hW : W.card ≤ k) {α : Partial W}
    (hpin : ∀ u, r W u = if u = α then 1 else 0) (β : Partial P) {x : Fin n}
    (hPx : P ∪ {x} ⊆ W) (hxW : x ∈ W) (hα : α ⟨x, hxW⟩ = false) :
    moment (condition r P β) x = 0 := by
  unfold moment condition
  rw [sum_marginal_mul]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  unfold pinned
  split_ifs
  · rw [← hr _ _ hPx hW]
    by_cases hρ : restrict hPx α = ρ
    · have hx : x ∈ P ∪ {x} := Finset.mem_union_right _ (Finset.mem_singleton_self x)
      rw [valueAt_restrict _ _ (Finset.mem_singleton_self x), ← hρ,
        valueAt_restrict _ _ hx, valueAt_mem _ hxW, hα]
      simp [bitValue]
    · have zero : marginal hPx (r W) ρ = 0 := by
        unfold marginal
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hw : w = α
        · subst hw
          simp [hρ]
        · simp [hpin, hw]
      rw [zero, zero_mul]
  · rw [zero_mul]

theorem sum_push_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (φ : α → β)
    (f : α → ℤ) (g : β → ℤ) : ∑ b, push φ f b * g b = ∑ a, f a * g (φ a) := by
  unfold push
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]

theorem moment_pullSystem (e : Fin n ↪ Fin n') {w : ℕ} (hw : 1 ≤ w) {r : System n'}
    (hr : Compatible w r) (x : Fin n) : moment (pullSystem e r) x = moment r (e x) := by
  have hc : (({x} : Finset (Fin n)).map e).card ≤ w := by
    rw [Finset.card_map, Finset.card_singleton]
    exact hw
  have hx : e x ∈ ({x} : Finset (Fin n)).map e :=
    Finset.mem_map_of_mem e (Finset.mem_singleton_self x)
  rw [moment_eq_sum hr hc hx]
  unfold moment pullSystem
  rw [sum_push_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [valueAt_mem _ (Finset.mem_singleton_self x), valueAt_mem _ hx]
  rfl

theorem pull_restrict (e : Fin n ↪ Fin n') {U W : Finset (Fin n)} (h : U ⊆ W)
    (s : Partial (W.map e)) :
    pull e U (restrict (Finset.map_subset_map.2 h) s) = restrict h (pull e W s) := rfl

theorem pullback_mono (e : Fin n ↪ Fin n') {S T : Family n'} (h : Subfamily S T) :
    Subfamily (pullback e S) (pullback e T) := by
  rintro U s ⟨s', hs', rfl⟩
  exact ⟨s', h _ s' hs', rfl⟩

theorem pullback_consistent (e : Fin n ↪ Fin n') {w : ℕ} {S : Family n'}
    (hS : Consistent w S) : Consistent w (pullback e S) := by
  refine ⟨?_, ?_⟩
  · rintro U W h s ⟨s', hs', rfl⟩
    exact ⟨_, hS.1 _ _ (Finset.map_subset_map.2 h) s' hs', pull_restrict e h s'⟩
  · rintro U s ⟨s', hs', rfl⟩ hU x
    have hm : U.map e ⊆ (insert x U).map e :=
      Finset.map_subset_map.2 (Finset.subset_insert x U)
    have hc : ((insert x U).map e).card ≤ w := by
      rw [Finset.card_map]
      have := Finset.card_insert_le x U
      omega
    obtain ⟨s'', hs'', hr⟩ := exists_extension hS.2 hm hc hs'
    refine ⟨pull e (insert x U) s'', ⟨s'', hs'', rfl⟩, ?_⟩
    rw [← hr]
    rfl

theorem forces_pullback (e : Fin n ↪ Fin n') {S : Family n'} {x : Fin n} {b : Bool}
    (h : Forces S (e x) b) : Forces (pullback e S) x b := by
  rintro U s ⟨s', hs', rfl⟩ hx
  exact h _ s' hs' (Finset.mem_map_of_mem e hx)

theorem rounds_sub_partialSolutions (F : CNF n) (k r : ℕ) :
    Subfamily (rounds F k r) (partialSolutions F k) := by
  induction r with
  | zero =>
    rw [rounds_zero]
    exact closure_sub k _
  | succ r ih => exact fun U s hs => ih U s (rounds_antitone F k r U s hs)

end B0094
