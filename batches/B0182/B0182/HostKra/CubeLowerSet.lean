module

public import B0182.HostKra.CubeSimplicial

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory MeasurableSpace

section Discrete

theorem cubeReflection_cubePermutation_swap {m : ℕ} (i : Fin (m + 1))
    (v : Fin (m + 1) → Bool) :
    cubeReflection (Fin.last m) (cubePermutation (Equiv.swap i (Fin.last m)) v) =
      cubePermutation (Equiv.swap i (Fin.last m)) (cubeReflection i v) := by
  funext k
  by_cases hk : k = Fin.last m
  · subst hk
    simp [cubeReflection, cubePermutation]
  · have hk' : Equiv.swap i (Fin.last m) k ≠ i := by
      intro h
      apply hk
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
      exact h
    simp [cubeReflection, cubePermutation, hk, hk']

theorem faceMap_true_eq_cubeReflection {m : ℕ} (u : Fin m → Bool) :
    faceMap m true u = cubeReflection (Fin.last m) (faceMap m false u) := by
  unfold cubeReflection faceMap
  rw [Fin.insertNth_apply_same, Fin.update_insertNth]
  rfl

theorem eq_faceMap_removeNth {m : ℕ} (ω : Fin (m + 1) → Bool) :
    ω = faceMap m (ω (Fin.last m)) (Fin.removeNth (Fin.last m) ω) :=
  (Fin.insertNth_self_removeNth _ _).symm

theorem cubeReflection_le {n : ℕ} (i : Fin n) {v : Fin n → Bool} (hv : v i = true) :
    cubeReflection i v ≤ v := fun j => by
  by_cases hj : j = i
  · subst hj
    simp [cubeReflection, hv]
  · simp [cubeReflection, hj]

theorem exists_coordinate_of_isLowerSet {n : ℕ} {H : Set (Fin n → Bool)} (hH : IsLowerSet H)
    (hne : H.Nonempty) (hnp : ∀ v, H ≠ Set.Iic v) :
    ∃ i, (∃ u ∈ H, u i = true) ∧ ∃ v ∈ H, v i = false ∧ cubeReflection i v ∉ H := by
  classical
  by_contra hcon
  push Not at hcon
  set w : Fin n → Bool := fun i => decide (∃ u ∈ H, u i = true) with hw
  apply hnp w
  ext u
  constructor
  · intro hu j
    cases huj : u j
    · exact Bool.false_le _
    · have : w j = true := by
        simp only [hw, decide_eq_true_eq]
        exact ⟨u, hu, huj⟩
      simp [this]
  · have key : ∀ (k : ℕ) (u : Fin n → Bool),
        (Finset.univ.filter fun j => u j = true).card = k → u ≤ w → u ∈ H := by
      intro k
      induction k with
      | zero =>
        intro u hu _
        obtain ⟨x, hx⟩ := hne
        refine hH (fun j => ?_) hx
        have : u j = false := by
          by_contra h
          have hj : j ∈ Finset.univ.filter fun j => u j = true := by
            simpa using h
          rw [Finset.card_eq_zero] at hu
          rw [hu] at hj
          exact Finset.notMem_empty _ hj
        rw [this]
        exact Bool.false_le _
      | succ k ih =>
        intro u hu huw
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [hu]; exact Nat.succ_pos k)
        have hui : u i = true := by simpa using hi
        set u' := Function.update u i false with hu'
        have hfil : (Finset.univ.filter fun j => u' j = true) =
            (Finset.univ.filter fun j => u j = true).erase i := by
          ext j
          by_cases hj : j = i
          · subst hj
            simp [hu']
          · simp [hu', Function.update_apply, hj]
        have hcard : (Finset.univ.filter fun j => u' j = true).card = k := by
          rw [hfil, Finset.card_erase_of_mem hi, hu]
          omega
        have hu'u : u' ≤ u := by
          have := cubeReflection_le i hui
          rw [cubeReflection, hui] at this
          exact this
        have hu'H := ih u' hcard (hu'u.trans huw)
        have hwi : w i = true := by
          have h := huw i
          rw [hui] at h
          cases hwi' : w i
          · rw [hwi'] at h
            exact Bool.le_iff_imp.1 h rfl
          · rfl
        have hex : ∃ y ∈ H, y i = true := by
          simpa [hw] using hwi
        have href := hcon i hex u' hu'H (by simp [hu'])
        have e : cubeReflection i u' = u := by
          funext j
          by_cases hj : j = i
          · subst hj
            simp [cubeReflection, hu', hui]
          · simp [cubeReflection, hu', hj]
        rw [e] at href
        exact href
    intro hu
    exact key _ u rfl hu

end Discrete

section CubeMeasure

variable {Γ X : Type*} [AddCommGroup Γ] [Countable Γ] [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Γ X] [MeasurableConstVAdd Γ X] (μ : ProbabilityMeasure X)
  [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
  (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n)

include hE hcover in
theorem condIndepIndexSets_cubeMeasure_coordinate : ∀ (n : ℕ) (i : Fin n)
    (B : Set (Fin n → Bool)), (∀ v ∈ B, cubeReflection i v ∈ B) →
      CondIndepIndexSets (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        {v | v i = false} B
  | 0, i, _, _ => i.elim0
  | m + 1, i, B, hB => by
    have hΦΦ : ∀ ω, cubePermutation (Equiv.swap i (Fin.last m))
        (cubePermutation (Equiv.swap i (Fin.last m)) ω) = ω :=
      cubePermutation_swap_cubePermutation_swap i (Fin.last m)
    have hinj : Function.Injective (cubePermutation (Equiv.swap i (Fin.last m))) :=
      fun a b h => by rw [← hΦΦ a, h, hΦΦ b]
    set B' := cubePermutation (Equiv.swap i (Fin.last m)) '' B with hB'def
    have hsat : ∀ ω ∈ B', cubeReflection (Fin.last m) ω ∈ B' := by
      rintro _ ⟨v, hv, rfl⟩
      rw [cubeReflection_cubePermutation_swap]
      exact ⟨_, hB v hv, rfl⟩
    set T : Set (Fin m → Bool) := {u | faceMap m false u ∈ B'} with hT
    have hB' : B' = faceMap m false '' T ∪ faceMap m true '' T := by
      ext ω
      constructor
      · intro hω
        rw [eq_faceMap_removeNth ω] at hω ⊢
        cases hl : ω (Fin.last m)
        · rw [hl] at hω
          exact Or.inl ⟨_, hω, rfl⟩
        · rw [hl] at hω
          refine Or.inr ⟨_, ?_, rfl⟩
          show faceMap m false _ ∈ B'
          have h := hsat _ hω
          rwa [faceMap_true_eq_cubeReflection, cubeReflection_cubeReflection] at h
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
        · exact hu
        · rw [faceMap_true_eq_cubeReflection]
          exact hsat _ hu
    have hlast := condIndepIndexSets_cubeMeasure_last μ E hE hcover m T
    rw [← hB'] at hlast
    have hmap := map_comp_cubePermutation_cubeMeasure μ E hE hcover (m + 1)
      (Equiv.swap i (Fin.last m))
    have h := (condIndepIndexSets_image_iff
      (μ := (cubeMeasure Γ μ (m + 1) : Measure ((Fin (m + 1) → Bool) → X))) hinj
      (V₁ := Set.range (faceMap m false)) (V₂ := B')).2
        (condIndepIndexSets_of_measure_eq hmap hlast)
    have e1 : cubePermutation (Equiv.swap i (Fin.last m)) '' B' = B := by
      rw [hB'def, Set.image_image]
      simp only [hΦΦ, Set.image_id']
    have e2 : cubePermutation (Equiv.swap i (Fin.last m)) '' Set.range (faceMap m false) =
        {v | v i = false} := by
      ext v
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        show faceMap m false u (Equiv.swap i (Fin.last m) i) = false
        rw [Equiv.swap_apply_left]
        exact Fin.insertNth_apply_same _ _ _
      · intro hv
        refine ⟨cubePermutation (Equiv.swap i (Fin.last m)) v, ?_, hΦΦ v⟩
        rw [mem_range_faceMap]
        show v (Equiv.swap i (Fin.last m) (Fin.last m)) = false
        rw [Equiv.swap_apply_right]
        exact hv
    rwa [e1, e2] at h

include hE hcover in
theorem condIndepIndexSets_cubeMeasure_of_isLowerSet (n : ℕ) {H₁ H₂ : Set (Fin n → Bool)}
    (h₁ : IsLowerSet H₁) (h₂ : IsLowerSet H₂) :
    CondIndepIndexSets (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X)) H₁ H₂ := by
  classical
  have hΛ : IsSetLattice {H : Set (Fin n → Bool) | IsLowerSet H} := fun T₁ hT₁ T₂ hT₂ =>
    ⟨fun _ _ hba ha => ha.imp (hT₁ hba) (hT₂ hba), fun _ _ hba ha => ⟨hT₁ hba ha.1, hT₂ hba ha.2⟩⟩
  have main : ∀ k (H : Set (Fin n → Bool)), H.ncard = k → IsLowerSet H →
      HasCondIndepSubsets (cubeMeasure Γ μ n : Measure ((Fin n → Bool) → X))
        {H : Set (Fin n → Bool) | IsLowerSet H} H := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro H hk hH
    by_cases hprin : ∃ v, H = Set.Iic v
    · obtain ⟨v, rfl⟩ := hprin
      intro T₁ hT₁ T₂ hT₂ hs1 hs2
      by_cases hv1 : v ∈ T₁
      · have e : T₁ = Set.Iic v :=
          Set.Subset.antisymm hs1 fun w hw => hT₁ hw hv1
        exact condIndepIndexSets_of_superset (hs2.trans e.symm.subset)
      by_cases hv2 : v ∈ T₂
      · have e : T₂ = Set.Iic v :=
          Set.Subset.antisymm hs2 fun w hw => hT₂ hw hv2
        exact condIndepIndexSets_of_subset (hs1.trans e.symm.subset)
      have hss : T₁ ∪ T₂ ⊂ Set.Iic v := (Set.ssubset_iff_of_subset
        (Set.union_subset hs1 hs2)).2 ⟨v, Set.mem_Iic.2 le_rfl, fun h => h.elim hv1 hv2⟩
      have hlt := Set.ncard_lt_ncard hss
      rw [hk] at hlt
      exact ih _ hlt (T₁ ∪ T₂) rfl ((hΛ T₁ hT₁ T₂ hT₂).1) T₁ hT₁ T₂ hT₂
        Set.subset_union_left Set.subset_union_right
    by_cases hemp : H = ∅
    · subst hemp
      intro T₁ _ T₂ _ hs1 hs2
      rw [Set.subset_empty_iff.1 hs1, Set.subset_empty_iff.1 hs2]
      exact condIndepIndexSets_of_subset subset_rfl
    obtain ⟨i, ⟨u₀, hu₀H, hu₀i⟩, v₀, hv₀H, -, hv₀r⟩ :=
      exists_coordinate_of_isLowerSet hH (Set.nonempty_iff_ne_empty.2 hemp)
        fun v hv => hprin ⟨v, hv⟩
    set B : Set (Fin n → Bool) := {v | v ∈ H ∧ cubeReflection i v ∈ H} with hBdef
    set C : Set (Fin n → Bool) := H ∩ {v | v i = false} with hCdef
    have hBl : IsLowerSet B := by
      intro a b hba ha
      refine ⟨hH hba ha.1, ?_⟩
      have hc : Function.update a i true ∈ H := by
        cases hai : a i
        · have h := ha.2
          simpa [cubeReflection, hai] using h
        · have e : Function.update a i true = a := by
            rw [← hai]
            exact Function.update_eq_self i a
          rw [e]
          exact ha.1
      refine hH (fun j => ?_) hc
      by_cases hj : j = i
      · subst hj
        simp
      · simp [cubeReflection, hj, hba j]
    have hCl : IsLowerSet C := by
      intro a b hba ha
      refine ⟨hH hba ha.1, ?_⟩
      have h := hba i
      have hai : a i = false := ha.2
      rw [hai] at h
      exact Bool.eq_false_iff.2 fun hb => by
        rw [hb] at h
        exact Bool.false_ne_true (Bool.le_iff_imp.1 h rfl)
    have hBC : B ∪ C = H := by
      ext v
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro hv
        cases hvi : v i
        · exact Or.inr ⟨hv, hvi⟩
        · exact Or.inl ⟨hv, hH (cubeReflection_le i hvi) hv⟩
    have hBH : B ⊂ H := (Set.ssubset_iff_of_subset (s := B) (t := H) fun v hv => hv.1).2
      ⟨v₀, hv₀H, fun h => hv₀r h.2⟩
    have hCH : C ⊂ H := (Set.ssubset_iff_of_subset (s := C) (t := H) fun v hv => hv.1).2
      ⟨u₀, hu₀H, fun h => by
        have h2 : u₀ i = false := h.2
        rw [hu₀i] at h2
        simp at h2⟩
    have hAB := condIndepIndexSets_cubeMeasure_coordinate μ E hE hcover n i B
      fun v hv => ⟨hv.2, by rw [cubeReflection_cubeReflection]; exact hv.1⟩
    have r := condIndepIndexSets_three (C := C) hAB
      (condIndepIndexSets_of_subset fun v hv => ⟨hv.2.1, hv.1⟩)
      (condIndepIndexSets_of_superset fun v hv => Or.inl hv.2) fun v hv => hv.2.2
    have hltB := Set.ncard_lt_ncard hBH
    have hltC := Set.ncard_lt_ncard hCH
    rw [hk] at hltB hltC
    have hres := hasCondIndepSubsets_union hΛ hBl hCl (ih _ hltB B rfl hBl)
      (ih _ hltC C rfl hCl) r.1
    rwa [hBC] at hres
  exact main _ (H₁ ∪ H₂) rfl ((hΛ H₁ h₁ H₂ h₂).1) H₁ h₁ H₂ h₂ Set.subset_union_left
    Set.subset_union_right

end CubeMeasure

end B0182
