module

public import B0192.Hughes.ExpansionDescent

@[expose] public section

namespace B0192

noncomputable section

theorem not_le_kernelSubgroup {G : Type*} [Group G] {G₀ : Subgroup G}
    {α : G₀ →* Multiplicative ℤ} (hα : Function.Surjective α) : ¬G₀ ≤ kernelSubgroup α :=
  fun h => by
    obtain ⟨x, hx⟩ := hα (Multiplicative.ofAdd 1)
    obtain ⟨hx₀, h1⟩ := mem_kernelSubgroup.1 (h x.2)
    have h2 : α x = 1 := h1
    rw [hx] at h2
    exact one_ne_zero (ofAdd_eq_one.1 h2)

variable {U G : Type*} [Group U] [Group G] (deg : U →* G) {D : Type*} [DivisionRing D]
  (φ : U →* Dˣ) {ε : U} (hε : deg ε = 1) (hφε : (φ ε : D) = -1)
  (hdeg : Function.Surjective deg)

include hε hφε hdeg

theorem exists_smaller_relation (hchar : HasPowerIndependentCharacters deg φ)
    {M : Subgroup G} {s : Finset ℕ} {p : ℕ → RationalTerm U} {g : ℕ → U}
    (hR : IsLinearRelation deg φ M s p g) :
    ∃ (M' : Subgroup G) (s' : Finset ℕ) (p' : ℕ → RationalTerm U) (g' : ℕ → U),
      IsLinearRelation deg φ M' s' p' g' ∧
        Multiset.IsDershowitzMannaLT (relationWeight s' p') (relationWeight s p) := by
  classical
  obtain ⟨q, g₁, i₀, hR₁, hw, hi₀, hg₀, hP'⟩ := exists_normalized hR
  rw [← hw]
  obtain ⟨A, hA⟩ : ∃ A : Set G, A = ⋃ i ∈ (s : Set ℕ), deg '' (q i).unitSet := ⟨_, rfl⟩
  have hAfin : A.Finite := by
    rw [hA]
    exact Set.Finite.biUnion s.finite_toSet fun i _ => ((q i).unitSet_finite).image _
  have hAmem : ∀ i ∈ s, ∀ u ∈ (q i).unitSet, deg u ∈ A := fun i hi u hu => by
    rw [hA]
    exact Set.mem_biUnion (Finset.mem_coe.2 hi) ⟨u, hu, rfl⟩
  have hAsub : ∀ x ∈ A, ∃ i ∈ s, ∃ u ∈ (q i).unitSet, deg u = x := fun x hx => by
    rw [hA] at hx
    obtain ⟨i, hi, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨i, Finset.mem_coe.1 hi, u, hu, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Subgroup G, P = Subgroup.closure A := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : Subgroup G,
      G₀ = Subgroup.closure (A ∪ (fun i => deg (g₁ i)) '' s) := ⟨_, rfl⟩
  have hPG : P ≤ G₀ := by
    rw [hP, hG₀]
    exact Subgroup.closure_mono Set.subset_union_left
  have hPM : P ≤ M := by
    rw [hP]
    refine (Subgroup.closure_le M).2 fun x hx => ?_
    obtain ⟨i, hi, u, hu, rfl⟩ := hAsub x hx
    exact hR₁.unitSet_subset i hi hu
  have hgG : ∀ i ∈ s, deg (g₁ i) ∈ G₀ := fun i hi => by
    rw [hG₀]
    exact Subgroup.subset_closure (Set.mem_union_right _ ⟨i, hi, rfl⟩)
  have hpP : ∀ i ∈ s, (q i).unitSet ⊆ P.comap deg := fun i hi u hu => by
    show deg u ∈ P
    rw [hP]
    exact Subgroup.subset_closure (hAmem i hi u hu)
  have hFG : G₀.FG := by
    rw [hG₀]
    exact (Subgroup.fg_iff _).2 ⟨_, rfl, hAfin.union (s.finite_toSet.image _)⟩
  obtain ⟨i₁, hi₁, hi₁ne⟩ : ∃ i₁ ∈ s, i₁ ≠ i₀ := by
    by_contra h
    push Not at h
    have hs : s = {i₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi₀, h⟩
    have h1 := hR₁.sum_eq
    rw [hs, Finset.sum_singleton, hg₀, map_one, Units.val_one, mul_one] at h1
    exact hR₁.termValue_ne i₀ hi₀ h1
  have hne : G₀ ≠ ⊥ := by
    intro h
    have h1 := hgG i₁ hi₁
    rw [h, Subgroup.mem_bot] at h1
    exact hi₁ne (hR₁.mul_inv_mem i₁ hi₁ i₀ hi₀ (by
      rw [h1, hg₀, map_one, inv_one, mul_one]
      exact M.one_mem))
  obtain ⟨α, hα, hαI⟩ := hchar G₀ hFG hne
  have hcontra : (∀ i (hi : i ∈ s), α ⟨deg (g₁ i), hgG i hi⟩ = 1) →
      (∀ i ∈ s, ∀ u ∈ (q i).unitSet, deg u ∈ kernelSubgroup α) → False := fun h1 h2 => by
    refine not_le_kernelSubgroup hα fun y hy => ?_
    rw [hG₀] at hy
    refine (Subgroup.closure_le _).2 (Set.union_subset (fun x hx => ?_) ?_) hy
    · obtain ⟨i, hi, u, hu, rfl⟩ := hAsub x hx
      exact h2 i hi u hu
    · rintro _ ⟨i, hi, rfl⟩
      exact mem_kernelSubgroup.2 ⟨hgG i hi, h1 i hi⟩
  by_cases hM : ∃ h, ∃ hh : h ∈ P, α ⟨h, hPG hh⟩ ≠ 1
  · obtain ⟨M', I', q', g', hI', hR', hle, heq⟩ := exists_relation_of_expansion deg φ hε hφε
      hdeg hR₁ hi₀ hg₀ hPM hPG α hα hαI hgG (fun i hi => ⟨hP' i hi, hpP i hi⟩) hM
    refine ⟨M', I', q', g', hR', ?_⟩
    show Multiset.IsDershowitzMannaLT (I'.val.map fun i => (q' i).tree)
      (s.val.map fun i => (q i).tree)
    exact isDershowitzMannaLT_map (f := fun i => (q i).tree) (f' := fun i => (q' i).tree) hI'
      hle fun h => hcontra (fun i hi => (heq h i hi).1) fun i hi u hu => (heq h i hi).2 hu
  · push Not at hM
    have hq : ∀ i ∈ s, (q i).unitSet ⊆ (kernelSubgroup α).comap deg := fun i hi u hu =>
      mem_kernelSubgroup.2 ⟨_, hM _ (hpP i hi hu)⟩
    obtain ⟨s', hs's, hR', hiff⟩ := exists_relation_of_kernel hdeg hR₁ hi₀ hg₀ α hα hαI.self
      hgG hq
    refine ⟨M, s', q, g₁, hR', ?_⟩
    show Multiset.IsDershowitzMannaLT (s'.val.map fun i => (q i).tree)
      (s.val.map fun i => (q i).tree)
    exact isDershowitzMannaLT_map hs's (fun _ _ => le_rfl) fun ⟨hss, _⟩ => hcontra
      (fun i hi => (hiff i hi).1 (by rw [hss]; exact hi)) fun i hi u hu =>
        mem_kernelSubgroup.2 ⟨_, hM _ (hpP i hi hu)⟩

theorem not_isLinearRelation (hchar : HasPowerIndependentCharacters deg φ)
    (μ : Multiset NatOrdinal) :
    ∀ (M : Subgroup G) (s : Finset ℕ) (p : ℕ → RationalTerm U) (g : ℕ → U),
      relationWeight s p = μ → ¬IsLinearRelation deg φ M s p g := by
  refine WellFounded.induction (C := fun μ => ∀ (M : Subgroup G) (s : Finset ℕ)
    (p : ℕ → RationalTerm U) (g : ℕ → U), relationWeight s p = μ →
      ¬IsLinearRelation deg φ M s p g) Multiset.wellFounded_isDershowitzMannaLT μ ?_
  intro μ ih M s p g hμ hR
  obtain ⟨M', s', p', g', hR', hlt⟩ := exists_smaller_relation deg φ hε hφε hdeg hchar hR
  exact ih _ (hμ ▸ hlt) M' s' p' g' rfl hR'

open scoped Classical in
theorem eq_zero_of_hasPowerIndependentCharacters (hchar : HasPowerIndependentCharacters deg φ)
    (N : Subgroup G) (n : ℕ) (g : Fin n → U)
    (hg : ∀ i j, deg (g i) * (deg (g j))⁻¹ ∈ N → i = j)
    (c : Fin n → D) (hc : ∀ i, c i ∈ unitClosure deg φ N)
    (hsum : ∑ i, c i * (φ (g i) : D) = 0) (i : Fin n) : c i = 0 := by
  by_contra hci
  choose r hr hvr using fun k : Fin n => exists_value_eq hε hφε N (hc k)
  obtain ⟨p, hp⟩ : ∃ p : ℕ → RationalTerm U, ∀ k : Fin n, p k = r k :=
    ⟨fun k => if h : k < n then r ⟨k, h⟩ else RationalTerm.ofUnit 1, fun k => dite_eq_left k.2⟩
  obtain ⟨g', hg'⟩ : ∃ g' : ℕ → U, ∀ k : Fin n, g' k = g k :=
    ⟨fun k => if h : k < n then g ⟨k, h⟩ else 1, fun k => dite_eq_left k.2⟩
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ,
      s = (Finset.univ.filter fun k : Fin n => c k ≠ 0).map Fin.valEmbedding := ⟨_, rfl⟩
  have hmem : ∀ k ∈ s, ∃ j : Fin n, (j : ℕ) = k ∧ c j ≠ 0 := fun k hk => by
    rw [hs] at hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
    exact ⟨j, rfl, (Finset.mem_filter.1 hj).2⟩
  have htv : ∀ j : Fin n, termValue φ (p j) = c j := fun j => by
    rw [hp j]
    exact termValue_eq φ (hvr j)
  refine not_isLinearRelation deg φ hε hφε hdeg hchar _ N s p g' rfl ⟨⟨i, ?_⟩, fun k hk => ?_,
    fun k hk => ?_, fun k hk => ?_, fun k hk k' hk' h => ?_, ?_⟩
  · rw [hs]
    exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hci⟩)
  · obtain ⟨j, rfl, -⟩ := hmem k hk
    rw [hp j]
    exact hr j
  · obtain ⟨j, rfl, -⟩ := hmem k hk
    rw [htv j, hp j]
    exact hvr j
  · obtain ⟨j, rfl, hj⟩ := hmem k hk
    rw [htv j]
    exact hj
  · obtain ⟨j, rfl, -⟩ := hmem k hk
    obtain ⟨j', rfl, -⟩ := hmem k' hk'
    rw [hg' j, hg' j'] at h
    exact congrArg Fin.val (hg j j' h)
  · rw [hs, Finset.sum_map]
    calc ∑ j ∈ Finset.univ.filter (fun k : Fin n => c k ≠ 0),
          termValue φ (p (Fin.valEmbedding j)) * (φ (g' (Fin.valEmbedding j)) : D)
        = ∑ j ∈ Finset.univ.filter (fun k : Fin n => c k ≠ 0), c j * (φ (g j) : D) :=
          Finset.sum_congr rfl fun j _ => by
            show termValue φ (p j) * (φ (g' j) : D) = c j * (φ (g j) : D)
            rw [htv j, hg' j]
      _ = ∑ j, c j * (φ (g j) : D) :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            have h0 : c j = 0 := by
              by_contra h
              exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
            rw [h0, zero_mul]
      _ = 0 := hsum

theorem linearIndependent_of_isFinitelyPowerIndependent (hG : IsLocallyIndicable G)
    (hφ : IsFinitelyPowerIndependent deg φ) (N : Subgroup G) (n : ℕ) (g : Fin n → U)
    (hg : ∀ i j, deg (g i) * (deg (g j))⁻¹ ∈ N → i = j) :
    LinearIndependent (unitClosure deg φ N) fun j => (φ (g j) : D) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := eq_zero_of_hasPowerIndependentCharacters deg φ hε hφε hdeg
    (hasPowerIndependentCharacters hε hφε hG hφ) N n g hg (fun j => (c j : D))
    (fun j => (c j).2) hc i
  exact Subtype.ext h

end

end B0192
