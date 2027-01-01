module

public import B0206.Embedding.Reflexive

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base B0206.Statements

section WordMetric

variable {Γ : Type} [Group Γ] (S : Finset Γ)

theorem exists_word (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤) (x : Γ) :
    ∃ l : List Γ, (∀ s ∈ l, s ∈ S) ∧ l.prod = x := by
  have hx : x ∈ Subgroup.closure (S : Set Γ) := by rw [hgen]; exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact ⟨[x], by simpa using hx, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l₁, h₁, rfl⟩ := hx
    obtain ⟨l₂, h₂, rfl⟩ := hy
    refine ⟨l₁ ++ l₂, fun s hs => ?_, List.prod_append⟩
    rcases List.mem_append.1 hs with h | h
    · exact h₁ s h
    · exact h₂ s h
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    refine ⟨(l.map fun s => s⁻¹).reverse, fun s hs => ?_, (List.prod_inv_reverse l).symm⟩
    rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact hS t (hl t ht)

theorem wordMetricOf_nonempty (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (g h : Γ) :
    {n | ∃ l : List Γ, l.length = n ∧ (∀ s ∈ l, s ∈ S) ∧ g * l.prod = h}.Nonempty := by
  obtain ⟨l, hl, hp⟩ := exists_word S hS hgen (g⁻¹ * h)
  exact ⟨l.length, l, rfl, hl, by rw [hp, mul_inv_cancel_left]⟩

theorem exists_word_eq (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (g h : Γ) : ∃ l : List Γ, l.length = wordMetricOf S g h ∧ (∀ s ∈ l, s ∈ S) ∧ g * l.prod = h :=
  Nat.sInf_mem (wordMetricOf_nonempty S hS hgen g h)

theorem wordMetricOf_le {g h : Γ} (l : List Γ) (hl : ∀ s ∈ l, s ∈ S) (hp : g * l.prod = h) :
    wordMetricOf S g h ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, hp⟩

theorem wordMetricOf_comm_le (hS : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set Γ) = ⊤)
    (g h : Γ) : wordMetricOf S g h ≤ wordMetricOf S h g := by
  obtain ⟨l, hlen, hl, hp⟩ := exists_word_eq S hS hgen h g
  refine (wordMetricOf_le S ((l.map fun s => s⁻¹).reverse) (fun s hs => ?_) ?_).trans ?_
  · rw [List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact hS t (hl t ht)
  · rw [← List.prod_inv_reverse, ← hp, mul_inv_cancel_right]
  · rw [List.length_reverse, List.length_map, hlen]

theorem isMetricFn_wordMetricOf (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    IsMetricFn (fun g h : Γ => (wordMetricOf S g h : ℝ)) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x y hxy => ?_⟩
  · have := wordMetricOf_le S (g := x) (h := x) [] (by simp) (by simp)
    simp only [List.length_nil, Nat.le_zero] at this
    simp [this]
  · beta_reduce
    exact_mod_cast le_antisymm (wordMetricOf_comm_le S hS hgen x y)
      (wordMetricOf_comm_le S hS hgen y x)
  · obtain ⟨l₁, h₁, hl₁, hp₁⟩ := exists_word_eq S hS hgen x y
    obtain ⟨l₂, h₂, hl₂, hp₂⟩ := exists_word_eq S hS hgen y z
    have := wordMetricOf_le S (g := x) (h := z) (l₁ ++ l₂) (fun s hs => by
      rcases List.mem_append.1 hs with h | h
      · exact hl₁ s h
      · exact hl₂ s h) (by rw [List.prod_append, ← mul_assoc, hp₁, hp₂])
    rw [List.length_append, h₁, h₂] at this
    beta_reduce
    exact_mod_cast this
  · obtain ⟨l, hlen, hl, hp⟩ := exists_word_eq S hS hgen x y
    rcases Nat.eq_zero_or_pos (wordMetricOf S x y) with h0 | hpos
    · rw [h0, List.length_eq_zero_iff] at hlen
      subst hlen
      simp at hp
      exact absurd hp hxy
    · beta_reduce
      exact_mod_cast hpos

theorem isLocallyFiniteFn_wordMetricOf (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    IsLocallyFiniteFn (fun g h : Γ => (wordMetricOf S g h : ℝ)) := by
  intro x r
  refine Set.Finite.subset ((Finset.range (⌊r⌋₊ + 1)).finite_toSet.biUnion fun n _ =>
    Set.finite_range fun f : Fin n → S => x * (List.ofFn fun i => (f i : Γ)).prod) ?_
  intro y hy
  obtain ⟨l, hlen, hl, hp⟩ := exists_word_eq S hS hgen x y
  have hN : wordMetricOf S x y ≤ ⌊r⌋₊ := Nat.le_floor hy
  refine Set.mem_biUnion (x := l.length) ?_ ⟨fun i => ⟨l.get i, hl _ (List.get_mem l i)⟩, ?_⟩
  · simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · simp only [List.ofFn_get]
    exact hp

end WordMetric

theorem carnot_triangle (hAbel : Auxiliary.AbelianCarnotEuclidean) {𝔤 : Type} [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤) (x y z : 𝔤) :
    carnotCaratheodoryDist σ x z ≤ carnotCaratheodoryDist σ x y + carnotCaratheodoryDist σ y z := by
  by_cases h2 : 2 ≤ σ.step
  · exact σ.carnotCaratheodoryDist_triangle h2 x y z
  have h1 : σ.step = 1 := by have := step_ne_zero σ; omega
  obtain ⟨n, f, -, hf⟩ := hAbel 𝔤 σ h1
  rw [hf, hf, hf]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem embedsInCarnotGroup_lattice (hAbel : Auxiliary.AbelianCarnotEuclidean)
    (hSM : LatticeWordMetricBound)
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
    {Γ : Type} [Group Γ] (S : Finset Γ) (ι : Γ → 𝔤) (hS : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) (hinj : Function.Injective ι)
    (hmul : ∀ g h, ι (g * h) = bchProduct σ.step (ι g) (ι h))
    (hR : ∃ R : ℝ, ∀ x, ∃ g, carnotCaratheodoryDist σ x (ι g) ≤ R)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ g, g ≠ 1 → c ≤ carnotCaratheodoryDist σ 0 (ι g)) :
    EmbedsInCarnotGroup (fun g h : Γ => (wordMetricOf S g h : ℝ)) := by
  have h1 : 1 ≤ σ.step := Nat.one_le_iff_ne_zero.2 (step_ne_zero σ)
  have hone : ι 1 = 0 := by
    apply σ.bchProduct_left_cancel h1 (g := ι 1)
    rw [← hmul, mul_one, σ.bchProduct_zero_right' h1]
  have hdist : ∀ g h, carnotCaratheodoryDist σ (ι g) (ι h) =
      carnotCaratheodoryDist σ 0 (ι (g⁻¹ * h)) := by
    intro g h
    rw [← σ.carnotCaratheodoryDist_bchProduct_left h1 (ι g⁻¹), ← hmul, ← hmul, inv_mul_cancel,
      hone]
  obtain ⟨C, C', hCC⟩ := hSM 𝔤 σ Γ S hS hgen ι hinj hmul hR hc
  obtain ⟨c, hc0, hcd⟩ := hc
  set M : ℝ := ∑ s ∈ S, carnotCaratheodoryDist σ 0 (ι s) with hM
  have hstep : ∀ (l : List Γ), (∀ s ∈ l, s ∈ S) → ∀ g,
      carnotCaratheodoryDist σ (ι g) (ι (g * l.prod)) ≤ l.length * M := by
    intro l
    induction l with
    | nil => intro _ g; simp [σ.carnotCaratheodoryDist_self]
    | cons s l ih =>
      intro hl g
      have hs : s ∈ S := hl s List.mem_cons_self
      have hle : carnotCaratheodoryDist σ 0 (ι s) ≤ M :=
        Finset.single_le_sum (fun t _ => σ.carnotCaratheodoryDist_nonneg 0 (ι t)) hs
      have ih' := ih (fun t ht => hl t (List.mem_cons_of_mem s ht)) (g * s)
      have htri := carnot_triangle hAbel σ (ι g) (ι (g * s)) (ι (g * (s :: l).prod))
      rw [List.prod_cons, ← mul_assoc] at htri ⊢
      have hgs : carnotCaratheodoryDist σ (ι g) (ι (g * s)) = carnotCaratheodoryDist σ 0 (ι s) := by
        rw [hdist, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      linarith
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun t _ => σ.carnotCaratheodoryDist_nonneg 0 (ι t)
  have hpos : 0 < |C| + |C'| / c + 1 := by
    have := div_nonneg (abs_nonneg C') hc0.le
    linarith [abs_nonneg C]
  refine ⟨𝔤, inferInstance, inferInstance, inferInstance, σ, ι,
    1 / (|C| + |C'| / c + 1), M, div_pos one_pos hpos, fun g h => ⟨?_, ?_⟩⟩
  · beta_reduce
    by_cases hgh : g = h
    · subst hgh
      have : (wordMetricOf S g g : ℝ) = 0 := (isMetricFn_wordMetricOf S hS hgen).1 g
      rw [this, mul_zero]
      exact σ.carnotCaratheodoryDist_nonneg _ _
    have hd : c ≤ carnotCaratheodoryDist σ (ι g) (ι h) := by
      rw [hdist]
      refine hcd _ fun h1' => hgh ?_
      rw [← mul_inv_cancel_left g h, h1', mul_one]
    have hw := hCC g h
    set d := carnotCaratheodoryDist σ (ι g) (ι h)
    have hd0 : 0 < d := lt_of_lt_of_le hc0 hd
    have hq : 1 ≤ d / c := by rw [le_div_iff₀ hc0]; linarith
    have hkey : (wordMetricOf S g h : ℝ) ≤ (|C| + |C'| / c + 1) * d := by
      have e1 : C * d ≤ |C| * d := mul_le_mul_of_nonneg_right (le_abs_self C) hd0.le
      have e2 : C' ≤ |C'| / c * d := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
        nlinarith [le_abs_self C', abs_nonneg C']
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
    nlinarith [hkey]
  · beta_reduce
    obtain ⟨l, hlen, hl, hp⟩ := exists_word_eq S hS hgen g h
    have := hstep l hl g
    rw [hp, hlen] at this
    linarith [mul_comm (wordMetricOf S g h : ℝ) M]

theorem carnotLatticeReflexiveTargets (hWN : Auxiliary.WNormIsNorm)
    (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hG : ForestInterpolation)
    (hPerm : Auxiliary.MatrixPermanence)
    (hType : Auxiliary.TypeFromMatrix) (hEuclid : Auxiliary.EuclidFromOrtho)
    (hL2 : Auxiliary.EllTwoSum)
    (hAbel : Auxiliary.AbelianCarnotEuclidean) (hEucl : Auxiliary.EuclideanIntoCarnot)
    (hFSF : Auxiliary.FiniteSetForests) : CarnotLatticeReflexiveTargets := by
  intro hLI K _ Γ _ S 𝔤 _ _ _ σ ι hS hgen hinj hmul hR hc
  exact reflexiveTargetsFor hWN hFC hNC hG hPerm hType hEuclid hL2 hAbel hEucl hFSF
    hLI.finiteDetermination Γ (fun k g h => (wordMetricOf (S k) g h : ℝ))
    (fun k => isMetricFn_wordMetricOf (S k) (hS k) (hgen k))
    (fun k => isLocallyFiniteFn_wordMetricOf (S k) (hS k) (hgen k))
    (fun k => embedsInCarnotGroup_lattice hAbel hLI.wordMetricBound (σ k) (S k) (ι k) (hS k)
      (hgen k) (hinj k) (hmul k) (hR k) (hc k))

end

end B0206.Embedding
