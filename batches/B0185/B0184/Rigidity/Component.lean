module

public import B0184.Rigidity.Cycles

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B}

theorem componentLaw_connected (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P) :
    ConnectedSupport (componentLaw P j) := by
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp hj
  have hz₀' : 0 < P z₀ := (mem_filter.mp hz₀).2
  have hq := component_pos hP hj
  have hpos : ∀ z ∈ component P z₀, 0 < componentLaw P (component P z₀) z := by
    intro z hz
    have hPz := (mem_filter.mp hz).2.1
    unfold componentLaw condLaw
    rw [ite_eq_left hz]
    exact div_pos hPz hq
  have hmem : ∀ z, 0 < componentLaw P (component P z₀) z → z ∈ component P z₀ := by
    intro z h
    unfold componentLaw condLaw at h
    split_ifs at h with hz
    · exact hz
    · exact absurd h (lt_irrefl 0)
  have hpath : ∀ z, Relation.ReflTransGen (Adjacent P) z₀ z →
      Relation.ReflTransGen (Adjacent (componentLaw P (component P z₀))) z₀ z := by
    intro z h
    induction h with
    | refl => exact .refl
    | @tail b c hab hbc ih =>
      have hb : b ∈ component P z₀ := mem_filter.mpr ⟨mem_univ _, hbc.1, hab⟩
      have hc : c ∈ component P z₀ := mem_filter.mpr ⟨mem_univ _, hbc.2.1, hab.tail hbc⟩
      exact ih.tail ⟨hpos b hb, hpos c hc, hbc.2.2⟩
  have hz₀m : z₀ ∈ component P z₀ := mem_filter.mpr ⟨mem_univ _, hz₀', .refl⟩
  unfold ConnectedSupport components
  rw [card_eq_one]
  refine ⟨component (componentLaw P (component P z₀)) z₀, ?_⟩
  ext k
  simp only [mem_image, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (component_eq (hpath z (mem_filter.mp (hmem z hz)).2.2)).symm
  · rintro rfl
    exact ⟨z₀, hpos z₀ hz₀m, rfl⟩

def componentChannel (j : Finset (A × B)) (K : A × B → V → ℝ) (z : A × B) : Option V → ℝ
  | none => if z ∈ j then 1 else 0
  | some v => if z ∈ j then 0 else K z v

omit [Fintype A] [Fintype B] in
theorem isChannel_componentChannel (j : Finset (A × B)) {K : A × B → V → ℝ} (hK : IsChannel K) :
    IsChannel (componentChannel j K) := by
  intro z
  refine ⟨fun w => ?_, ?_⟩
  · cases w with
    | none => simp only [componentChannel]; split_ifs <;> norm_num
    | some v => simp only [componentChannel]; split_ifs <;> first | exact le_rfl | exact (hK z).1 v
  · rw [Fintype.sum_option]
    simp only [componentChannel]
    by_cases hz : z ∈ j
    · simp [hz]
    · simp [hz, (hK z).2]

theorem law_channelWeight_comp {Q : Table A B} {κ : A × B → V → ℝ} (hκ : IsChannel κ)
    {ι : Type} (φ : A × B → ι) (b : ι) :
    law (channelWeight Q κ) (fun ω => φ ω.1) b = prob Q (fun z => φ z = b) := by
  rw [law_def, prob, sum_filter, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : φ z = b
  · simp only [h, ↓reduceIte, channelWeight, ← mul_sum, (hκ z).2, mul_one]
  · simp [h]

theorem given_channelWeight {Q : Table A B} {κ : A × B → V → ℝ} (hκ : IsChannel κ) {ι : Type}
    (φ : A × B → ι) (b : ι) :
    given (channelWeight Q κ) (fun ω => φ ω.1) b =
      channelWeight (condLaw Q (fun z => φ z = b)) κ := by
  funext ω
  rw [given_eq, law_channelWeight_comp hκ]
  simp only [channelWeight, condLaw]
  split_ifs <;> ring

theorem entropy_channelWeight_source {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ}
    (hκ : IsChannel κ) {γ : Type} (φ : A × B → γ) :
    entropy (channelWeight Q κ) (fun ω => φ ω.1) = entropy Q φ :=
  entropy_eq_of_law_eq (isLaw_channelWeight hQ hκ).1 hQ.1 _ _ fun c =>
    law_channelWeight_comp hκ φ c

theorem mutualInfo_channelWeight {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ}
    (hκ : IsChannel κ) :
    mutualInfo (channelWeight Q κ) (fun ω => ω.1.1) (fun ω => ω.1.2) = M Q := by
  unfold M mutualInfo
  rw [entropy_channelWeight_source hQ hκ Prod.fst, entropy_channelWeight_source hQ hκ Prod.snd,
    entropy_channelWeight_source hQ hκ (fun z => (z.1, z.2))]

theorem costEOf_const_support {Ω α β γ : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ)
    (X : Ω → α) (Y : Ω → β) {W : Ω → γ} {c : γ} (h : ∀ ω, 0 < μ ω → W ω = c) :
    costEOf μ X Y W = mutualInfo μ X Y := by
  have e1 : entropy μ (fun i => (X i, W i)) = entropy μ X :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq, h i hi, h k hk, and_true]
  have e2 : entropy μ (fun i => (Y i, W i)) = entropy μ Y :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq, h i hi, h k hk, and_true]
  have e3 : entropy μ (fun i => (X i, Y i, W i)) = entropy μ (fun i => (X i, Y i)) :=
    entropy_congr hμ.1 fun i k hi hk => by
      simp only [Prod.mk.injEq, h i hi, h k hk, and_true]
  have e4 : entropy μ W = 0 := by
    rw [entropy_congr_support hμ.1 (g := fun _ => c) h, entropy_const hμ]
  rw [costEOf_eq_entropies hμ, e1, e2, e3, e4, mutualInfo]
  ring

omit [Fintype V] in
theorem channelWeight_pos {Q : Table A B} (hQ : IsLaw Q) {κ : A × B → V → ℝ}
    {ω : (A × B) × V} (h : 0 < channelWeight Q κ ω) : 0 < Q ω.1 := by
  rcases (hQ.1 ω.1).eq_or_lt with h0 | h0
  · rw [channelWeight, ← h0, zero_mul] at h
    exact absurd h (lt_irrefl 0)
  · exact h0

omit [Fintype V] in
theorem componentChannel_support (hP : IsLaw P) {j : Finset (A × B)} {K : A × B → V → ℝ}
    {ω : (A × B) × Option V} (h : 0 < channelWeight P (componentChannel j K) ω) :
    (ω.1 ∈ j ↔ ω.2 = none) := by
  obtain ⟨z, w⟩ := ω
  have hk : 0 < componentChannel j K z w := by
    by_contra hc
    have h0 : P z * componentChannel j K z w ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hP.1 z) (not_lt.mp hc)
    exact absurd (lt_of_lt_of_le h h0) (lt_irrefl 0)
  cases w with
  | none =>
    simp only [componentChannel] at hk
    split_ifs at hk with hz
    · simp [hz]
    · exact absurd hk (lt_irrefl 0)
  | some v =>
    simp only [componentChannel] at hk
    split_ifs at hk with hz
    · exact absurd hk (lt_irrefl 0)
    · simp [hz]

omit [Fintype V] in
theorem isFnOf_component (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P)
    {κ : A × B → V → ℝ} :
    IsFnOf (channelWeight P κ) (fun ω => decide (ω.1 ∈ j)) (fun ω => ω.1.1) ∧
      IsFnOf (channelWeight P κ) (fun ω => decide (ω.1 ∈ j)) (fun ω => ω.1.2) := by
  constructor
  · intro ω ω' h h' e
    have p := channelWeight_pos hP h
    have p' := channelWeight_pos hP h'
    have hc : component P ω.1 = component P ω'.1 := component_eq (.single ⟨p, p', Or.inl e⟩)
    simp only [component_mem hj p, component_mem hj p', hc]
  · intro ω ω' h h' e
    have p := channelWeight_pos hP h
    have p' := channelWeight_pos hP h'
    have hc : component P ω.1 = component P ω'.1 := component_eq (.single ⟨p, p', Or.inr e⟩)
    simp only [component_mem hj p, component_mem hj p', hc]

omit [Fintype A] [Fintype B] in
theorem prob_decide {Q : Table A B} [Fintype A] [Fintype B] (j : Finset (A × B)) :
    prob Q (fun z => decide (z ∈ j) = true) = prob Q (· ∈ j) := by
  unfold prob
  rw [sum_filter, sum_filter]
  exact sum_congr rfl fun z _ => by by_cases h : z ∈ j <;> simp [h]

theorem condLaw_true (j : Finset (A × B)) :
    condLaw P (fun z => decide (z ∈ j) = true) = componentLaw P j := by
  funext z
  unfold componentLaw condLaw
  rw [prob_decide]
  by_cases h : z ∈ j <;> simp [h]

theorem componentChannel_costE (hP : IsLaw P) {j : Finset (A × B)} (hj : j ∈ components P)
    {K : A × B → V → ℝ} (hK : IsChannel K) :
    costEOf (channelWeight P (componentChannel j K)) (fun ω => ω.1.1) (fun ω => ω.1.2)
        (fun ω => ω.2) ≤
      costEOf (channelWeight P K) (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) +
        componentWeight P j * (M (componentLaw P j) - E (componentLaw P j)) := by
  have hK' := isChannel_componentChannel j hK
  have hμ := isLaw_channelWeight hP hK
  have hμ' := isLaw_channelWeight hP hK'
  obtain ⟨hx, hy⟩ := isFnOf_component hP hj (κ := K)
  obtain ⟨hx', hy'⟩ := isFnOf_component hP hj (κ := componentChannel j K)
  rw [hx.costE hμ hy, hx'.costE hμ' hy']
  have hlaw : ∀ b, law (channelWeight P (componentChannel j K)) (fun ω => decide (ω.1 ∈ j)) b =
      law (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) b := fun b => by
    rw [law_channelWeight_comp hK' (fun z => decide (z ∈ j)),
      law_channelWeight_comp hK (fun z => decide (z ∈ j))]
  have hsupp : supportImage (channelWeight P (componentChannel j K)) (fun ω => decide (ω.1 ∈ j)) =
      supportImage (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) := by
    ext b
    rw [mem_supportImage_iff hμ'.1, mem_supportImage_iff hμ.1, hlaw]
  have hzero : entropy (channelWeight P (componentChannel j K))
      (fun ω => (decide (ω.1 ∈ j), ω.2)) -
      entropy (channelWeight P (componentChannel j K)) (fun ω => ω.2) = 0 := by
    rw [sub_eq_zero]
    refine entropy_congr hμ'.1 fun ω ω' h h' => ⟨fun e => (Prod.mk.inj e).2, fun e => ?_⟩
    refine Prod.ext ?_ e
    simp only [componentChannel_support hP h, componentChannel_support hP h', e]
  have hpos : 0 ≤ entropy (channelWeight P K) (fun ω => (decide (ω.1 ∈ j), ω.2)) -
      entropy (channelWeight P K) (fun ω => ω.2) :=
    sub_nonneg.mpr (entropy_le_pair hμ.1 _ _)
  have hq : law (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) true = componentWeight P j := by
    rw [law_channelWeight_comp hK (fun z => decide (z ∈ j))]
    exact prob_decide j
  have hQ := component_isLaw hP hj
  have hME : 0 ≤ M (componentLaw P j) - E (componentLaw P j) := sub_nonneg.mpr (E_le_M hQ)
  have hterm : ∀ b ∈ supportImage (channelWeight P K) (fun ω => decide (ω.1 ∈ j)),
      law (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) b *
          costEOf (given (channelWeight P (componentChannel j K)) (fun ω => decide (ω.1 ∈ j)) b)
            (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) ≤
        law (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) b *
          costEOf (given (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) b)
            (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) +
        (if b = true then componentWeight P j *
          (M (componentLaw P j) - E (componentLaw P j)) else 0) := by
    intro b hb
    have hl := law_pos_of_mem hμ.1 hb
    have hg := isLaw_given hμ hl
    have hg' := isLaw_given hμ' (by rw [hlaw]; exact hl)
    rw [given_channelWeight hK (fun z => decide (z ∈ j))] at hg ⊢
    rw [given_channelWeight hK' (fun z => decide (z ∈ j))] at hg' ⊢
    cases b with
    | true =>
      rw [condLaw_true] at hg hg' ⊢
      rw [ite_eq_left rfl, hq]
      have h1 : costEOf (channelWeight (componentLaw P j) (componentChannel j K))
          (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2) = M (componentLaw P j) := by
        rw [costEOf_const_support hg' _ _ (c := none) fun ω hω => ?_,
          mutualInfo_channelWeight hQ hK']
        have hz : ω.1 ∈ j := by
          have := channelWeight_pos hQ hω
          unfold componentLaw condLaw at this
          split_ifs at this with hz
          · exact hz
          · exact absurd this (lt_irrefl 0)
        obtain ⟨z, w⟩ := ω
        have hz' : z ∈ j := hz
        cases w with
        | none => rfl
        | some v =>
          have hk : 0 < componentChannel j K z (some v) := by
            by_contra hc
            have := mul_nonpos_of_nonneg_of_nonpos (hQ.1 z) (not_lt.mp hc)
            exact absurd (lt_of_lt_of_le hω this) (lt_irrefl 0)
          simp [componentChannel, hz'] at hk
      have h2 := E_le_channel hQ hK
      rw [h1]
      have hw := (component_pos hP hj).le
      nlinarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine le_of_eq ?_
      congr 1
      refine (costEOf_eq_of_law hg' hg (fun ω => (ω.1, ω.2))
        (fun ω => (ω.1, some ω.2)) fun t => ?_).trans
        (costEOf_comp_aux hg.1 _ _ (fun ω => ω.2) (Option.some_injective V))
      obtain ⟨z, w⟩ := t
      have e1 : law (channelWeight (condLaw P fun z => decide (z ∈ j) = false)
          (componentChannel j K)) (fun ω => (ω.1, ω.2)) (z, w) =
          channelWeight (condLaw P fun z => decide (z ∈ j) = false) (componentChannel j K)
            (z, w) := by
        rw [law_def, sum_filter, sum_eq_single (z, w) (fun x _ hx => by simp [hx]) (by simp)]
        simp
      rw [e1, law_def, sum_filter, Fintype.sum_prod_type]
      cases w with
      | none =>
        simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte, sum_const_zero]
        simp only [channelWeight, componentChannel, condLaw]
        split_ifs <;> simp_all
      | some v =>
        rw [sum_eq_single z (fun x _ hx => by simp [hx]) (by simp)]
        rw [sum_eq_single v (fun x _ hx => by simp [hx]) (by simp)]
        rw [ite_eq_left rfl]
        simp only [channelWeight, componentChannel, condLaw]
        split_ifs <;> simp_all
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_ite_eq'] at hsum
  have hfin : (if true ∈ supportImage (channelWeight P K) (fun ω => decide (ω.1 ∈ j)) then
      componentWeight P j * (M (componentLaw P j) - E (componentLaw P j)) else 0) ≤
      componentWeight P j * (M (componentLaw P j) - E (componentLaw P j)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (component_pos hP hj).le hME
  rw [hsupp, hzero, zero_add]
  simp only [hlaw]
  linarith

end B0184
