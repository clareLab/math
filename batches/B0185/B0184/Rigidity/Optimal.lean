module

public import B0184.Rigidity.Perturb
public import B0184.Cost.Optimal

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem law_eq_of_iff {Ω α β : Type} [Fintype Ω] (μ : Ω → ℝ) {f : Ω → α} {g : Ω → β} {a : α}
    {b : β} (h : ∀ ω, f ω = a ↔ g ω = b) : law μ f a = law μ g b := by
  rw [law_def, law_def]
  exact sum_congr (filter_congr fun ω _ => h ω) fun _ _ => rfl

variable {A B : Type} [Fintype A] [Fintype B] {P : Table A B}

theorem mem_component_of_connected (hc : ConnectedSupport P) {z z' : A × B} (hz : 0 < P z)
    (hz' : 0 < P z') : z' ∈ component P z := by
  have h1 : component P z ∈ components P := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have h2 : component P z' ∈ components P :=
    mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hz'⟩)
  obtain ⟨c, hcc⟩ := card_eq_one.mp hc
  rw [hcc, mem_singleton] at h1 h2
  rw [h1, ← h2]
  exact mem_filter.mpr ⟨mem_univ _, hz', Relation.ReflTransGen.refl⟩

section Letters

variable (r : Extension P)

abbrev Letter := ↥(supportImage r.μ r.C)

omit [Fintype A] [Fintype B] in
theorem letter_card_pos : 0 < Fintype.card (Letter r) := by
  obtain ⟨i, hi⟩ := exists_pos_of_isLaw r.isLaw
  exact Fintype.card_pos_iff.mpr ⟨⟨r.C i, mem_supportImage.mpr ⟨i, hi, rfl⟩⟩⟩

omit [Fintype A] [Fintype B] in
theorem letter_sum {ν : r.Ω → ℝ} (hν : IsLaw ν) (hac : ∀ i, 0 < ν i → 0 < r.μ i) :
    ∑ w : Letter r, law ν r.C w.1 = 1 := by
  rw [sum_coe_sort (supportImage r.μ r.C) (fun c => law ν r.C c), ← sum_law hν r.C]
  refine (sum_subset (fun c hc => ?_) fun c _ hc => law_eq_zero_of_notMem hν.1 hc).symm
  obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hc
  exact mem_supportImage.mpr ⟨i, hac i hi, rfl⟩

omit [Fintype A] [Fintype B] in
theorem isLaw_uniform_letter : IsLaw (fun _ : Letter r => 1 / (Fintype.card (Letter r) : ℝ)) := by
  have h := letter_card_pos r
  refine ⟨fun _ => by positivity, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

def optimalChannel (z : A × B) (w : Letter r) : ℝ :=
  if 0 < P z then law (given r.μ (fun i => (r.X i, r.Y i)) z) r.C w.1
  else 1 / (Fintype.card (Letter r) : ℝ)

def sideChannel (x : A) (w : Letter r) : ℝ :=
  if 0 < law r.μ r.X x then law (given r.μ r.X x) r.C w.1
  else 1 / (Fintype.card (Letter r) : ℝ)

omit [Fintype A] [Fintype B] in
theorem pos_of_given_pos {ι : Type} {ν : r.Ω → ℝ} (hν : ∀ i, 0 ≤ ν i) {J : r.Ω → ι} {j : ι}
    {i : r.Ω} (h : 0 < given ν J j i) : 0 < ν i := by
  rw [given_eq] at h
  split_ifs at h
  · rcases (hν i).eq_or_lt with h0 | h0
    · rw [← h0, zero_div] at h
      exact absurd h (lt_irrefl 0)
    · exact h0
  · exact absurd h (lt_irrefl 0)

omit [Fintype A] [Fintype B] in
theorem isChannel_optimal : IsChannel (optimalChannel r) := by
  intro z
  unfold optimalChannel
  by_cases hz : 0 < P z
  · have hl : 0 < law r.μ (fun i => (r.X i, r.Y i)) z := by rw [r.marginal]; exact hz
    have hg := isLaw_given r.isLaw hl
    simp only [hz, ↓reduceIte]
    exact ⟨fun w => law_nonneg hg.1 _ _,
      letter_sum r hg fun i hi => pos_of_given_pos r r.isLaw.1 hi⟩
  · simp only [hz, ↓reduceIte]
    exact isLaw_uniform_letter r

omit [Fintype A] [Fintype B] in
theorem isLaw_sideChannel (x : A) : IsLaw (sideChannel r x) := by
  unfold sideChannel
  by_cases hx : 0 < law r.μ r.X x
  · have hg := isLaw_given r.isLaw hx
    simp only [hx, ↓reduceIte]
    exact ⟨fun w => law_nonneg hg.1 _ _,
      letter_sum r hg fun i hi => pos_of_given_pos r r.isLaw.1 hi⟩
  · simp only [hx, ↓reduceIte]
    exact isLaw_uniform_letter r

omit [Fintype A] [Fintype B] in
theorem optimal_cell (z : A × B) (c : ℕ) :
    P z * (if 0 < P z then law (given r.μ (fun i => (r.X i, r.Y i)) z) r.C c
      else 1 / (Fintype.card (Letter r) : ℝ)) =
        law r.μ (fun i => ((r.X i, r.Y i), r.C i)) (z, c) := by
  have hm : law r.μ (fun i => (r.X i, r.Y i)) z = P z := by rw [r.marginal]
  by_cases hz : 0 < P z
  · simp only [hz, ↓reduceIte]
    rw [law_given, hm]
    field_simp
  · have h0 : P z = 0 := le_antisymm (not_lt.mp hz) (by rw [← hm]; exact law_nonneg r.isLaw.1 _ _)
    simp only [h0, zero_mul]
    refine (le_antisymm ?_ (law_nonneg r.isLaw.1 _ _)).symm
    rw [← h0, ← hm]
    exact law_le_law r.isLaw.1 fun i e => (Prod.mk.inj e).1

omit [Fintype A] [Fintype B] in
theorem side_cell (x : A) (c : ℕ) :
    law r.μ r.X x * (if 0 < law r.μ r.X x then law (given r.μ r.X x) r.C c
      else 1 / (Fintype.card (Letter r) : ℝ)) = law r.μ (fun i => (r.X i, r.C i)) (x, c) := by
  by_cases hx : 0 < law r.μ r.X x
  · simp only [hx, ↓reduceIte]
    rw [law_given]
    field_simp
  · have h0 : law r.μ r.X x = 0 := le_antisymm (not_lt.mp hx) (law_nonneg r.isLaw.1 _ _)
    simp only [h0, zero_mul]
    refine (le_antisymm ?_ (law_nonneg r.isLaw.1 _ _)).symm
    rw [← h0]
    exact law_le_law r.isLaw.1 fun i e => (Prod.mk.inj e).1

theorem optimal_marginal (x : A) (w : Letter r) :
    ∑ y, P (x, y) * optimalChannel r (x, y) w = (∑ y, P (x, y)) * sideChannel r x w := by
  have hx : ∑ y, P (x, y) = law r.μ r.X x := by
    rw [← law_fst_prod P x]
    exact (r.law_source Prod.fst x).symm
  rw [hx]
  unfold optimalChannel sideChannel
  rw [side_cell r x w.1, law_eq_sum_pair r.μ (fun i => (r.X i, r.C i)) r.Y (x, w.1)]
  refine sum_congr rfl fun y _ => ?_
  rw [optimal_cell r (x, y) w.1]
  exact law_eq_of_iff r.μ fun i => by simp only [Prod.mk.injEq]; tauto

end Letters

theorem optimal_positive (hP : IsLaw P) (hc : ConnectedSupport P) (r : Extension P)
    (hr : r.costE = E P) {z : A × B} (hz : 0 < P z) (w : Letter r) :
    0 < optimalChannel r z w := by
  obtain ⟨-, -, -, -, -, -, hfull⟩ := optimal_auxiliary P hP
  obtain ⟨c, hcS⟩ := w
  obtain ⟨i, hi, rfl⟩ := mem_supportImage.mp hcS
  have hzi : 0 < P (r.X i, r.Y i) := by
    have h := law_pos r.isLaw.1 (fun i => (r.X i, r.Y i)) hi
    rwa [r.marginal] at h
  obtain ⟨k, hk, hkc, hkz⟩ := hfull r hr i hi z (mem_component_of_connected hc hzi hz)
  unfold optimalChannel
  simp only [hz, ↓reduceIte]
  have hl : 0 < law r.μ (fun i => (r.X i, r.Y i)) z := by rw [r.marginal]; exact hz
  have h1 : given r.μ (fun i => (r.X i, r.Y i)) z k ≤
      law (given r.μ (fun i => (r.X i, r.Y i)) z) r.C (r.C k) :=
    single_le_sum (f := given r.μ (fun i => (r.X i, r.Y i)) z)
      (fun j _ => (isLaw_given r.isLaw hl).1 j) (by simp)
  rw [hkc] at h1
  refine lt_of_lt_of_le ?_ h1
  simp only [given_eq, hkz, ↓reduceIte]
  exact div_pos hk hl

theorem channelData_optimal (hP : IsLaw P) (hc : ConnectedSupport P) (r : Extension P)
    (hr : r.costE = E P) :
    ∃ κ, ChannelData P (optimalChannel r) (sideChannel r) κ := by
  obtain ⟨z₀, hz₀⟩ := exists_pos_of_isLaw hP
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_isLaw r.isLaw
  let w₀ : Letter r := ⟨r.C i₀, mem_supportImage.mpr ⟨i₀, hi₀, rfl⟩⟩
  let S := (univ : Finset ((A × B) × Letter r)).filter fun p => 0 < P p.1
  have hS : (S.image fun p => optimalChannel r p.1 p.2).Nonempty :=
    ⟨_, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ (z₀, w₀), hz₀⟩)⟩
  refine ⟨(S.image fun p => optimalChannel r p.1 p.2).min' hS, ⟨isChannel_optimal r,
    isLaw_sideChannel r, optimal_marginal r, fun z w hz h0 => ?_, fun z w hz _ => ?_, ?_⟩⟩
  · exact absurd h0 (optimal_positive hP hc r hr hz w).ne'
  · exact min'_le _ _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ (z, w), hz⟩))
  · obtain ⟨p, hp, hpe⟩ := mem_image.mp (min'_mem _ hS)
    rw [← hpe]
    exact optimal_positive hP hc r hr (mem_filter.mp hp).2 p.2

theorem costEOf_eq_of_law {Ω Ω' T : Type} [Fintype Ω] [Fintype Ω'] [Fintype T] {μ : Ω → ℝ}
    {ν : Ω' → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (F : Ω → (A × B) × T) (G : Ω' → (A × B) × T)
    (h : ∀ t, law μ F t = law ν G t) :
    costEOf μ (fun i => (F i).1.1) (fun i => (F i).1.2) (fun i => (F i).2) =
      costEOf ν (fun j => (G j).1.1) (fun j => (G j).1.2) (fun j => (G j).2) := by
  have he : ∀ {U : Type} (φ : (A × B) × T → U),
      entropy μ (fun i => φ (F i)) = entropy ν (fun j => φ (G j)) := fun φ =>
    entropy_eq_of_law_eq hμ.1 hν.1 _ _ fun u => by
      rw [law_comp_fintype μ F φ u, law_comp_fintype ν G φ u]
      simp only [h]
  rw [costEOf_eq_entropies hμ, costEOf_eq_entropies hν]
  rw [he (fun p => (p.1.1, p.2)), he (fun p => (p.1.2, p.2)), he (fun p => (p.1.1, p.1.2, p.2)),
    he (fun p => p.2), he (fun p => (p.1.1, p.1.2)), he (fun p => p.1.1), he (fun p => p.1.2)]

theorem optimal_cost (hP : IsLaw P) (r : Extension P)
    (hr : r.costE = E P) :
    costEOf (channelWeight P (optimalChannel r)) (fun ω => ω.1.1) (fun ω => ω.1.2)
      (fun ω => ω.2) = E P := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_isLaw r.isLaw
  let w₀ : Letter r := ⟨r.C i₀, mem_supportImage.mpr ⟨i₀, hi₀, rfl⟩⟩
  let C' : r.Ω → Letter r := fun i =>
    if h : r.C i ∈ supportImage r.μ r.C then ⟨r.C i, h⟩ else w₀
  have hC' : ∀ i, 0 < r.μ i → (C' i).1 = r.C i := fun i hi => by
    simp only [C', mem_supportImage.mpr ⟨i, hi, rfl⟩, ↓reduceDIte]
  have hl := isLaw_channelWeight hP (isChannel_optimal r)
  have hlaw : ∀ t : (A × B) × Letter r,
      law (channelWeight P (optimalChannel r)) (fun ω => (ω.1, ω.2)) t =
        law r.μ (fun i => ((r.X i, r.Y i), C' i)) t := by
    rintro ⟨z, w⟩
    have e1 : law (channelWeight P (optimalChannel r)) (fun ω => (ω.1, ω.2)) (z, w) =
        channelWeight P (optimalChannel r) (z, w) := by
      change law _ id (z, w) = _
      rw [law_def]
      rw [sum_filter, sum_eq_single (z, w) (fun b _ hb => by simp [hb]) (by simp)]
      simp
    rw [e1, channelWeight]
    change P z * optimalChannel r z w = _
    unfold optimalChannel
    rw [optimal_cell r z w.1]
    show prob r.μ (fun i => ((r.X i, r.Y i), r.C i) = (z, w.1)) =
      prob r.μ (fun i => ((r.X i, r.Y i), C' i) = (z, w))
    rw [prob_eq_sum_ite, prob_eq_sum_ite]
    refine sum_congr rfl fun i _ => ?_
    rcases (r.isLaw.1 i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · have hiff : ((r.X i, r.Y i), r.C i) = (z, w.1) ↔ ((r.X i, r.Y i), C' i) = (z, w) := by
        simp only [Prod.mk.injEq, Subtype.ext_iff, hC' i h0]
      simp only [hiff]
  have h1 := costEOf_eq_of_law hl r.isLaw (fun ω => (ω.1, ω.2))
    (fun i => ((r.X i, r.Y i), C' i)) hlaw
  refine h1.trans ?_
  rw [← hr, Extension.costE_eq, costEOf_eq_entropies r.isLaw, costEOf_eq_entropies r.isLaw]
  have hiff : ∀ i k, 0 < r.μ i → 0 < r.μ k → (C' i = C' k ↔ r.C i = r.C k) := fun i k hi hk => by
    rw [Subtype.ext_iff, hC' i hi, hC' k hk]
  have c1 : entropy r.μ (fun i => (r.X i, C' i)) = entropy r.μ (fun i => (r.X i, r.C i)) :=
    entropy_congr r.isLaw.1 fun i k hi hk => by simp only [Prod.mk.injEq, hiff i k hi hk]
  have c2 : entropy r.μ (fun i => (r.Y i, C' i)) = entropy r.μ (fun i => (r.Y i, r.C i)) :=
    entropy_congr r.isLaw.1 fun i k hi hk => by simp only [Prod.mk.injEq, hiff i k hi hk]
  have c3 : entropy r.μ (fun i => (r.X i, r.Y i, C' i)) =
      entropy r.μ (fun i => (r.X i, r.Y i, r.C i)) :=
    entropy_congr r.isLaw.1 fun i k hi hk => by simp only [Prod.mk.injEq, hiff i k hi hk]
  have c4 : entropy r.μ C' = entropy r.μ r.C := entropy_congr r.isLaw.1 hiff
  simp only at c1 c2 c3 c4 ⊢
  rw [c1, c2, c3, c4]

end B0184
