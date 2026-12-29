module

public import B0184.FourCycle.Star

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Switch

variable {Ω A B : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem mutualInfo_eq_zero_of_const_left {ν : Ω → ℝ} (hν : IsLaw ν) {X : Ω → A} (Y : Ω → B)
    {a : A} (h : ∀ i, 0 < ν i → X i = a) : mutualInfo ν X Y = 0 := by
  have h1 : entropy ν X = 0 := by
    rw [entropy_congr hν.1 (f := X) (g := fun _ => a) (fun i k hi hk => by
      simp [h i hi, h k hk])]
    exact entropy_const hν a
  have h2 : entropy ν (fun i => (X i, Y i)) = entropy ν Y :=
    entropy_congr hν.1 fun i k hi hk => by simp [h i hi, h k hk]
  unfold mutualInfo
  rw [h1, h2]
  ring

theorem mutualInfo_eq_zero_of_const_right {ν : Ω → ℝ} (hν : IsLaw ν) (X : Ω → A) {Y : Ω → B}
    {b : B} (h : ∀ i, 0 < ν i → Y i = b) : mutualInfo ν X Y = 0 := by
  have h1 : entropy ν Y = 0 := by
    rw [entropy_congr hν.1 (f := Y) (g := fun _ => b) (fun i k hi hk => by
      simp [h i hi, h k hk])]
    exact entropy_const hν b
  have h2 : entropy ν (fun i => (X i, Y i)) = entropy ν X :=
    entropy_congr hν.1 fun i k hi hk => by simp [h i hi, h k hk]
  unfold mutualInfo
  rw [h1, h2]
  ring

theorem condMutualInfo_eq_zero_of_switch (hμ : IsLaw μ) {X : Ω → A} {Y : Ω → B}
    (C : Ω → Bool) {a : A} {b : B} (h₁ : ∀ i, 0 < μ i → C i = true → X i = a)
    (h₂ : ∀ i, 0 < μ i → C i = false → Y i = b) : condMutualInfo μ X Y C = 0 := by
  rw [← info_expected hμ C X Y]
  refine sum_eq_zero fun i _ => ?_
  rcases (hμ.1 i).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
  have hg := isLaw_given hμ (law_pos hμ.1 C h0)
  by_cases hc : C i = true
  · rw [mutualInfo_eq_zero_of_const_left hg Y (a := a) (fun j hj =>
      h₁ j (given_support hμ C hj).1 ((given_support hμ C hj).2.trans hc)), mul_zero]
  · have hf : C i = false := by simpa using hc
    rw [mutualInfo_eq_zero_of_const_right hg X (b := b) (fun j hj =>
      h₂ j (given_support hμ C hj).1 ((given_support hμ C hj).2.trans hf)), mul_zero]

end Switch

section Product

variable {α β : Type} [Fintype α] [Fintype β]

theorem law_fst_prod (w : α × β → ℝ) (a : α) : law w Prod.fst a = ∑ b, w (a, b) := by
  rw [law_def, sum_filter, Fintype.sum_prod_type, sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · intro h
    exact absurd (mem_univ a) h

theorem law_snd_prod (w : α × β → ℝ) (b : β) : law w Prod.snd b = ∑ a, w (a, b) := by
  rw [law_def, sum_filter, Fintype.sum_prod_type, sum_comm, sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro h
    exact absurd (mem_univ b) h

end Product

variable {A B : Type} [Fintype A] [Fintype B]

def starWeight (P : Table A B) (x₀ : A) (y₀ : B) (t v : ℝ) : (A × B) × Bool × Bool → ℝ
  | (z, true, true) => if z.2 ≠ y₀ then P z else 0
  | (z, false, false) => if z.1 ≠ x₀ then P z else if z = (x₀, y₀) then (1 - t) ^ 2 - v else 0
  | (z, _, _) => if z = (x₀, y₀) then t * (1 - t) else 0

variable {P : Table A B} {x₀ : A} {y₀ : B} {t v : ℝ}

theorem prob_eq_sum_cond (s : A × B → Prop) [DecidablePred s] :
    prob P s = ∑ z, if s z then P z else 0 := by
  rw [prob_eq_sum_ite]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp

theorem star_partition (hP : IsLaw P) (hs : ∀ z, 0 < P z → z.1 = x₀ ∨ z.2 = y₀) (z : A × B) :
    P z = (if z.2 ≠ y₀ then P z else 0) + (if z.1 ≠ x₀ then P z else 0) +
      (if z = (x₀, y₀) then P z else 0) := by
  by_cases h1 : z.1 = x₀ <;> by_cases h2 : z.2 = y₀
  · have : z = (x₀, y₀) := Prod.ext h1 h2
    simp [this]
  · have : z ≠ (x₀, y₀) := fun e => h2 (by rw [e])
    simp [h1, h2, this]
  · have : z ≠ (x₀, y₀) := fun e => h1 (by rw [e])
    simp [h1, h2, this]
  · have : z ≠ (x₀, y₀) := fun e => h1 (by rw [e])
    have h0 : P z = 0 := by
      rcases (hP.1 z).eq_or_lt with h | h
      · exact h.symm
      · exact absurd (hs z h) (by tauto)
    simp [h1, h2, this, h0]

theorem center_mass (hP : IsLaw P) (hs : ∀ z, 0 < P z → z.1 = x₀ ∨ z.2 = y₀) :
    P (x₀, y₀) = 1 - prob P (fun z => z.2 ≠ y₀) - prob P (fun z => z.1 ≠ x₀) := by
  have h := sum_congr rfl fun z (_ : z ∈ univ) => star_partition hP hs z
  rw [hP.2, sum_add_distrib, sum_add_distrib, ← prob_eq_sum_cond, ← prob_eq_sum_cond,
    sum_ite_eq' univ (x₀, y₀)] at h
  simp only [mem_univ, ↓reduceIte] at h
  linarith

omit [Fintype A] [Fintype B] in
theorem starWeight_pos {z : A × B} {b b' : Bool} (h : 0 < starWeight P x₀ y₀ t v (z, b, b')) :
    (b = true ∧ b' = true ∧ z.2 ≠ y₀ ∧ 0 < P z) ∨ (b = false ∧ b' = false ∧ z.1 ≠ x₀ ∧ 0 < P z) ∨
      z = (x₀, y₀) := by
  cases b <;> cases b' <;> simp only [starWeight] at h
  · split_ifs at h with h1 h2
    · exact Or.inr (Or.inl ⟨rfl, rfl, h1, h⟩)
    · exact Or.inr (Or.inr h2)
    · exact absurd h (lt_irrefl 0)
  · split_ifs at h with h1
    · exact Or.inr (Or.inr h1)
    · exact absurd h (lt_irrefl 0)
  · split_ifs at h with h1
    · exact Or.inr (Or.inr h1)
    · exact absurd h (lt_irrefl 0)
  · split_ifs at h with h1
    · exact Or.inl ⟨rfl, rfl, h1, h⟩
    · exact absurd h (lt_irrefl 0)

theorem sum_starWeight (hu : t ^ 2 = prob P (fun z => z.2 ≠ y₀))
    (hv : v = prob P (fun z => z.1 ≠ x₀)) (b b' : Bool) :
    ∑ z, starWeight P x₀ y₀ t v (z, b, b') =
      (if b then t else 1 - t) * (if b' then t else 1 - t) := by
  cases b <;> cases b'
  · simp only [starWeight, Bool.false_eq_true, ↓reduceIte]
    have hpt : ∀ z : A × B,
        (if z.1 ≠ x₀ then P z else if z = (x₀, y₀) then (1 - t) ^ 2 - v else 0) =
        (if z.1 ≠ x₀ then P z else 0) + (if z = (x₀, y₀) then (1 - t) ^ 2 - v else 0) := by
      intro z
      by_cases h1 : z.1 = x₀
      · simp [h1]
      · have : z ≠ (x₀, y₀) := fun e => h1 (by rw [e])
        simp [h1, this]
    rw [sum_congr rfl fun z _ => hpt z, sum_add_distrib, ← prob_eq_sum_cond, ← hv,
      sum_ite_eq' univ (x₀, y₀)]
    simp only [mem_univ, ↓reduceIte]
    ring
  · simp only [starWeight, Bool.false_eq_true, ↓reduceIte]
    rw [sum_ite_eq' univ (x₀, y₀)]
    simp only [mem_univ, ↓reduceIte]
    ring
  · simp only [starWeight, Bool.false_eq_true, ↓reduceIte]
    rw [sum_ite_eq' univ (x₀, y₀)]
    simp only [mem_univ, ↓reduceIte]
  · simp only [starWeight, ↓reduceIte]
    rw [← prob_eq_sum_cond, ← hu]
    ring

theorem binary_records_of_star (hP : IsLaw P) (h : StarCriterion P) :
    ∃ r : Extension P, r.cardC ≤ 2 ∧ r.cardD ≤ 2 ∧ r.costT = 0 := by
  obtain ⟨x₀, y₀, hcell, hs, hcrit⟩ := h
  have hu0 : 0 ≤ prob P (fun z => z.2 ≠ y₀) := prob_nonneg hP.1 _
  have hv0 : 0 ≤ prob P (fun z => z.1 ≠ x₀) := prob_nonneg hP.1 _
  have htu0 := Real.sq_sqrt hu0
  generalize ht : √(prob P (fun z => z.2 ≠ y₀)) = t at hcrit htu0
  have ht0 : 0 ≤ t := by rw [← ht]; exact Real.sqrt_nonneg _
  have hsv : √(prob P (fun z => z.1 ≠ x₀)) ≤ 1 - t := by linarith
  have hv1 : prob P (fun z => z.1 ≠ x₀) ≤ (1 - t) ^ 2 := by
    calc prob P (fun z => z.1 ≠ x₀) = √(prob P (fun z => z.1 ≠ x₀)) ^ 2 :=
          (Real.sq_sqrt hv0).symm
      _ ≤ (1 - t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsv 2
  have ht1 : t ≤ 1 := by linarith [Real.sqrt_nonneg (prob P (fun z => z.1 ≠ x₀))]
  have hcm := center_mass hP hs
  have hw0 : ∀ ω, 0 ≤ starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)) ω := by
    rintro ⟨z, b, b'⟩
    cases b <;> cases b' <;> simp only [starWeight] <;> split_ifs <;>
      first | exact hP.1 _ | exact le_rfl | nlinarith
  have hsum : ∑ ω, starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)) ω = 1 := by
    rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    simp only [sum_starWeight htu0 rfl, ↓reduceIte, Bool.false_eq_true]
    ring
  have hw : IsLaw (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀))) := ⟨hw0, hsum⟩
  have hmarg : law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      (fun ω => (ω.1.1, ω.1.2)) = P := by
    funext z
    change law _ Prod.fst z = P z
    rw [law_fst_prod]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, starWeight]
    by_cases h1 : z.1 = x₀ <;> by_cases h2 : z.2 = y₀
    · have e : z = (x₀, y₀) := Prod.ext h1 h2
      subst e
      rw [hcm]
      simp
      nlinarith [htu0]
    · have e : z ≠ (x₀, y₀) := fun e => h2 (by rw [e])
      simp [h1, h2, e]
    · have e : z ≠ (x₀, y₀) := fun e => h1 (by rw [e])
      simp [h1, h2, e]
    · have e : z ≠ (x₀, y₀) := fun e => h1 (by rw [e])
      have h0 : P z = 0 := by
        rcases (hP.1 z).eq_or_lt with h | h
        · exact h.symm
        · exact absurd (hs z h) (by tauto)
      simp [h1, h2, e, h0]
  have hX : ∀ ω, 0 < starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)) ω →
      (ω.2.1 = true ∨ ω.2.2 = true) → ω.1.1 = x₀ := by
    rintro ⟨z, b, b'⟩ hω hb
    rcases starWeight_pos hω with ⟨-, -, h1, h2⟩ | ⟨rfl, rfl, -, -⟩ | h3
    · rcases hs z h2 with h | h
      · exact h
      · exact absurd h h1
    · simp at hb
    · show z.1 = x₀
      rw [h3]
  have hY : ∀ ω, 0 < starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)) ω →
      (ω.2.1 = false ∨ ω.2.2 = false) → ω.1.2 = y₀ := by
    rintro ⟨z, b, b'⟩ hω hb
    rcases starWeight_pos hω with ⟨rfl, rfl, -, -⟩ | ⟨-, -, h1, h2⟩ | h3
    · simp at hb
    · rcases hs z h2 with h | h
      · exact absurd h h1
      · exact h
    · show z.2 = y₀
      rw [h3]
  have hC := condMutualInfo_eq_zero_of_switch hw (X := fun ω => ω.1.1) (Y := fun ω => ω.1.2)
    (fun ω => ω.2.1) (a := x₀) (b := y₀) (fun ω h hb => hX ω h (Or.inl hb))
    (fun ω h hb => hY ω h (Or.inl hb))
  have hD := condMutualInfo_eq_zero_of_switch hw (X := fun ω => ω.1.1) (Y := fun ω => ω.1.2)
    (fun ω => ω.2.2) (a := x₀) (b := y₀) (fun ω h hb => hX ω h (Or.inr hb))
    (fun ω h hb => hY ω h (Or.inr hb))
  have hsnd : ∀ p : Bool × Bool, law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      Prod.snd p = (if p.1 then t else 1 - t) * (if p.2 then t else 1 - t) := by
    rintro ⟨b, b'⟩
    rw [law_snd_prod]
    exact sum_starWeight htu0 rfl b b'
  have hC1 : ∀ b, law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      (fun ω => ω.2.1) b = if b then t else 1 - t := by
    intro b
    have e3 : law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀))) (fun ω => ω.2.1) b =
        ∑ b', law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀))) Prod.snd (b, b') :=
      (law_comp_fintype _ Prod.snd Prod.fst b).trans (law_fst_prod _ b)
    rw [e3, Fintype.sum_bool, hsnd, hsnd]
    cases b <;> simp <;> ring
  have hD1 : ∀ b, law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      (fun ω => ω.2.2) b = if b then t else 1 - t := by
    intro b
    have e3 : law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀))) (fun ω => ω.2.2) b =
        ∑ a, law (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀))) Prod.snd (a, b) :=
      (law_comp_fintype _ Prod.snd Prod.snd b).trans (law_snd_prod _ b)
    rw [e3, Fintype.sum_bool, hsnd, hsnd]
    cases b <;> simp <;> ring
  have hind : IndepPair (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      (fun ω => ω.2.1) (fun ω => ω.2.2) := by
    intro b b'
    rw [hC1, hD1]
    exact hsnd (b, b')
  have hI : mutualInfo (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
      (fun ω => ω.2.1) (fun ω => ω.2.2) = 0 := by
    unfold mutualInfo
    rw [entropy_pair_of_indep hw.1 hind]
    ring
  have hcard : ∀ (f : (A × B) × Bool × Bool → Bool),
      supportCard (starWeight P x₀ y₀ t (prob P (fun z => z.1 ≠ x₀)))
        (fun ω => code (f ω)) ≤ 2 := by
    intro f
    unfold supportCard
    refine (card_le_card (t := univ.image (code (α := Bool))) fun c hc => ?_).trans
      (card_image_le.trans (by simp))
    obtain ⟨ω, -, rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem _ (mem_univ _)
  refine ⟨Extension.ofRecords P _ hw (fun ω => ω.1.1) (fun ω => ω.1.2) (fun ω => ω.2.1)
    (fun ω => ω.2.2) hmarg, hcard _, hcard _, ?_⟩
  rw [Extension.ofRecords_costT, costTOf, hC, hD, hI]
  ring

theorem four_cycle_free_zero (hP : IsLaw P) (hc : NoFourCycle P) :
    (T P = 0 ↔ StarCriterion P) ∧
      (T P = 0 ↔ ∃ r : Extension P, r.cardC ≤ 2 ∧ r.cardD ≤ 2 ∧ r.costT = 0) := by
  obtain ⟨z, -⟩ := exists_pos_of_isLaw hP
  have : Nonempty B := ⟨z.2⟩
  have h1 : T P = 0 → StarCriterion P := fun hT => by
    obtain ⟨ν, hν, h0⟩ := exists_vertexLaw hP hc hT
    exact star_of_vertexLaw hP hc hν h0
  have h2 : (∃ r : Extension P, r.cardC ≤ 2 ∧ r.cardD ≤ 2 ∧ r.costT = 0) → T P = 0 := by
    rintro ⟨r, -, -, hr⟩
    exact le_antisymm (hr ▸ T_le r) (T_nonneg P)
  exact ⟨⟨h1, fun h => h2 (binary_records_of_star hP h)⟩,
    ⟨fun hT => binary_records_of_star hP (h1 hT), h2⟩⟩

end B0184
