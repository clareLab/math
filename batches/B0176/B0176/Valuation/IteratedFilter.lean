module

public import B0176.Valuation.NormalizedLift

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix Function

universe u v w z

abbrev LiftFamily (K : Type u) (X : Type w) (r : ℕ) := Fin r → ℕ → Column K X r

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {j : Fin r}

def EventuallyOn (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ))
    (base : Fin r → Column K X r) : List (Fin r) → (LiftFamily K X r → Prop) → Prop
  | [], p => p (fun j _ => base j)
  | j :: l, p => ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧
      ∀ s : ℕ → Column K X r, (∀ n, Lifts P v j a (s n)) →
        EventuallyOn P v base l (fun x => p (update x j s))

variable {base : Fin r → Column K X r} {l : List (Fin r)} {p q : LiftFamily K X r → Prop}

theorem EventuallyOn.mono (hp : EventuallyOn P v base l p) (h : ∀ x, p x → q x) :
    EventuallyOn P v base l q := by
  induction l generalizing p q with
  | nil => exact h _ hp
  | cons j l ih =>
    obtain ⟨a, ha, ha0, he⟩ := hp
    exact ⟨a, ha, ha0, fun s hs => ih (he s hs) fun x => h _⟩

theorem EventuallyOn.and (hp : EventuallyOn P v base l p) (hq : EventuallyOn P v base l q) :
    EventuallyOn P v base l (fun x => p x ∧ q x) := by
  induction l generalizing p q with
  | nil => exact ⟨hp, hq⟩
  | cons j l ih =>
    obtain ⟨a, ha, ha0, he⟩ := hp
    obtain ⟨b, hb, hb0, he'⟩ := hq
    rcases le_total (v a) (v b) with hab | hba
    · exact ⟨a, ha, ha0, fun s hs =>
        ih (he s hs) (he' s (fun n => (hs n).mono ha0 hab))⟩
    · exact ⟨b, hb, hb0, fun s hs =>
        ih (he s (fun n => (hs n).mono hb0 hba)) (he' s hs)⟩

theorem eventuallyOn_of_forall (hl : ∀ i ∈ l, ¬ HasCommonLift P v i) (hp : ∀ x, p x) :
    EventuallyOn P v base l p := by
  induction l generalizing p with
  | nil => exact hp _
  | cons j l ih =>
    obtain ⟨a, ha, ha0⟩ := exists_nonzero_of_no_common (hl j List.mem_cons_self)
    exact ⟨a, ha, ha0, fun s _ => ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (fun x => hp (update x j s))⟩

theorem eventuallyOn_normalized (hl : ∀ i ∈ l, ¬ HasCommonLift P v i)
    (hb : ∀ j, Normalized j (base j)) :
    EventuallyOn P v base l (fun x => ∀ j n, Normalized j (x j n)) := by
  induction l with
  | nil => exact fun j _ => hb j
  | cons j l ih =>
    obtain ⟨a, ha, ha0⟩ := exists_nonzero_of_no_common (hl j List.mem_cons_self)
    refine ⟨a, ha, ha0, fun s hs =>
      (ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))).mono (fun x hx i n => ?_)⟩
    by_cases h : i = j
    · subst i
      rw [update_self]
      exact (hs n).1
    · rw [update_of_ne h]
      exact hx i n

theorem EventuallyOn.diagonal [Countable X] [Nonempty X] (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) {ι : Type z} [Countable ι] [Nonempty ι]
    {p : ι → LiftFamily K X r → Prop} (hp : ∀ i, EventuallyOn P v base l (p i)) :
    ∃ σ : Fin r → Column K X r, ∀ i, p i (fun j _ => σ j) := by
  classical
  induction l generalizing p with
  | nil => exact ⟨base, fun i => hp i⟩
  | cons j l ih =>
    simp only [EventuallyOn] at hp
    choose a ha ha0 he using hp
    obtain ⟨s, hs⟩ := exists_surjective_nat ι
    have hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0 := ⟨_, ha (s 0), ha0 (s 0)⟩
    obtain ⟨b, hb, hb0, hdiv⟩ := exists_countable_divisor P hsurj hI hn hP j hj
      (fun t : Fin 1 × List X => a (s t.2.length)) (fun t => ha (s t.2.length))
    obtain ⟨z, hz⟩ := exists_normalized_lift hb hb0
    have hba : ∀ i, v b ≤ v (a i) := by
      intro i
      obtain ⟨n, rfl⟩ := hs i
      obtain ⟨x⟩ := ‹Nonempty X›
      simpa using hdiv (0, List.replicate n x)
    obtain ⟨σ, hσ⟩ := ih (p := fun i x => p i (update x j (fun _ => z)))
      (fun i => he i _ (fun n => hz.mono hb0 (hba i)))
    refine ⟨update σ j z, fun i => ?_⟩
    have h : (fun j' (_ : ℕ) => update σ j z j') =
        update (fun j' (_ : ℕ) => σ j') j (fun _ => z) := by
      funext j' n
      by_cases hj : j' = j
      · simp [hj]
      · simp [update_of_ne hj]
    rw [h]
    exact hσ i

end B0176.Series
