module

public import B0176.Valuation.SuccessiveElimination

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem eventuallyOn_elimination (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (L : LiftOrder P v)
    (n : ℕ) {y : LiftFamily K X r → Fin r → Series K X}
    (hy : ∀ i w, SeparatelyAffine n (fun x => (y x i).coeff w))
    (he : EventuallyOn P v L.initial L.indices (fun x => y x ∈ integralPreimage v P))
    (k : ℕ) (hk : k ≤ r) :
    EventuallyOn P v L.initial L.indices (fun x => Elimination P v x n (y x) k) := by
  induction k with
  | zero =>
    refine he.mono (fun x hx => ⟨hx, fun i h => absurd h (Nat.not_lt_zero _),
      0, fun j => ⟨mem_leadingIdeal_zero P j, ?_⟩, fun _ _ => rfl, ?_⟩)
    · rw [integralMultiple_iff]
      exact fun _ _ => by rw [Pi.zero_apply, mul_zero]; exact (integer v).zero_mem
    · have h0 : (fun j => C ((0 : Fin r → K) j)) = (0 : Fin r → Series K X) :=
        funext fun _ => C_zero
      rw [h0, Matrix.mulVec_zero, sub_zero, eliminate]
  | succ k ih =>
    let j : Fin r := ⟨k, hk⟩
    have hz := ih (Nat.le_of_succ_le hk)
    have hI := hz.mono (q := fun x => (eliminate x n (y x) k j).coeff [] ∈ leadingIdeal v P j)
      (fun x hx => ⟨_, hx.1, hx.2.1, rfl⟩)
    have ha := eventuallyOn_integralMultiple hsurj L.variableIndices L.sorted (L.fixed j)
      (eliminate_affine n hy k j []) hI (n + k)
    have hn := eventuallyOn_normalized L.variableIndices L.normalized
    exact ((hz.and hn).and ha).mono (fun x hx => hx.1.1.succ hk (hx.1.2 j _) hx.2)

def residualAt (y : Fin r → Series K X) (x : LiftFamily K X r) : List X → Fin r → Series K X
  | [] => y
  | a :: w => fun i =>
    rightQuotient a (eliminate x (w.length * r) (residualAt y x w) r i)

theorem residualAt_affine (y : Fin r → Series K X) (w : List X) :
    ∀ i z, SeparatelyAffine (w.length * r) (fun x => (residualAt y x w i).coeff z) := by
  induction w with
  | nil =>
    simp only [residualAt]
    exact fun i z => separatelyAffine_const ((y i).coeff z)
  | cons a w ih =>
    intro i z
    rw [List.length_cons, Nat.succ_mul]
    exact eliminate_affine (w.length * r) (y := fun x => residualAt y x w) ih r i (z ++ [a])

theorem Elimination.constant_zero {x : LiftFamily K X r} {n : ℕ} {y : Fin r → Series K X}
    (h : Elimination P v x n y r) : coeffVec (eliminate x n y r) [] = 0 :=
  funext fun i => h.2.1 i i.isLt

theorem eventuallyOn_residualAt (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (L : LiftOrder P v)
    {y : Fin r → Series K X} (hy : y ∈ integralPreimage v P) (w : List X) :
    EventuallyOn P v L.initial L.indices (fun x =>
      Elimination P v x (w.length * r) (residualAt y x w) r) := by
  induction w with
  | nil =>
    exact eventuallyOn_elimination hsurj L _ (y := fun x => residualAt y x [])
      (residualAt_affine y []) (eventuallyOn_of_forall L.variableIndices
        (fun _ => by rw [residualAt]; exact hy)) r le_rfl
  | cons a w ih =>
    refine eventuallyOn_elimination hsurj L _ (y := fun x => residualAt y x (a :: w))
      (residualAt_affine y _) (ih.mono fun x hx => ?_) r le_rfl
    exact rightQuotient_mem hx.1 hx.constant_zero a

theorem exists_simultaneous_elimination [Countable X] [Nonempty X]
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) {n : ℕ} (h : Fin n → Fin r → Series K X)
    (hh : ∀ k, h k ∈ integralPreimage v P) :
    ∃ σ : Fin r → Column K X r, (∀ j, Normalized j (σ j)) ∧ ∀ k (w : List X),
      Elimination P v (fun j _ => σ j) (w.length * r)
        (residualAt (h k) (fun j _ => σ j) w) r := by
  obtain ⟨L⟩ := exists_liftOrder P hsurj
  let p : Option (Fin n × List X) → LiftFamily K X r → Prop
    | none => fun x => ∀ j n, Normalized j (x j n)
    | some (k, w) => fun x => Elimination P v x (w.length * r) (residualAt (h k) x w) r
  have he : ∀ i, EventuallyOn P v L.initial L.indices (p i) := by
    rintro (_ | ⟨k, w⟩)
    · exact eventuallyOn_normalized L.variableIndices L.normalized
    · exact eventuallyOn_residualAt hsurj L (hh k) w
  obtain ⟨σ, hσ⟩ := EventuallyOn.diagonal hsurj hI hn hP he
  exact ⟨σ, fun j => hσ none j 0, fun k w => hσ (some (k, w))⟩

end B0176.Series
