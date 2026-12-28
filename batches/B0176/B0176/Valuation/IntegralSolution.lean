module

public import B0176.Valuation.Approximation

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)} {X : Type w} {m r : ℕ}
  {T : Set Γ} (P : Mat (Series K X) m r)

theorem Approximable.complete (hT : ConstantCosetsIntersect P T v)
    {y : Fin m → Series K X} {k : ℕ} {d : Fin r → K}
    (h : Approximable P T v y k d) (hk : k ≤ r) :
    ∃ d', Approximable P T v y r d' ∧ ∀ i : Fin r, (i : ℕ) < k → d' i = d i := by
  induction hk using Nat.decreasingInduction generalizing d with
  | self => exact ⟨d, h, fun _ _ => rfl⟩
  | of_succ k hk ih =>
    obtain ⟨d', h', hd'⟩ := Approximable.extend P hT h hk
    obtain ⟨d'', h'', hd''⟩ := ih h'
    exact ⟨d'', h'', fun i hi => (hd'' i (Nat.lt_succ_of_lt hi)).trans (hd' i hi)⟩

def remainder (y : Fin m → Series K X) (d : Fin r → K) (x : X) : Fin m → Series K X :=
  (fun i => rightQuotient x (y i)) + P.map (rightQuotient x) *ᵥ fun j => C (d j)

theorem remainder_eq (y : Fin m → Series K X) (u : Fin r → Series K X)
    (d : Fin r → K) (hd : ∀ j, (u j).coeff [] = d j) (x : X) :
    (fun i => rightQuotient x ((y + P *ᵥ u) i)) =
      remainder P y d x + P *ᵥ fun j => rightQuotient x (u j) := by
  change (fun i => rightQuotient x (y i)) +
    (fun i => rightQuotient x ((P *ᵥ u) i)) = _
  rw [rightQuotient_mulVec, show (fun j => C ((u j).coeff [])) =
    (fun j => (C (d j) : Series K X)) from funext fun j => by rw [hd j]]
  unfold remainder
  abel

theorem Approximable.remainder (hT : ConstantCosetsIntersect P T v)
    {y : Fin m → Series K X} {d : Fin r → K}
    (h : Approximable P T v y r d) (x : X) :
    ∃ d', Approximable P T v (Series.remainder P y d x) r d' := by
  have ha : Approximable P T v (Series.remainder P y d x) 0 0 := by
    intro δ
    obtain ⟨u, hu, hd⟩ := h δ
    refine ⟨fun j => rightQuotient x (u j), ?_, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [← remainder_eq P y u d (fun j => hd j j.isLt)]
    exact fun i w => hu i (w ++ [x])
  obtain ⟨d', hd', -⟩ := Approximable.complete P hT ha (Nat.zero_le _)
  exact ⟨d', hd'⟩

theorem Approximable.exists_solution_bounds (hT : ConstantCosetsIntersect P T v)
    {y : Fin m → Series K X} {d : Fin r → K}
    (h : Approximable P T v y r d) :
    ∃ u, (∀ δ : T, CoefficientBound v δ.val (y + P *ᵥ u)) ∧ ∀ j, (u j).coeff [] = d j := by
  let S := {s : (Fin m → Series K X) × (Fin r → K) // Approximable P T v s.1 r s.2}
  let next : X → S → S := fun x s =>
    ⟨(Series.remainder P s.val.1 s.val.2 x,
      (Approximable.remainder P hT s.property x).choose),
      (Approximable.remainder P hT s.property x).choose_spec⟩
  let f : S → Fin r → Series K X := fun s j => ⟨fun w => (w.foldr next s).val.2 j⟩
  have hf : ∀ s j, (f s j).coeff [] = s.val.2 j := fun _ _ => rfl
  have hf' : ∀ x s, (fun j => rightQuotient x (f s j)) = f (next x s) := by
    intro x s
    funext j
    ext w
    simp [f, coeff_rightQuotient, List.foldr_append]
  let g : S → Fin m → Series K X := fun s => s.val.1 + P *ᵥ f s
  have hg : ∀ x s, (fun i => rightQuotient x (g s i)) = g (next x s) := by
    intro x s
    unfold g
    rw [remainder_eq P _ _ _ (hf s) x, hf']
  have hbound : ∀ w s i (δ : T), (δ.val : WithTop Γ) ≤ v ((g s i).coeff w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro s i δ
      obtain ⟨u, hu, hu0⟩ := s.property δ
      have hc : coeffVec (f s) [] = coeffVec u [] :=
        funext fun j => (hu0 j j.isLt).symm
      have he : coeffVec (P *ᵥ f s) [] = coeffVec (P *ᵥ u) [] := by
        rw [coeffVec_mulVec, coeffVec_mulVec]
        simp [hc]
      have he' : (g s i).coeff [] = ((s.val.1 + P *ᵥ u) i).coeff [] :=
        congrArg ((s.val.1 i).coeff [] + ·) (congrFun he i)
      rw [he']
      exact hu i []
    | append_singleton w x ih =>
      intro s i δ
      have he := congrFun (hg x s) i
      change (δ.val : WithTop Γ) ≤ v ((rightQuotient x (g s i)).coeff w)
      rw [he]
      exact ih _ _ δ
  let s : S := ⟨(y, d), h⟩
  exact ⟨f s, fun δ i w => hbound w s i δ, hf s⟩

theorem Approximable.exists_solution [DenselyOrdered Γ] (hb : BoundedBallChainsIntersect v)
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) {y : Fin m → Series K X} {d : Fin r → K}
    (h : Approximable P (Set.Iio (0 : Γ)) v y r d) :
    ∃ u, (∀ i, IsIntegral v ((y + P *ᵥ u) i)) ∧ ∀ j, (u j).coeff [] = d j := by
  obtain ⟨u, hu, hd⟩ := Approximable.exists_solution_bounds P
    (constantCosetsIntersect_of_bounded P bddAbove_Iio hb hsurj) h
  refine ⟨u, fun i w => ?_, hd⟩
  by_contra hn
  have hlt : v (((y + P *ᵥ u) i).coeff w) < 0 := lt_of_not_ge hn
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hlt.trans_le le_top))
  rw [← hγ, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hlt
  obtain ⟨δ, hγδ, hδ⟩ := exists_between hlt
  exact (not_le_of_gt hγδ) (WithTop.coe_le_coe.mp (hγ.symm ▸ hu ⟨δ, hδ⟩ i w))

end B0176.Series
