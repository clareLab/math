module

public import B0176.Valuation.UniformBound
public import Mathlib.Data.List.Sort

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix Function

universe u v w

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} {P : Mat (Series K X) m r}
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)} {j : Fin r}
  {base : Fin r → Column K X r} {l : List (Fin r)}
  {f : LiftFamily K X r → K} {N : ℕ}

theorem exists_smaller_leading {a b : K} (ha : a ∈ leadingIdeal v P j) (ha0 : a ≠ 0)
    (hb : b ∈ leadingIdeal v P j) (hb0 : b ≠ 0) :
    ∃ d ∈ leadingIdeal v P j, d ≠ 0 ∧ v d ≤ v a ∧ v d ≤ v b := by
  rcases le_total (v a) (v b) with h | h
  · exact ⟨a, ha, ha0, le_rfl, h⟩
  · exact ⟨b, hb, hb0, h, le_rfl⟩

theorem exists_uniform_bound (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hj : ¬ HasCommonLift P v j)
    (hl : ∀ i ∈ l, ¬ HasCommonLift P v i) (hji : ∀ i ∈ l, Precedes P v j i)
    (hf : SeparatelyAffine N f)
    (he : EventuallyOn P v base l (fun x => f x ∈ leadingIdeal v P j)) :
    ∃ d ∈ leadingIdeal v P j, d ≠ 0 ∧ EventuallyOn P v base l (fun x => v d ≤ v (f x)) := by
  induction l generalizing f with
  | nil =>
    let x := fun i (_ : ℕ) => base i
    change f x ∈ leadingIdeal v P j at he
    by_cases h : f x = 0
    · obtain ⟨d, hd, hd0⟩ := exists_nonzero_of_no_common hj
      refine ⟨d, hd, hd0, ?_⟩
      change v d ≤ v (f x)
      rw [h, v.map_zero]
      exact le_top
    · exact ⟨_, he, h, le_rfl⟩
  | cons i l ih =>
    obtain ⟨a, ha, ha0, he⟩ := he
    obtain ⟨b, hb, hb0, hba, d₁, hd₁, hd₁0, hdiv⟩ := exists_smaller_of_precedes hsurj
      (hl i List.mem_cons_self) (hji i List.mem_cons_self) ha ha0
    obtain ⟨z, hz⟩ := exists_normalized_lift hb hb0
    let s : ℕ → Column K X r := fun _ => z
    obtain ⟨d₂, hd₂, hd₂0, hbase⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      (fun k hk => hji k (List.mem_cons_of_mem _ hk)) (hf.update i s)
      (he s fun _ => hz.mono hb0 hba)
    obtain ⟨d, hd, hd0, h1, h2⟩ := exists_smaller_leading hd₁ hd₁0 hd₂ hd₂0
    refine ⟨d, hd, hd0, b, hb, hb0, fun t ht => ?_⟩
    exact uniform_bound_family hf ha0 hb0 hba (fun x hx => h1.trans (hdiv x hx))
      he s t (fun _ => hz) ht (hbase.mono fun _ hx => h2.trans hx)

theorem eventuallyOn_integralMultiple (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hl : ∀ i ∈ l, ¬ HasCommonLift P v i) (hs : l.Pairwise (Precedes P v))
    (hb : ∀ a ∈ leadingIdeal v P j, IntegralMultiple P v (base j) a ∨ j ∈ l)
    (hf : SeparatelyAffine N f)
    (he : EventuallyOn P v base l (fun x => f x ∈ leadingIdeal v P j)) (n : ℕ) :
    EventuallyOn P v base l (fun x => IntegralMultiple P v (x j n) (f x)) := by
  induction l generalizing f with
  | nil => exact (hb _ he).resolve_right (List.not_mem_nil)
  | cons i l ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hl' : ∀ k ∈ l, ¬ HasCommonLift P v k := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    by_cases hji : j = i
    · subst i
      have hj := hl j List.mem_cons_self
      obtain ⟨d, hd, hd0, hev⟩ := exists_uniform_bound hsurj hj hl
        (fun k hk => by
          rcases List.mem_cons.mp hk with rfl | hk
          · exact Set.Subset.rfl
          · exact hhead k hk) hf he
      obtain ⟨a, ha, ha0, haev⟩ := hev
      obtain ⟨b, hb', hb0, hba, hbd⟩ := exists_smaller_leading ha ha0 hd hd0
      refine ⟨b, hb', hb0, fun t ht =>
        (haev t (fun k => (ht k).mono hb0 hba)).mono (fun x hx => ?_)⟩
      dsimp only
      rw [update_self]
      exact (ht n).2.mono hb0 (hbd.trans hx)
    · obtain ⟨a, ha, ha0, haev⟩ := he
      refine ⟨a, ha, ha0, fun t ht => ?_⟩
      have hb' : ∀ a ∈ leadingIdeal v P j, IntegralMultiple P v (base j) a ∨ j ∈ l := by
        intro b hb'
        simpa [List.mem_cons, hji] using hb b hb'
      exact (ih hl' htail hb' (hf.update i t) (haev t ht)).mono
        (fun x hx => by dsimp only; rwa [update_of_ne hji])

structure LiftOrder (P : Mat (Series K X) m r) (v : AddValuation K (WithTop Γ)) where
  initial : Fin r → Column K X r
  indices : List (Fin r)
  normalized : ∀ i, Normalized i (initial i)
  variableIndices : ∀ i ∈ indices, ¬ HasCommonLift P v i
  sorted : indices.Pairwise (Precedes P v)
  fixed : ∀ i, ∀ a ∈ leadingIdeal v P i, IntegralMultiple P v (initial i) a ∨ i ∈ indices

theorem exists_liftOrder (P : Mat (Series K X) m r) (hsurj : ∀ γ : Γ, ∃ x, v x = γ) :
    Nonempty (LiftOrder P v) := by
  classical
  have hex : ∀ i, ∃ s : Column K X r, Normalized i s ∧
      (HasCommonLift P v i → ∀ a ∈ leadingIdeal v P i, IntegralMultiple P v s a) := by
    intro i
    by_cases h : HasCommonLift P v i
    · obtain ⟨s, hs, hi⟩ := h
      exact ⟨s, hs, fun _ => hi⟩
    · obtain ⟨a, ha, ha0⟩ := exists_nonzero_of_no_common h
      obtain ⟨s, hs⟩ := exists_normalized_lift ha ha0
      exact ⟨s, hs.1, fun h' => absurd h' h⟩
  choose b hb hb' using hex
  let R := Precedes P v
  have : IsTrans (Fin r) R :=
    ⟨fun _ _ _ hij hjk => Set.Subset.trans hij hjk⟩
  have : Std.Total R := ⟨fun i j => translations_comparable
    (leadingThresholds_lower P hsurj i) (leadingThresholds_lower P hsurj j)⟩
  let L := (Finset.univ.filter fun i => ¬ HasCommonLift P v i).toList
  let l := L.mergeSort (fun i j => decide (R i j))
  have hm : ∀ i, i ∈ l ↔ ¬ HasCommonLift P v i := by
    intro i
    rw [show i ∈ l ↔ i ∈ L from (List.mergeSort_perm _ _).mem_iff]
    simp [L]
  refine ⟨b, l, hb, fun i hi => (hm i).mp hi, List.pairwise_mergeSort' R L, fun i a ha => ?_⟩
  by_cases hi : HasCommonLift P v i
  · exact Or.inl (hb' i hi a ha)
  · exact Or.inr ((hm i).mpr hi)

end B0176.Series
