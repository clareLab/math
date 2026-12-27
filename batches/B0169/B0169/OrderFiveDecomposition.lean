module

public import B0169.OrderFiveGrouping
public import B0169.OrderFiveLift

@[expose] public section

namespace B0169

open Module Finset

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

theorem pairExpansion_add (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (G G' : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (h : Fin 5 → W) :
    pairExpansion β (G + G') h = pairExpansion β G h + pairExpansion β G' h := by
  simp only [pairExpansion, Pi.add_apply, _root_.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem pairExpansion_const_comp_perm {β : Fin b → W →ₗ[F] W →ₗ[F] F}
    (hβ : LinearIndependent F β) (τ : Fin b → Fin b → F)
    (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) (C : Fin b → (Fin 3 → W) →ₘₗ[F] F)
    (hC : ∀ i ρ, permAction F W 3 ρ (C i) = C i) (hCβ : ∀ i, C i ≠ 0 → (β i).flip = β i)
    (σ : Equiv.Perm (Fin 5)) (h : Fin 5 → W) :
    pairExpansion β (fun _ => C) (h ∘ σ) = pairExpansion β (fun _ => C) h := by
  classical
  rw [pairExpansion_comp_perm β τ hτ]
  congr 1
  funext j' k
  simp only [pairSubstitute, hC]
  unfold substitutionCoeff
  by_cases hf : PairFlipped σ ((pairPerm σ).symm j')
  · simp only [ite_eq_left hf]
    have e : ∀ i, τ i k • C i = if i = k then C k else 0 := by
      intro i
      by_cases h0 : C i = 0
      · rw [h0, smul_zero]
        split_ifs with hik
        · rw [← hik, h0]
        · rfl
      · rw [flip_coefficient_eq_of_symmetric hβ τ hτ (hCβ i h0) k]
        by_cases hik : i = k
        · subst hik
          simp
        · simp [hik, Ne.symm hik]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simp only [ite_eq_right hf, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

theorem permAction_pairSum_const (β : Fin b → W →ₗ[F] W →ₗ[F] F) (u : Fin b → Dual F W)
    (hu : ∀ l, u l ≠ 0 → (β l).flip = β l) (ρ : Equiv.Perm (Fin 3)) :
    permAction F W 3 ρ (pairSum β fun _ => u) = pairSum β fun _ => u := by
  refine MultilinearMap.ext fun y => ?_
  simp only [permAction_apply, pairSum_apply, Function.comp_apply]
  have key : ∀ k, ∑ i, β i (y (ρ (pairFst k))) (y (ρ (pairSnd k))) * u i (y (ρ k)) =
      ∑ i, β i (y (pairFst (ρ k))) (y (pairSnd (ρ k))) * u i (y (ρ k)) := by
    intro k
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : u i = 0
    · simp [h0]
    · rcases pair_perm ρ k with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2]
        congr 1
        conv_rhs => rw [← hu i h0]
        rfl
  rw [Finset.sum_congr rfl fun k _ => key k]
  exact Equiv.sum_comp ρ (fun k => ∑ i, β i (y (pairFst k)) (y (pairSnd k)) * u i (y k))

variable [FiniteDimensional F W] {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {L : ℕ}
  {β : Fin b → W →ₗ[F] W →ₗ[F] F}

theorem exists_symmetric_lifts (hB : HasSlopeGT B L) (hL : 2 ≤ L)
    (hflip : IsFlipStable B) (hβB : ∀ i, β i ∈ B) (hβ : LinearIndependent F β)
    (hspan : ∀ γ ∈ B, ∃ c : Fin b → F, γ = ∑ i, c i • β i) (hfree : FreeCoordinates β)
    (τ : Fin b → Fin b → F) (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) {s : ℕ}
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    {G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F}
    (hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h) :
    ∃ C : Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ i ρ, permAction F W 3 ρ (C i) = C i) ∧
      (∀ i : Fin b, s ≤ i.val → C i = 0) ∧
        ∀ j i, G j i - C i ∈ LinearMap.range (pairSum β) := by
  have key : ∀ i : Fin b, ∃ C : (Fin 3 → W) →ₘₗ[F] F, (∀ ρ, permAction F W 3 ρ C = C) ∧
      (s ≤ i.val → C = 0) ∧ G 0 i - C ∈ LinearMap.range (pairSum β) := by
    intro i
    by_cases hi : i.val < s
    · by_cases h2 : (2 : F) ≠ 0
      · obtain ⟨C, hC, hGC⟩ := exists_symmetric_of_two_ne_zero hB hL hflip hβB hβ hspan h2
          (G 0 i) (fun σ => permAction_coefficient_sub_mem hfree τ hτ hG σ i)
        exact ⟨C, hC, fun h => absurd h (not_le.2 hi), hGC⟩
      · have h3 : (3 : F) ≠ 0 := by
          have e : (3 : F) = 2 + 1 := by norm_num
          rw [e, not_not.1 h2, zero_add]
          exact one_ne_zero
        obtain ⟨C, hC, hGC⟩ := exists_symmetric_lift_of_three_ne_zero hB hL hflip hβB hβ hspan
          hfree τ hτ hβs hsym h3 hG i hi
        exact ⟨C, hC, fun h => absurd h (not_le.2 hi), hGC⟩
    · refine ⟨0, fun ρ => map_zero _, fun _ => rfl, ?_⟩
      rw [sub_zero]
      exact coefficient_mem_of_le hfree τ hτ hG hsym hβ i (not_lt.1 hi)
  choose C hC hCs hGC using key
  refine ⟨C, hC, hCs, fun j i => ?_⟩
  have e : G j i - C i = (G j i - G 0 i) + (G 0 i - C i) := by abel
  rw [e]
  exact add_mem (coefficient_sub_mem hfree τ hτ hG j i) (hGC i)

omit [FiniteDimensional F W] in
theorem exists_remainder (hfree : FreeCoordinates β) (τ : Fin b → Fin b → F)
    (hτ : ∀ i, (β i).flip = ∑ k, τ i k • β k) (hβ : LinearIndependent F β) {s : ℕ}
    (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (hsym : ∀ a : Fin b → F, (∑ i, a i • β i).flip = ∑ i, a i • β i →
      ∃ a' : Fin b → F, (∀ j : Fin b, s ≤ j.val → a' j = 0) ∧
        ∑ i, a i • β i = ∑ i, a' i • β i)
    {G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F}
    (hG : ∀ (σ : Equiv.Perm (Fin 5)) h, pairExpansion β G (h ∘ σ) = pairExpansion β G h)
    (C : Fin b → (Fin 3 → W) →ₘₗ[F] F) (hC : ∀ i ρ, permAction F W 3 ρ (C i) = C i)
    (hCs : ∀ i : Fin b, s ≤ i.val → C i = 0)
    (hGC : ∀ j i, G j i - C i ∈ LinearMap.range (pairSum β)) :
    ∃ ν : Fin b → Fin b → Dual F W, (∀ a c, ν a c = ν c a) ∧
      (∀ a c : Fin b, s ≤ a.val ∨ s ≤ c.val → ν a c = 0) ∧
        ∀ h, pairExpansion β G h =
          pairExpansion β (fun _ => C) h + matchingExpansion β (fun _ => ν) h := by
  have hCβ : ∀ i, C i ≠ 0 → (β i).flip = β i := fun i h0 =>
    hβs i (not_le.1 fun hi => h0 (hCs i hi))
  obtain ⟨y, hy⟩ := exists_matchingExpansion_eq β (G - fun _ => C) hGC
  have hsplit : ∀ h, pairExpansion β G h =
      pairExpansion β (fun _ => C) h + matchingExpansion β y h := fun h => by
    rw [← hy, pairExpansion_sub]
    abel
  have hys : ∀ (σ : Equiv.Perm (Fin 5)) h,
      matchingExpansion β y (h ∘ σ) = matchingExpansion β y h := fun σ h => by
    have e₁ := hsplit (h ∘ σ)
    have e₂ := hsplit h
    rw [hG, pairExpansion_const_comp_perm hβ τ hτ C hC hCβ] at e₁
    exact add_left_cancel (e₁.symm.trans e₂)
  have hy0 : y = fun _ => y 0 := funext fun x => remainder_coefficient_eq hfree τ hτ hys x
  refine ⟨y 0, fun a c => (remainder_exchange hfree τ hτ hys c a), fun a c hac =>
    remainder_eq_zero_of_le hfree τ hτ hys hsym hβ a c hac, fun h => ?_⟩
  rw [hsplit h, ← hy0]

omit [FiniteDimensional F W] in
theorem pairExpansion_add_matchingExpansion_eq (C : Fin b → (Fin 3 → W) →ₘₗ[F] F)
    (ν : Fin b → Fin b → Dual F W) (hν : ∀ a c, ν a c = ν c a) (h : Fin 5 → W)
    (hdiag : ∀ a (i : Fin 5), ν a a (h i) = 0) :
    pairExpansion β (fun _ => C) h + matchingExpansion β (fun _ => ν) h =
      pairExpansion β (fun _ i => C i + pairSum β fun _ l => if i < l then ν i l else 0) h := by
  rw [matchingExpansion_eq_pairExpansion β ν hν h hdiag, ← pairExpansion_add]
  rfl

omit [FiniteDimensional F W] in
theorem permAction_grouping {s : ℕ} (hβs : ∀ i : Fin b, i.val < s → (β i).flip = β i)
    (ν : Fin b → Fin b → Dual F W) (hνs : ∀ a c : Fin b, s ≤ a.val ∨ s ≤ c.val → ν a c = 0)
    (i : Fin b) (ρ : Equiv.Perm (Fin 3)) :
    permAction F W 3 ρ (pairSum β fun _ l => if i < l then ν i l else 0) =
      pairSum β fun _ l => if i < l then ν i l else 0 := by
  refine permAction_pairSum_const β _ (fun l hl => hβs l ?_) ρ
  by_contra hs
  apply hl
  rw [hνs i l (Or.inr (not_lt.1 hs)), ite_self]

omit [FiniteDimensional F W] in
theorem grouping_eq_zero {s : ℕ} (ν : Fin b → Fin b → Dual F W)
    (hνs : ∀ a c : Fin b, s ≤ a.val ∨ s ≤ c.val → ν a c = 0) (i : Fin b) (hi : s ≤ i.val) :
    (pairSum β fun _ l => if i < l then ν i l else 0) = 0 := by
  have e : (fun (_ : Fin 3) (l : Fin b) => if i < l then ν i l else 0) = 0 := by
    funext k l
    rw [hνs i l (Or.inl hi), ite_self]
    rfl
  rw [e, map_zero]

end B0169
