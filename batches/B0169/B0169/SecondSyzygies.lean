module

public import B0169.MatchingExpansion
public import B0169.SyzygyRank
public import B0169.FirstSyzygies

@[expose] public section

namespace B0169

open Module Finset

def quarticPair (x : Fin 15) : Fin 10 :=
  if pairSecond (matchingFirst x) = 4 then matchingSecond x else matchingFirst x

def linearPair (x : Fin 15) : Fin 10 :=
  if pairSecond (matchingFirst x) = 4 then matchingFirst x else matchingSecond x

def firstMatching : Fin 10 → Fin 15 := ![3, 4, 7, 0, 5, 8, 0, 11, 0, 0]

def secondMatching : Fin 10 → Fin 15 := ![6, 9, 10, 0, 12, 13, 0, 14, 0, 0]

theorem pairSecond_quarticPair : ∀ x, pairSecond (quarticPair x) ≠ 4 := by decide

theorem pairComplement_two_eq : ∀ j, pairSecond j ≠ 4 → pairComplement j 2 = 4 := by decide

theorem matching_of_matchingPoint_ne : ∀ x, matchingPoint x ≠ 4 →
    firstMatching (quarticPair x) = x ∨ secondMatching (quarticPair x) = x := by decide

theorem matchingPoint_eq_four : ∀ x, matchingPoint x = 4 → x = 0 ∨ x = 1 ∨ x = 2 := by decide

theorem matchingOf_matchingFirst : ∀ x,
    matchingOf (matchingFirst x) (complementPosition (matchingFirst x) (matchingPoint x)) = x := by
  decide

theorem matchingOf_matchingSecond : ∀ x,
    matchingOf (matchingSecond x) (complementPosition (matchingSecond x) (matchingPoint x)) =
      x := by
  decide

theorem matchingFirst_ne_matchingSecond : ∀ x, matchingFirst x ≠ matchingSecond x := by decide

theorem matchingPoint_succ_ne (x : Fin 12) : matchingPoint x.succ.succ.succ ≠ 4 := by
  fin_cases x <;> decide

section

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {b : ℕ}

def quarticCoefficient (y : Fin 15 → Fin b → Fin b → Dual F W) (x : Fin 15) (i l : Fin b) :
    Dual F W :=
  if pairSecond (matchingFirst x) = 4 then y x l i else y x i l

def quarticContribution (β : Fin b → W →ₗ[F] W →ₗ[F] F) (y : Fin 15 → Fin b → Fin b → Dual F W)
    (z : W) (x : Fin 15) (i : Fin b) : W →ₗ[F] W →ₗ[F] F :=
  if matchingPoint x = 4 then ∑ l, y x i l z • β l
  else if pairComplement (quarticPair x) 0 = pairFirst (linearPair x) then
    ∑ l, ((β l).flip z).smulRight (quarticCoefficient y x i l)
  else ∑ l, (quarticCoefficient y x i l).smulRight ((β l).flip z)

def quarticForm (β : Fin b → W →ₗ[F] W →ₗ[F] F) (y : Fin 15 → Fin b → Fin b → Dual F W) (z : W)
    (j : Fin 10) (i : Fin b) : W →ₗ[F] W →ₗ[F] F :=
  ∑ x ∈ univ.filter (fun x => quarticPair x = j), quarticContribution β y z x i

theorem quarticForm_sum (β : Fin b → W →ₗ[F] W →ₗ[F] F) (y : Fin 15 → Fin b → Fin b → Dual F W)
    (z : W) (h : Fin 5 → W) :
    ∑ j, ∑ i, (if pairSecond j = 4 then 0 else β i (h (pairFirst j)) (h (pairSecond j)) *
      quarticForm β y z j i (h (pairComplement j 0)) (h (pairComplement j 1))) =
    matchingExpansion β y (Function.update h 4 z) := by
  have hj : ∀ j, ∑ i, (if pairSecond j = 4 then 0 else β i (h (pairFirst j)) (h (pairSecond j)) *
      quarticForm β y z j i (h (pairComplement j 0)) (h (pairComplement j 1))) =
      ∑ x ∈ univ.filter (fun x => quarticPair x = j), ∑ i,
        β i (h (pairFirst (quarticPair x))) (h (pairSecond (quarticPair x))) *
          quarticContribution β y z x i (h (pairComplement (quarticPair x) 0))
            (h (pairComplement (quarticPair x) 1)) := by
    intro j
    by_cases hj : pairSecond j = 4
    · have he : univ.filter (fun x => quarticPair x = j) = ∅ :=
        filter_eq_empty_iff.2 fun x _ hx => pairSecond_quarticPair x (hx ▸ hj)
      rw [he, sum_empty]
      exact sum_eq_zero fun i _ => ite_eq_left_iff.2 fun h => absurd hj h
    · simp only [hj, ↓reduceIte, quarticForm, LinearMap.sum_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl fun j _ => hj j, sum_fiberwise]
  unfold matchingExpansion
  refine sum_congr rfl fun x _ => ?_
  fin_cases x <;>
    simp [quarticPair, linearPair, quarticContribution, quarticCoefficient, matchingFirst,
      matchingSecond, matchingPoint, pairFirst, pairSecond, pairComplement, mul_sum,
      LinearMap.sum_apply] <;>
    first
      | (refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
      | (rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)

theorem matchingExpansion_eq_of_eq_zero (β : Fin b → W →ₗ[F] W →ₗ[F] F)
    (y : Fin 15 → Fin b → Fin b → Dual F W) (hy : ∀ x, matchingPoint x ≠ 4 → y x = 0)
    (h : Fin 5 → W) :
    matchingExpansion β y h =
      ∑ k, ∑ l, β k (h 0) (h 1) * β l (h 2) (h 3) * y 0 k l (h 4) +
        ∑ k, ∑ l, β k (h 0) (h 2) * β l (h 1) (h 3) * y 1 k l (h 4) +
          ∑ k, ∑ l, β k (h 0) (h 3) * β l (h 1) (h 2) * y 2 k l (h 4) := by
  unfold matchingExpansion
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    sum_eq_zero (s := (univ : Finset (Fin 12))) fun x _ => by
      rw [hy _ (matchingPoint_succ_ne x)]
      simp]
  simp [matchingFirst, matchingSecond, matchingPoint, pairFirst, pairSecond, add_assoc]

theorem eq_zero_of_forall_sum_flip (β : Fin b → W →ₗ[F] W →ₗ[F] F) (hβ : LinearIndependent F β)
    (c : Fin b → F) (h : ∀ w, ∑ l, c l • (β l).flip w = 0) : c = 0 := by
  have hs : ∑ l, c l • β l = 0 := by
    ext u w
    have := congrArg (fun f => f u) (h w)
    simpa using this
  exact linearIndependent_iff_injective_fintypeLinearCombination.1 hβ
    (by simp [Fintype.linearCombination_apply, hs])

theorem sub_mem_of_mem_of_mem {B : Submodule F (W →ₗ[F] W →ₗ[F] F)} {γ δ : W →ₗ[F] W →ₗ[F] F}
    (hγ : γ ∈ B) (hδ : δ ∈ B) : γ - δ ∈ B := by
  have e : γ - δ = γ + (-1 : F) • δ := LinearMap.ext₂ fun _ _ => by simp [sub_eq_add_neg]
  rw [e]
  exact B.add_mem hγ (B.smul_mem _ hδ)

variable [FiniteDimensional F W] {B : Submodule F (W →ₗ[F] W →ₗ[F] F)}
  {β : Fin b → W →ₗ[F] W →ₗ[F] F}

theorem mem_of_quartic_sum_eq_zero (hB : HasSlopeGT B 6) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β))
    (c : Fin 10 → Fin b → W →ₗ[F] W →ₗ[F] F)
    (hc : ∀ h : Fin 5 → W, ∑ j, ∑ i, (if pairSecond j = 4 then 0 else
      β i (h (pairFirst j)) (h (pairSecond j)) *
        c j i (h (pairComplement j 0)) (h (pairComplement j 1))) = 0)
    (j : Fin 10) (hj : pairSecond j ≠ 4) (i : Fin b) : c j i ∈ B := by
  by_cases hW : ∃ z₀ : W, z₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := hW
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F hz₀
    let G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F := fun j i =>
      if pairSecond j = 4 then 0 else pairTerm (c j i) ℓ 2
    have hG : ∀ h, pairExpansion β G h = 0 := by
      intro h
      have e : pairExpansion β G h = (∑ j, ∑ i, (if pairSecond j = 4 then 0 else
          β i (h (pairFirst j)) (h (pairSecond j)) *
            c j i (h (pairComplement j 0)) (h (pairComplement j 1)))) * ℓ (h 4) := by
        unfold pairExpansion
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hj : pairSecond j = 4
        · simp [G, hj]
        · simp only [G, hj, ↓reduceIte, pairTerm_apply, Function.comp_apply]
          rw [(by decide : pairFst 2 = 0), (by decide : pairSnd 2 = 1),
            pairComplement_two_eq j hj]
          ring
      rw [e, hc h, zero_mul]
    obtain ⟨m, hm⟩ := hsyz G hG j i
    have hm' : pairSum β m = pairTerm (c j i) ℓ 2 := by
      rw [hm]
      simp [G, hj]
    have key := eq_sum_of_mul_eq hB β hβB hβ (c j i) ℓ z₀ hℓ m fun y₀ y₁ y₂ => by
      have e := congrArg (fun f => f ![y₀, y₁, y₂]) hm'
      simp only [pairSum_apply, pairTerm_apply, Fin.sum_univ_three, pairFst, pairSnd] at e
      simpa using e.symm
    rw [key]
    exact B.sum_mem fun i _ => B.smul_mem _ (hβB i)
  · push Not at hW
    have e : c j i = 0 := by
      ext u v
      rw [hW u]
      simp
    rw [e]
    exact B.zero_mem

theorem eq_zero_of_matchingExpansion_eq_zero (hB : HasSlopeGT B 6) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β))
    (y : Fin 15 → Fin b → Fin b → Dual F W) (hy : ∀ h, matchingExpansion β y h = 0) :
    y = 0 := by
  have hq : ∀ z j, pairSecond j ≠ 4 → ∀ i, quarticForm β y z j i ∈ B := fun z =>
    mem_of_quartic_sum_eq_zero hB hβB hβ hsyz (quarticForm β y z) fun h => by
      rw [quarticForm_sum, hy]
  have hlin : ∀ j, pairSecond j ≠ 4 → ∀ i, quarticCoefficient y (firstMatching j) i = 0 ∧
      quarticCoefficient y (secondMatching j) i = 0 := by
    intro j hj i
    refine eq_zero_of_forall_exists_mem (hB.mono (by norm_num)) β hβB hβ _ _ fun z => ?_
    have hQ : (∑ x, (if quarticPair x = j ∧ matchingPoint x = 4 then
        ∑ l, y x i l z • β l else 0)) ∈ B := by
      refine B.sum_mem fun x _ => ?_
      split_ifs
      · exact B.sum_mem fun l _ => B.smul_mem _ (hβB l)
      · exact B.zero_mem
    have hγ := sub_mem_of_mem_of_mem (hq z j hj i) hQ
    refine ⟨_, hγ, fun u w => ?_⟩
    · fin_cases j <;>
        first
          | exact absurd (by decide) hj
          | (rw [quarticForm, Finset.sum_filter]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero];
              simp [quarticPair, linearPair, quarticContribution, quarticCoefficient,
                firstMatching, secondMatching, matchingFirst, matchingSecond, matchingPoint,
                pairFirst, pairSecond, pairComplement, LinearMap.sum_apply])
  have hmid : ∀ x, matchingPoint x ≠ 4 → y x = 0 := by
    intro x hx
    have hq0 : ∀ i, quarticCoefficient y x i = 0 := fun i => by
      rcases matching_of_matchingPoint_ne x hx with e | e
      · have := (hlin _ (pairSecond_quarticPair x) i).1
        rwa [e] at this
      · have := (hlin _ (pairSecond_quarticPair x) i).2
        rwa [e] at this
    funext a c
    by_cases hx4 : pairSecond (matchingFirst x) = 4
    · have := congrFun (hq0 c) a
      simpa [quarticCoefficient, hx4] using this
    · have := congrFun (hq0 a) c
      simpa [quarticCoefficient, hx4] using this
  have hfour : ∀ z w, (∀ k, ∑ l, y 0 k l z • (β l).flip w = 0) ∧
      (∀ k, ∑ l, y 1 k l z • (β l).flip w = 0) ∧ (∀ l, ∑ k, y 2 k l z • (β k).flip w = 0) := by
    intro z w
    let ℓ₃ : Fin b → Dual F W := fun k => ∑ l, y 0 k l z • (β l).flip w
    let ℓ₂ : Fin b → Dual F W := fun k => ∑ l, y 1 k l z • (β l).flip w
    let ℓ₁ : Fin b → Dual F W := fun l => ∑ k, y 2 k l z • (β k).flip w
    have hrel : ∀ a a' c, ∑ i, (β i a a' * ℓ₃ i c + β i a c * ℓ₂ i a' + β i a' c * ℓ₁ i a) = 0 := by
      intro a a' c
      have e := hy ![a, a', c, w, z]
      rw [matchingExpansion_eq_of_eq_zero β y hmid] at e
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at e
      rw [← e]
      simp only [ℓ₁, ℓ₂, ℓ₃, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.flip_apply, mul_sum, sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    obtain ⟨h₁, h₂, h₃⟩ := eq_zero_of_sum_eq_zero (hB.mono (show 2 ≤ 6 by norm_num)) le_rfl β
      hβB hβ ℓ₁ ℓ₂ ℓ₃ hrel
    exact ⟨fun k => congrFun h₃ k, fun k => congrFun h₂ k, fun l => congrFun h₁ l⟩
  funext x
  by_cases hx : matchingPoint x = 4
  · funext k l
    ext z
    simp only [Pi.zero_apply, LinearMap.zero_apply]
    rcases matchingPoint_eq_four x hx with rfl | rfl | rfl
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun l => y 0 k l z)
        fun w => (hfour z w).1 k) l
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun l => y 1 k l z)
        fun w => (hfour z w).2.1 k) l
    · exact congrFun (eq_zero_of_forall_sum_flip β hβ (fun k => y 2 k l z)
        fun w => (hfour z w).2.2 l) k
  · exact hmid x hx

omit [FiniteDimensional F W] in
theorem mem_range_of_pairExpansion_eq
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β))
    (G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F) (y : Fin 15 → Fin b → Fin b → Dual F W)
    (hGy : ∀ h, pairExpansion β G h = matchingExpansion β y h) (j : Fin 10) (i : Fin b) :
    G j i ∈ LinearMap.range (pairSum β) := by
  let ℓ : Fin 10 → Fin b → Fin 3 → Fin b → Dual F W := fun j a k c =>
    if matchingFirst (matchingOf j k) = j then y (matchingOf j k) a c else 0
  have hℓ : matchingOfCoefficients ℓ = y := by
    funext x a c
    simp only [matchingOfCoefficients, ℓ, matchingOf_matchingFirst, matchingOf_matchingSecond,
      ↓reduceIte, matchingFirst_ne_matchingSecond x, add_zero]
  have h0 : ∀ h, pairExpansion β (G - fun j i => pairSum β (ℓ j i)) h = 0 := fun h => by
    rw [pairExpansion_sub, hGy, pairExpansion_pairSum, hℓ, sub_self]
  have hmem := hsyz _ h0 j i
  have e : G j i = (G - fun j i => pairSum β (ℓ j i)) j i + pairSum β (ℓ j i) := by simp
  rw [e]
  exact add_mem hmem (LinearMap.mem_range_self _ _)

theorem freeCoordinates_of_firstSyzygies (hB : HasSlopeGT B 6) (hβB : ∀ i, β i ∈ B)
    (hβ : LinearIndependent F β)
    (hsyz : ∀ G : Fin 10 → Fin b → (Fin 3 → W) →ₘₗ[F] F, (∀ h, pairExpansion β G h = 0) →
      ∀ j i, G j i ∈ LinearMap.range (pairSum β)) :
    FreeCoordinates β :=
  ⟨fun G y hGy => mem_range_of_pairExpansion_eq hsyz G y hGy,
    fun y hy => eq_zero_of_matchingExpansion_eq_zero hB hβB hβ hsyz y hy⟩

end

def FreeCoordinatesOfSlope : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [AddCommGroup W] [Module (ZMod p) W]
    [FiniteDimensional (ZMod p) W] (B : Submodule (ZMod p) (W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p))
    (b : ℕ) (β : Fin b → W →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p),
    HasSlopeGT B 1280 → IsFlipStable B → (∀ i, β i ∈ B) → LinearIndependent (ZMod p) β →
      (∀ γ ∈ B, ∃ c : Fin b → ZMod p, γ = ∑ i, c i • β i) → FreeCoordinates β

theorem freeCoordinatesOfSlope_of_firstSyzygiesOfSlope (hsyz : FirstSyzygiesOfSlope) :
    FreeCoordinatesOfSlope := by
  intro p _ W _ _ _ B b β hB hflip hβB hβ hspan
  exact freeCoordinates_of_firstSyzygies (hB.mono (by norm_num)) hβB hβ
    (hsyz p W B b β hB hflip hβB hβ hspan)

end B0169
