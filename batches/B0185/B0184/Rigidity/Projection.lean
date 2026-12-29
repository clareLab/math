module

public import B0184.Rigidity.Component

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

section Conditioning

variable {Ω ι α β γ : Type} [Fintype Ω] {μ : Ω → ℝ}

theorem condMutualInfo_pair_given (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β) (J : Ω → ι)
    (u : Ω → γ) :
    condMutualInfo μ f g (fun ω => (J ω, u ω)) =
      ∑ b ∈ supportImage μ J, law μ J b * condMutualInfo (given μ J b) f g u := by
  have e1 : entropy μ (fun ω => (f ω, J ω, u ω)) = entropy μ (fun ω => (J ω, f ω, u ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy μ (fun ω => (g ω, J ω, u ω)) = entropy μ (fun ω => (J ω, g ω, u ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy μ (fun ω => (f ω, g ω, J ω, u ω)) =
      entropy μ (fun ω => (J ω, f ω, g ω, u ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [condMutualInfo]
  rw [e1, e2, e3, entropy_given hμ J (fun ω => (f ω, u ω)),
    entropy_given hμ J (fun ω => (g ω, u ω)), entropy_given hμ J u,
    entropy_given hμ J (fun ω => (f ω, g ω, u ω))]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem condMutualInfo_given (hμ : IsLaw μ) (f : Ω → α) (g : Ω → β) (J : Ω → ι) :
    condMutualInfo μ f g J =
      ∑ b ∈ supportImage μ J, law μ J b * mutualInfo (given μ J b) f g := by
  have e1 : entropy μ (fun ω => (f ω, J ω)) = entropy μ (fun ω => (J ω, f ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e2 : entropy μ (fun ω => (g ω, J ω)) = entropy μ (fun ω => (J ω, g ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  have e3 : entropy μ (fun ω => (f ω, g ω, J ω)) = entropy μ (fun ω => (J ω, f ω, g ω)) :=
    entropy_congr hμ.1 fun _ _ _ _ => by simp only [Prod.mk.injEq]; tauto
  simp only [condMutualInfo, mutualInfo]
  rw [e1, e2, e3, entropy_given hμ J f, entropy_given hμ J g,
    entropy_given hμ J (fun ω => (f ω, g ω))]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem prod_indicator {κ β : Type} [Fintype κ] (x y : κ → β) [∀ i, Decidable (x i = y i)]
    [Decidable (x = y)] :
    ∏ i, (if x i = y i then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem prod_dite_subset {κ : Type} [Fintype κ] [DecidableEq κ] (s : Finset κ) (f : s → ℝ) :
    ∏ i, (if h : i ∈ s then f ⟨i, h⟩ else 1) = ∏ k, f (s.equivFin.symm k) := by
  rw [Equiv.prod_comp s.equivFin.symm f,
    ← prod_subset (f := fun i => if h : i ∈ s then f ⟨i, h⟩ else 1) (subset_univ s)
      fun i _ hi => dite_eq_right hi, ← prod_coe_sort s]
  exact prod_congr rfl fun x _ => dite_eq_left x.2

end Conditioning

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V] {P : Table A B} {n : ℕ}

theorem sum_source_prod (r : Extension (power P n)) (F : Fin n → A × B → ℝ) :
    ∑ ω, r.μ ω * ∏ i, F i (source r ω i) = ∏ i, ∑ z, P z * F i z := by
  rw [sum_mul_comp r.isLaw.1 (source r) (fun g => ∏ i, F i (g i))]
  have h := sum_subset (subset_univ (supportImage r.μ (source r)))
    (f := fun g => law r.μ (source r) g * ∏ i, F i (g i)) fun g _ hg => by
      simp only [law_eq_zero_of_notMem r.isLaw.1 hg, zero_mul]
  rw [h, Fintype.prod_sum]
  refine sum_congr rfl fun g _ => ?_
  show law r.μ (source r) g * ∏ i, F i (g i) = ∏ i, P (g i) * F i (g i)
  rw [law_source_power, ← prod_mul_distrib]

theorem sum_blockLaw_prod (r : Extension (power P n)) (K : A × B → V → ℝ)
    (F : Fin n → A × B → V → ℝ) :
    ∑ ω, blockLaw r K ω * ∏ i, F i (source r ω.1 i) (ω.2 i) =
      ∏ i, ∑ z, P z * ∑ v, K z v * F i z v := by
  rw [Fintype.sum_prod_type, ← sum_source_prod r (fun i z => ∑ v, K z v * F i z v)]
  refine sum_congr rfl fun ω _ => ?_
  simp only [blockLaw, attach, productLaw, mul_assoc, ← mul_sum, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem law_eq_sum_indicator {Ω α : Type} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → α) (x : α) :
    law μ f x = ∑ ω, μ ω * (if f ω = x then 1 else 0) := by
  unfold law
  rw [prob_eq_sum_ite]

theorem law_blockLaw_output (r : Extension (power P n)) (K : A × B → V → ℝ) (w : Fin n → V) :
    law (blockLaw r K) (fun ω => ω.2) w = ∏ i, ∑ z, P z * K z (w i) := by
  rw [law_eq_sum_indicator]
  have h := sum_blockLaw_prod r K (fun i _ v => if v = w i then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at h
  rw [← h]
  exact sum_congr rfl fun ω _ => by rw [prod_indicator]; split_ifs <;> rfl

def componentCoordinates (w : Fin n → Option V) : Finset (Fin n) :=
  univ.filter fun i => w i = none

section Projected

variable (r : Extension (power P n)) (w : Fin n → Option V)

def projectedX (ω : r.Ω × (Fin n → Option V)) (k : Fin (componentCoordinates w).card) : A :=
  r.X ω.1 ((componentCoordinates w).equivFin.symm k).1

def projectedY (ω : r.Ω × (Fin n → Option V)) (k : Fin (componentCoordinates w).card) : B :=
  r.Y ω.1 ((componentCoordinates w).equivFin.symm k).1

def cellIndicator (a : Fin (componentCoordinates w).card → A)
    (b : Fin (componentCoordinates w).card → B) (i : Fin n) (z : A × B) : ℝ :=
  if h : i ∈ componentCoordinates w then
    (if z = (a ((componentCoordinates w).equivFin ⟨i, h⟩),
      b ((componentCoordinates w).equivFin ⟨i, h⟩)) then 1 else 0)
  else 1

omit [Fintype A] [Fintype B] [Fintype V] in
theorem prod_cellIndicator (ω : r.Ω × (Fin n → Option V))
    (a : Fin (componentCoordinates w).card → A) (b : Fin (componentCoordinates w).card → B) :
    ∏ i, cellIndicator w a b i (source r ω.1 i) =
      if (projectedX r w ω, projectedY r w ω) = (a, b) then 1 else 0 := by
  by_cases h : (projectedX r w ω, projectedY r w ω) = (a, b)
  · rw [ite_eq_left h]
    refine prod_eq_one fun i _ => ?_
    unfold cellIndicator
    split_ifs with hi he
    · rfl
    · exfalso
      apply he
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      have hx := congrFun ha ((componentCoordinates w).equivFin ⟨i, hi⟩)
      have hy := congrFun hb ((componentCoordinates w).equivFin ⟨i, hi⟩)
      simp only [projectedX, projectedY, Equiv.symm_apply_apply] at hx hy
      rw [← hx, ← hy]
      rfl
    · rfl
  · rw [ite_eq_right h]
    have : ∃ k, (projectedX r w ω k, projectedY r w ω k) ≠ (a k, b k) := by
      by_contra hc
      simp only [not_exists, ne_eq, not_not] at hc
      apply h
      rw [Prod.mk.injEq]
      exact ⟨funext fun k => (Prod.mk.inj (hc k)).1, funext fun k => (Prod.mk.inj (hc k)).2⟩
    obtain ⟨k, hk⟩ := this
    refine prod_eq_zero (mem_univ ((componentCoordinates w).equivFin.symm k).1) ?_
    unfold cellIndicator
    rw [dite_eq_left ((componentCoordinates w).equivFin.symm k).2]
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    rw [ite_eq_right]
    exact hk

theorem law_projected (K : A × B → Option V → ℝ) (a : Fin (componentCoordinates w).card → A)
    (b : Fin (componentCoordinates w).card → B) :
    law (blockLaw r K) (fun ω => (ω.2, (projectedX r w ω, projectedY r w ω))) (w, (a, b)) =
      ∏ i, ∑ z, P z * (K z (w i) * cellIndicator w a b i z) := by
  have hin : ∀ i z, ∑ v, K z v * ((if v = w i then 1 else 0) * cellIndicator w a b i z) =
      K z (w i) * cellIndicator w a b i z := fun i z => by
    rw [sum_eq_single (w i) (fun v _ hv => by rw [ite_eq_right hv, zero_mul, mul_zero])
      (by simp), ite_eq_left rfl, one_mul]
  simp only [← hin]
  rw [← sum_blockLaw_prod r K, law_eq_sum_indicator]
  refine sum_congr rfl fun ω _ => ?_
  rw [prod_mul_distrib, prod_indicator, prod_cellIndicator]
  congr 1
  split_ifs <;> simp_all

end Projected

section Bound

variable {j : Finset (A × B)} {K : A × B → V → ℝ}

omit [Fintype V] in
theorem componentChannel_none (P : Table A B) (j : Finset (A × B)) (K : A × B → V → ℝ) :
    ∑ z, P z * componentChannel j K z none = componentWeight P j := by
  unfold componentWeight prob
  rw [sum_filter]
  exact sum_congr rfl fun z _ => by simp only [componentChannel]; split_ifs <;> simp

theorem projected_marginal (r : Extension (power P n)) (w : Fin n → Option V)
    (hw : 0 < law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w) :
    law (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
        (fun ω => (projectedX r w ω, projectedY r w ω)) =
      power (componentLaw P j) (componentCoordinates w).card := by
  funext ⟨a, b⟩
  have hden : ∀ i, ∑ z, P z * componentChannel j K z (w i) ≠ 0 := by
    rw [law_blockLaw_output] at hw
    exact fun i => (prod_ne_zero_iff.mp hw.ne') i (mem_univ i)
  have hfac : ∀ i, (∑ z, P z * (componentChannel j K z (w i) * cellIndicator w a b i z)) /
      (∑ z, P z * componentChannel j K z (w i)) =
      if h : i ∈ componentCoordinates w then
        componentLaw P j (a ((componentCoordinates w).equivFin ⟨i, h⟩),
          b ((componentCoordinates w).equivFin ⟨i, h⟩))
      else 1 := by
    intro i
    by_cases hi : i ∈ componentCoordinates w
    · have hwi : w i = none := (mem_filter.mp hi).2
      rw [dite_eq_left hi, hwi, componentChannel_none]
      unfold cellIndicator
      simp only [dite_eq_left hi, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      unfold componentLaw condLaw componentWeight
      simp only [componentChannel]
      split_ifs <;> simp
    · rw [dite_eq_right hi]
      unfold cellIndicator
      simp only [dite_eq_right hi, mul_one]
      exact div_self (hden i)
  rw [law_given, law_projected, law_blockLaw_output, ← prod_div_distrib,
    prod_congr rfl fun i _ => hfac i,
    prod_dite_subset (componentCoordinates w) (fun x => componentLaw P j
      (a ((componentCoordinates w).equivFin x), b ((componentCoordinates w).equivFin x)))]
  simp only [power, Equiv.apply_symm_apply]

def projectedExtension (hK : IsChannel K) (r : Extension (power P n)) (w : Fin n → Option V)
    (hw : 0 < law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w) :
    Extension (power (componentLaw P j) (componentCoordinates w).card) where
  Ω := r.Ω × (Fin n → Option V)
  μ := given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w
  isLaw := isLaw_given (isLaw_blockLaw r (isChannel_componentChannel j hK)) hw
  X := projectedX r w
  Y := projectedY r w
  C := fun ω => r.C ω.1
  D := fun ω => r.D ω.1
  marginal := projected_marginal r w hw

theorem projected_costT (hK : IsChannel K) (r : Extension (power P n)) (w : Fin n → Option V)
    (hw : 0 < law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w) :
    (projectedExtension hK r w hw).costT ≤
      condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => r.C ω.1) +
        condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => r.D ω.1) +
        mutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.C ω.1) (fun ω => r.D ω.1) := by
  have hg := isLaw_given (isLaw_blockLaw r (isChannel_componentChannel j hK)) hw
  have hX : IsFnOf (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
      (projectedX r w) (fun ω => r.X ω.1) := fun ω ω' _ _ e => by
    funext k
    simp only [projectedX, e]
  have hY : IsFnOf (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
      (projectedY r w) (fun ω => r.Y ω.1) := fun ω ω' _ _ e => by
    funext k
    simp only [projectedY, e]
  have key : ∀ H : r.Ω × (Fin n → Option V) → ℕ,
      condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (projectedX r w) (projectedY r w) H ≤
        condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.X ω.1) (fun ω => r.Y ω.1) H := fun H =>
    calc _ ≤ condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (projectedX r w) (fun ω => r.Y ω.1) H := condMutualInfo_le_of_isFnOf hg _ hY H
      _ = condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.Y ω.1) (projectedX r w) H := condInfo_comm hg _ _ _
      _ ≤ condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
          (fun ω => r.Y ω.1) (fun ω => r.X ω.1) H := condMutualInfo_le_of_isFnOf hg _ hX H
      _ = _ := condInfo_comm hg _ _ _
  rw [Extension.costT_eq]
  show costTOf (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w) (projectedX r w)
    (projectedY r w) (fun ω => r.C ω.1) (fun ω => r.D ω.1) ≤ _
  unfold costTOf
  linarith [key (fun ω => r.C ω.1), key (fun ω => r.D ω.1)]

theorem sum_componentCoordinates (hP : IsLaw P) (hK : IsChannel K) (r : Extension (power P n)) :
    ∑ w ∈ supportImage (blockLaw r (componentChannel j K)) (fun ω => ω.2),
        law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w *
          ((componentCoordinates w).card : ℝ) = n * componentWeight P j := by
  have hK' := isChannel_componentChannel j hK
  have hν := isLaw_blockLaw r hK'
  rw [← sum_mul_comp hν.1 (fun ω => ω.2) (fun w => ((componentCoordinates w).card : ℝ))]
  simp only [componentCoordinates, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, mul_sum]
  rw [sum_comm]
  have hinner : ∀ i : Fin n, ∑ ω, blockLaw r (componentChannel j K) ω *
      (if ω.2 i = none then (1 : ℝ) else 0) = componentWeight P j := by
    intro i
    have h := sum_blockLaw_prod r (componentChannel j K)
      (fun l _ v => if l = i then (if v = none then (1 : ℝ) else 0) else 1)
    have hl : ∀ ω : r.Ω × (Fin n → Option V),
        ∏ l, (if l = i then (if ω.2 l = none then (1 : ℝ) else 0) else 1) =
          if ω.2 i = none then 1 else 0 := fun ω => by
      rw [prod_ite_eq']
      simp
    have hr : ∀ l, ∑ z, P z * ∑ v, componentChannel j K z v *
        (if l = i then (if v = none then (1 : ℝ) else 0) else 1) =
          if l = i then componentWeight P j else 1 := by
      intro l
      split_ifs with hli
      · simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
        exact componentChannel_none P j K
      · simp only [mul_one, (hK' _).2]
        exact hP.2
    simp only [hl, hr] at h
    rw [h, prod_ite_eq']
    simp
  rw [sum_congr rfl fun i _ => hinner i]
  simp

omit [Fintype A] [Fintype B] in
theorem N_mul_Tinf_le (Q : Table A B) (N : ℕ) : (N : ℝ) * Tinf Q ≤ T (power Q N) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    exact T_nonneg _
  · have h := Tinf_le_rate Q hpos
    rw [rate, le_div_iff₀ (Nat.cast_pos.mpr hpos)] at h
    linarith [mul_comm (N : ℝ) (Tinf Q)]

theorem projection_bound (hP : IsLaw P) (hK : IsChannel K) (r : Extension (power P n)) :
    n * componentWeight P j * Tinf (componentLaw P j) ≤
      blockGap r (componentChannel j K) r.C r.D := by
  have hK' := isChannel_componentChannel j hK
  have hν := isLaw_blockLaw r hK'
  have hterms := block_terms r hP hK' r.C r.D
  have n4 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => (r.X ω.1, r.Y ω.1))
    (fun ω => (r.C ω.1, r.D ω.1))
  have n5 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => r.C ω.1) (fun ω => r.X ω.1)
  have n6 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => r.C ω.1) (fun ω => r.Y ω.1)
  have n7 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => r.D ω.1) (fun ω => r.X ω.1)
  have n8 := condMutualInfo_nonneg hν (fun ω => ω.2) (fun ω => r.D ω.1) (fun ω => r.Y ω.1)
  have hd1 := condMutualInfo_pair_given hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => ω.2)
    (fun ω => r.C ω.1)
  have hd2 := condMutualInfo_pair_given hν (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => ω.2)
    (fun ω => r.D ω.1)
  have hd3 := condMutualInfo_given hν (fun ω => r.C ω.1) (fun ω => r.D ω.1) (fun ω => ω.2)
  have hstep : ∀ w ∈ supportImage (blockLaw r (componentChannel j K)) (fun ω => ω.2),
      law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w *
          (((componentCoordinates w).card : ℝ) * Tinf (componentLaw P j)) ≤
        law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w *
          (condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
              (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => r.C ω.1) +
            condMutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
              (fun ω => r.X ω.1) (fun ω => r.Y ω.1) (fun ω => r.D ω.1) +
            mutualInfo (given (blockLaw r (componentChannel j K)) (fun ω => ω.2) w)
              (fun ω => r.C ω.1) (fun ω => r.D ω.1)) := by
    intro w hw
    have hpos := law_pos_of_mem hν.1 hw
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    exact ((N_mul_Tinf_le _ _).trans (T_le (projectedExtension hK r w hpos))).trans
      (projected_costT hK r w hpos)
  have hsum := sum_le_sum hstep
  have e1 : ∑ w ∈ supportImage (blockLaw r (componentChannel j K)) (fun ω => ω.2),
      law (blockLaw r (componentChannel j K)) (fun ω => ω.2) w *
        (((componentCoordinates w).card : ℝ) * Tinf (componentLaw P j)) =
      n * componentWeight P j * Tinf (componentLaw P j) := by
    rw [← sum_componentCoordinates hP hK r, sum_mul]
    exact sum_congr rfl fun w _ => by ring
  simp only [mul_add, sum_add_distrib] at hsum
  rw [e1, ← hd1, ← hd2, ← hd3] at hsum
  linarith

end Bound

end B0184
