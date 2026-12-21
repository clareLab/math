module

public import B0034.Comb.RankFn
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0034

open Finset
open scoped symmDiff

theorem image_disjSum {α β γ : Type*} (b : α → γ) (c : β → γ) (I : Finset α) (J : Finset β) :
    Sum.elim b c '' ((I.disjSum J : Finset (α ⊕ β)) : Set (α ⊕ β)) = b '' ↑I ∪ c '' ↑J := by
  ext x
  simp only [Set.mem_image, mem_coe, Set.mem_union]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with i | j
    · exact Or.inl ⟨i, inl_mem_disjSum.mp hy, rfl⟩
    · exact Or.inr ⟨j, inr_mem_disjSum.mp hy, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨Sum.inl i, inl_mem_disjSum.mpr hi, rfl⟩
    · exact ⟨Sum.inr j, inr_mem_disjSum.mpr hj, rfl⟩

section DisjSum

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem disjSum_inter_disjSum (I I' : Finset α) (J J' : Finset β) :
    I.disjSum J ∩ I'.disjSum J' = (I ∩ I').disjSum (J ∩ J') := by
  ext x
  rcases x with a | b <;> simp [inl_mem_disjSum, inr_mem_disjSum]

theorem disjSum_union_disjSum (I I' : Finset α) (J J' : Finset β) :
    I.disjSum J ∪ I'.disjSum J' = (I ∪ I').disjSum (J ∪ J') := by
  ext x
  rcases x with a | b <;> simp [inl_mem_disjSum, inr_mem_disjSum]

theorem disjSum_symmDiff_disjSum (I I' : Finset α) (J J' : Finset β) :
    I.disjSum J ∆ I'.disjSum J' = (I ∆ I').disjSum (J ∆ J') := by
  ext x
  rcases x with a | b <;> simp [inl_mem_disjSum, inr_mem_disjSum, mem_symmDiff]

end DisjSum

structure TwoBases (n : ℕ) extends RankFn (Fin n ⊕ Fin n) where
  r_inl : r ((univ : Finset (Fin n)).disjSum ∅) = n
  r_inr : r ((∅ : Finset (Fin n)).disjSum univ) = n
  r_univ : r univ = n

namespace TwoBases

variable {n : ℕ} (T : TwoBases n)

def ρ (I J : Finset (Fin n)) : ℕ := T.r (I.disjSum J)

def d (I J : Finset (Fin n)) : ℤ := 2 * (T.ρ I J : ℤ) - I.card - J.card

noncomputable def numBases : ℕ := Nat.card {X : Finset (Fin n ⊕ Fin n) // T.IsBase X}

noncomputable def s : ℝ := Real.logb 2 T.numBases - n

noncomputable def b (I : Finset (Fin n)) : ℕ :=
  Nat.card {J : Finset (Fin n) // T.IsBase (I.disjSum Jᶜ)}

theorem indep_inl (I : Finset (Fin n)) : T.Indep (I.disjSum ∅) := by
  have h : T.Indep ((univ : Finset (Fin n)).disjSum ∅) := by
    unfold RankFn.Indep
    rw [T.r_inl, card_disjSum, card_univ, Fintype.card_fin, card_empty, add_zero]
  exact h.mono (disjSum_mono (subset_univ I) (Subset.refl ∅))

theorem indep_inr (J : Finset (Fin n)) : T.Indep ((∅ : Finset (Fin n)).disjSum J) := by
  have h : T.Indep ((∅ : Finset (Fin n)).disjSum univ) := by
    unfold RankFn.Indep
    rw [T.r_inr, card_disjSum, card_univ, Fintype.card_fin, card_empty, zero_add]
  exact h.mono (disjSum_mono (Subset.refl ∅) (subset_univ J))

theorem ρ_inl (I : Finset (Fin n)) : T.ρ I ∅ = I.card := by
  have h := T.indep_inl I
  unfold RankFn.Indep at h
  rw [ρ, h, card_disjSum, card_empty, add_zero]

theorem ρ_inr (J : Finset (Fin n)) : T.ρ ∅ J = J.card := by
  have h := T.indep_inr J
  unfold RankFn.Indep at h
  rw [ρ, h, card_disjSum, card_empty, zero_add]

theorem card_le_ρ_left (I J : Finset (Fin n)) : I.card ≤ T.ρ I J := by
  rw [← T.ρ_inl I]
  exact T.r_mono (disjSum_mono (Subset.refl I) (empty_subset J))

theorem card_le_ρ_right (I J : Finset (Fin n)) : J.card ≤ T.ρ I J := by
  rw [← T.ρ_inr J]
  exact T.r_mono (disjSum_mono (empty_subset I) (Subset.refl J))

theorem abs_card_sub_le_d (I J : Finset (Fin n)) : |(I.card : ℤ) - J.card| ≤ T.d I J := by
  have h1 := T.card_le_ρ_left I J
  have h2 := T.card_le_ρ_right I J
  unfold d
  rw [abs_le]
  constructor <;> omega

theorem d_nonneg (I J : Finset (Fin n)) : 0 ≤ T.d I J :=
  (abs_nonneg _).trans (T.abs_card_sub_le_d I J)

theorem d_empty : T.d ∅ ∅ = 0 := by
  unfold d
  rw [T.ρ_inl ∅, card_empty]
  simp

theorem d_inter_add_d_union (I I' J J' : Finset (Fin n)) :
    T.d (I ∩ I') (J ∩ J') + T.d (I ∪ I') (J ∪ J') ≤ T.d I J + T.d I' J' := by
  have h := T.r_submod (I.disjSum J) (I'.disjSum J')
  rw [disjSum_inter_disjSum, disjSum_union_disjSum] at h
  have h1 := card_union_add_card_inter I I'
  have h2 := card_union_add_card_inter J J'
  unfold d ρ
  omega

theorem dist_inl_inr (I J : Finset (Fin n)) :
    T.dist (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) = T.d I J := by
  have h1 := T.ρ_inl I
  have h2 := T.ρ_inr J
  unfold ρ at h1 h2
  unfold RankFn.dist d ρ
  rw [disjSum_union_disjSum, union_empty, empty_union, h1, h2]

theorem dist_inr_inr (J J' : Finset (Fin n)) :
    T.dist ((∅ : Finset (Fin n)).disjSum J) ((∅ : Finset (Fin n)).disjSum J') =
      (J ∆ J').card := by
  rw [RankFn.dist_of_indep]
  · rw [disjSum_symmDiff_disjSum, card_disjSum, symmDiff_self, bot_eq_empty, card_empty,
      zero_add]
  · rw [disjSum_union_disjSum, union_empty]
    exact T.indep_inr _

theorem dist_inl_inl (I I' : Finset (Fin n)) :
    T.dist (I.disjSum ∅) (I'.disjSum ∅) = (I ∆ I').card := by
  rw [RankFn.dist_of_indep]
  · rw [disjSum_symmDiff_disjSum, card_disjSum, symmDiff_self, bot_eq_empty, card_empty,
      add_zero]
  · rw [disjSum_union_disjSum, union_empty]
    exact T.indep_inl _

theorem d_le_d_add_card (I J J' : Finset (Fin n)) : T.d I J' ≤ T.d I J + (J ∆ J').card := by
  have h := T.dist_triangle (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J)
    ((∅ : Finset (Fin n)).disjSum J')
  rw [T.dist_inl_inr, T.dist_inl_inr, T.dist_inr_inr] at h
  exact h

theorem card_le_d_add_d (I J J' : Finset (Fin n)) :
    ((J ∆ J').card : ℤ) ≤ T.d I J + T.d I J' := by
  have h := T.dist_triangle ((∅ : Finset (Fin n)).disjSum J) (I.disjSum ∅)
    ((∅ : Finset (Fin n)).disjSum J')
  rw [T.dist_inr_inr, T.dist_comm ((∅ : Finset (Fin n)).disjSum J) (I.disjSum ∅),
    T.dist_inl_inr, T.dist_inl_inr] at h
  exact h

theorem card_le_d_add_card_add_d (I I' J J' : Finset (Fin n)) :
    ((I ∆ I').card : ℤ) ≤ T.d I J + (J ∆ J').card + T.d I' J' := by
  have h1 := T.dist_triangle (I.disjSum ∅) ((∅ : Finset (Fin n)).disjSum J) (I'.disjSum ∅)
  have h2 := T.dist_triangle ((∅ : Finset (Fin n)).disjSum J) ((∅ : Finset (Fin n)).disjSum J')
    (I'.disjSum ∅)
  rw [T.dist_inl_inl, T.dist_inl_inr] at h1
  rw [T.dist_inr_inr, T.dist_comm ((∅ : Finset (Fin n)).disjSum J') (I'.disjSum ∅),
    T.dist_inl_inr] at h2
  linarith

theorem numBases_eq_card :
    T.numBases = Nat.card {p : Finset (Fin n) × Finset (Fin n) // T.IsBase (p.1.disjSum p.2ᶜ)} := by
  classical
  let e : Finset (Fin n ⊕ Fin n) ≃ Finset (Fin n) × Finset (Fin n) :=
    { toFun := fun X => (X.toLeft, X.toRightᶜ)
      invFun := fun p => p.1.disjSum p.2ᶜ
      left_inv := fun X => by simp [toLeft_disjSum_toRight]
      right_inv := fun p => by simp }
  unfold numBases
  exact Nat.card_congr (e.subtypeEquiv fun X => by simp [e, toLeft_disjSum_toRight])

theorem numBases_eq_sum_b : T.numBases = ∑ I, T.b I := by
  rw [T.numBases_eq_card]
  exact (Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    fun (I J : Finset (Fin n)) => T.IsBase (I.disjSum Jᶜ))).trans Nat.card_sigma

theorem card_eq_of_isBase {I J : Finset (Fin n)} (h : T.IsBase (I.disjSum Jᶜ)) :
    J.card = I.card := by
  obtain ⟨h1, h2⟩ := h
  unfold RankFn.Indep at h1
  rw [T.r_univ, h1, card_disjSum, card_compl, Fintype.card_fin] at h2
  have := card_finset_fin_le J
  omega

theorem exists_isBase_disjSum_compl (I : Finset (Fin n)) : ∃ J, T.IsBase (I.disjSum Jᶜ) := by
  have hS : T.r ((∅ : Finset (Fin n)).disjSum univ) = T.r univ := by rw [T.r_inr, T.r_univ]
  obtain ⟨Z, hZ, hB⟩ := RankFn.exists_isBase_extension (T.indep_inl I) hS
  refine ⟨Z.toRightᶜ, ?_⟩
  have heq : I.disjSum ∅ ∪ Z = I.disjSum Z.toRightᶜᶜ := by
    rw [compl_compl]
    ext x
    rcases x with a | b
    · have : Sum.inl a ∉ Z := fun h => by simpa using (mem_sdiff.mp (hZ h)).1
      simp [this]
    · simp
  rw [← heq]
  exact hB

noncomputable def exchange (I : Finset (Fin n)) : Finset (Fin n) :=
  (T.exists_isBase_disjSum_compl I).choose

theorem isBase_exchange (I : Finset (Fin n)) : T.IsBase (I.disjSum (T.exchange I)ᶜ) :=
  (T.exists_isBase_disjSum_compl I).choose_spec

theorem card_exchange (I : Finset (Fin n)) : (T.exchange I).card = I.card :=
  T.card_eq_of_isBase (T.isBase_exchange I)

noncomputable def e (I : Finset (Fin n)) : ℤ := T.d I (T.exchange I)

theorem e_eq (I : Finset (Fin n)) : T.e I = 2 * ((T.ρ I (T.exchange I) : ℤ) - I.card) := by
  unfold e d
  rw [T.card_exchange]
  ring

theorem e_nonneg (I : Finset (Fin n)) : 0 ≤ T.e I := T.d_nonneg _ _

theorem two_pow_le_b (I : Finset (Fin n)) : 2 ^ (T.ρ I (T.exchange I) - I.card) ≤ T.b I := by
  classical
  obtain ⟨Z, hZ, hind, hr⟩ := RankFn.exists_indep_extension (T.indep_inl I)
    ((∅ : Finset (Fin n)).disjSum (T.exchange I))
  have hZeq : I.disjSum ∅ ∪ Z = I.disjSum Z.toRight := by
    ext x
    rcases x with a | b
    · have : Sum.inl a ∉ Z := fun h => by simpa using (mem_sdiff.mp (hZ h)).1
      simp [this]
    · simp
  have hZsub : Z.toRight ⊆ T.exchange I := by
    intro j hj
    rw [mem_toRight] at hj
    simpa using (mem_sdiff.mp (hZ hj)).1
  rw [hZeq] at hind hr
  rw [disjSum_union_disjSum, union_empty, empty_union] at hr
  have hind' := hind
  unfold RankFn.Indep at hind'
  rw [card_disjSum] at hind'
  have hcard : Z.toRight.card = T.ρ I (T.exchange I) - I.card := by
    unfold ρ
    omega
  have hbase := T.isBase_exchange I
  have hex : ∀ U : Finset (Fin n), ∃ J : Finset (Fin n),
      U ⊆ Z.toRight → T.IsBase (I.disjSum Jᶜ) ∧ Jᶜ ∩ T.exchange I = U := by
    intro U
    by_cases hU : U ⊆ Z.toRight
    · have hindU : T.Indep (I.disjSum U) := hind.mono (disjSum_mono (Subset.refl I) hU)
      obtain ⟨Z', hZ', hB'⟩ := RankFn.exists_isBase_extension hindU hbase.2
      refine ⟨(U ∪ Z'.toRight)ᶜ, fun _ => ⟨?_, ?_⟩⟩
      · have heq : I.disjSum U ∪ Z' = I.disjSum (U ∪ Z'.toRight)ᶜᶜ := by
          rw [compl_compl]
          ext x
          rcases x with a | b
          · have : Sum.inl a ∉ Z' := fun h => by simpa using mem_sdiff.mp (hZ' h)
            simp [this]
          · simp
        rw [← heq]
        exact hB'
      · rw [compl_compl]
        ext j
        simp only [mem_inter, mem_union, mem_toRight]
        constructor
        · rintro ⟨h | h, hj⟩
          · exact h
          · exfalso
            have h2 := (mem_sdiff.mp (hZ' h)).1
            simp only [inr_mem_disjSum, mem_compl] at h2
            exact h2 hj
        · intro h
          exact ⟨Or.inl h, hZsub (hU h)⟩
    · exact ⟨∅, fun h => absurd h hU⟩
  choose g hg using hex
  have hb : T.b I = (univ.filter fun J : Finset (Fin n) => T.IsBase (I.disjSum Jᶜ)).card := by
    unfold b
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← hcard, hb, ← card_powerset]
  refine card_le_card_of_injOn g (fun U hU => ?_) (fun U₁ h₁ U₂ h₂ heq => ?_)
  · rw [mem_coe, mem_powerset] at hU
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, (hg U hU).1⟩
  · rw [mem_coe, mem_powerset] at h₁ h₂
    rw [← (hg U₁ h₁).2, ← (hg U₂ h₂).2, heq]

theorem two_pow_le_numBases : 2 ^ n ≤ T.numBases := by
  rw [T.numBases_eq_sum_b]
  calc 2 ^ n = ∑ _I : Finset (Fin n), 1 := by simp [card_univ, Fintype.card_finset]
    _ ≤ ∑ I, T.b I := sum_le_sum fun I _ => Nat.one_le_two_pow.trans (T.two_pow_le_b I)

theorem numBases_pos : 0 < T.numBases := lt_of_lt_of_le (Nat.two_pow_pos n) T.two_pow_le_numBases

theorem n_le_logb : (n : ℝ) ≤ Real.logb 2 T.numBases := by
  have h : (2 : ℝ) ^ n ≤ T.numBases := by exact_mod_cast T.two_pow_le_numBases
  rw [Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast T.numBases_pos), Real.rpow_natCast]
  exact h

theorem s_nonneg : 0 ≤ T.s := by
  unfold s
  linarith [T.n_le_logb]

theorem sum_e_le : (∑ I, (T.e I : ℝ)) ≤ 2 ^ n * (2 * T.s) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hbpos : ∀ I, (0 : ℝ) < T.b I := fun I => by
    exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos _) (T.two_pow_le_b I)
  have hk : ∀ I, (T.e I : ℝ) / 2 ≤ Real.log (T.b I) / Real.log 2 := by
    intro I
    have h1 := T.two_pow_le_b I
    have h2 := T.card_le_ρ_left I (T.exchange I)
    rw [Real.log_div_log, Real.le_logb_iff_rpow_le one_lt_two (hbpos I)]
    have : (T.e I : ℝ) / 2 = ((T.ρ I (T.exchange I) - I.card : ℕ) : ℝ) := by
      rw [T.e_eq]
      push_cast [h2]
      ring
    rw [this, Real.rpow_natCast]
    exact_mod_cast h1
  have hw : ∑ _I : Finset (Fin n), (1 / 2 ^ n : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hjensen := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := univ)
    (w := fun _ => (1 / 2 ^ n : ℝ)) (p := fun I : Finset (Fin n) => (T.b I : ℝ))
    (fun _ _ => by positivity) hw (fun I _ => Set.mem_Ioi.mpr (hbpos I))
  simp only [smul_eq_mul] at hjensen
  have hN : (∑ I : Finset (Fin n), (T.b I : ℝ)) = T.numBases := by
    rw [T.numBases_eq_sum_b]
    push_cast
    rfl
  rw [← mul_sum, ← mul_sum, hN] at hjensen
  have hNpos : (0 : ℝ) < T.numBases := by exact_mod_cast T.numBases_pos
  have hlogN : Real.log (1 / 2 ^ n * T.numBases) = Real.log T.numBases - n * Real.log 2 := by
    rw [Real.log_mul (by positivity) hNpos.ne', one_div, Real.log_inv, Real.log_pow]
    ring
  rw [hlogN] at hjensen
  have hlog_le : (∑ I : Finset (Fin n), Real.log (T.b I)) ≤
      2 ^ n * (Real.log T.numBases - n * Real.log 2) := by
    have h' := mul_le_mul_of_nonneg_left hjensen h2n.le
    rw [← mul_assoc, mul_one_div_cancel h2n.ne', one_mul] at h'
    exact h'
  have hhalf : (∑ I, (T.e I : ℝ)) / 2 ≤ (∑ I : Finset (Fin n), Real.log (T.b I)) / Real.log 2 := by
    rw [sum_div, sum_div]
    exact sum_le_sum fun I _ => hk I
  have hhalf_le : (∑ I, (T.e I : ℝ)) / 2 ≤ 2 ^ n * (Real.log T.numBases - n * Real.log 2) /
      Real.log 2 := hhalf.trans (div_le_div_of_nonneg_right hlog_le hlog2.le)
  have hdiv : 2 ^ n * (Real.log T.numBases - n * Real.log 2) / Real.log 2 =
      2 ^ n * (Real.log T.numBases / Real.log 2 - n) := by
    rw [mul_div_assoc, sub_div, mul_div_cancel_right₀ _ hlog2.ne']
  unfold s
  rw [← Real.log_div_log]
  linarith [hhalf_le, hdiv]

end TwoBases

end B0034
