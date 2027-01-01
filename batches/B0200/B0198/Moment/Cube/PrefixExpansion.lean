module

public import B0198.Moment.Cube.FourierSums
public import B0198.Moment.Cube.MonomialCoefficients
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

namespace B0198.Moment.Cube

open Finset

variable {k : ℕ} {M : Type} [AddCommGroup M]

def bitSupport (e : Fin k → ZMod 2) : Finset (Fin k) := univ.filter fun i => e i = 1

def trueSet (δ : Fin k → Bool) : Finset (Fin k) := univ.filter fun i => δ i = true

def indicatorOf (J : Finset (Fin k)) : Fin k → Bool := fun i => decide (i ∈ J)

theorem trueSet_indicatorOf (J : Finset (Fin k)) : trueSet (indicatorOf J) = J := by
  ext i
  simp [trueSet, indicatorOf]

theorem indicatorOf_trueSet (δ : Fin k → Bool) : indicatorOf (trueSet δ) = δ := by
  funext i
  cases h : δ i <;> simp [trueSet, indicatorOf, h]

def bitEquiv : (Fin k → ZMod 2) ≃ Finset (Fin k) where
  toFun := bitSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv e := by
    funext i
    rcases zmod_two_cases (e i) with h | h <;> simp [bitSupport, h]
  right_inv S := by
    ext i
    by_cases h : i ∈ S <;> simp [bitSupport, h]

theorem mem_bitSupport {e : Fin k → ZMod 2} {i : Fin k} : i ∈ bitSupport e ↔ e i = 1 := by
  simp [bitSupport]

def evaluationAtSigns (δ : Fin k → Bool) (t : (Fin k → ZMod 2) → M) : M :=
  ∑ e, characterSign δ e • t e

theorem characterSign_eq (δ : Fin k → Bool) (e : Fin k → ZMod 2) :
    characterSign δ e = (-1) ^ (trueSet δ ∩ bitSupport e).card := by
  unfold characterSign
  have h : ∀ i, parity (if δ i then e i else 0) =
      if i ∈ trueSet δ ∩ bitSupport e then -1 else 1 := by
    intro i
    rcases zmod_two_cases (e i) with h | h <;> cases hd : δ i <;>
      simp [parity, trueSet, bitSupport, h, hd]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

theorem sum_powerset_neg_two (A : Finset (Fin k)) :
    ∑ J ∈ A.powerset, ((-2 : ℤ) ^ J.card) = (-1) ^ A.card := by
  have h := Finset.sum_pow_mul_eq_add_pow (-2 : ℤ) 1 A
  simp only [one_pow, mul_one] at h
  rw [h]
  norm_num

theorem filter_subset_powerset (A S : Finset (Fin k)) :
    A.powerset.filter (fun J => J ⊆ S) = (A ∩ S).powerset := by
  ext J
  simp [Finset.subset_inter_iff]

theorem evaluationAtSigns_eq (δ : Fin k → Bool) (t : (Fin k → ZMod 2) → M) :
    evaluationAtSigns δ t =
      ∑ J ∈ (trueSet δ).powerset, ((-2 : ℤ) ^ J.card) • monomialCoefficient J t := by
  unfold evaluationAtSigns monomialCoefficient
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hterm : ∀ J : Finset (Fin k), ((-2 : ℤ) ^ J.card) • (if ∀ i ∈ J, e i = 1 then t e else 0) =
      (if J ⊆ bitSupport e then (-2 : ℤ) ^ J.card else 0) • t e := by
    intro J
    by_cases hJ : J ⊆ bitSupport e
    · have : ∀ i ∈ J, e i = 1 := fun i hi => mem_bitSupport.mp (hJ hi)
      rw [ite_eq_left this, ite_eq_left hJ]
    · have : ¬ ∀ i ∈ J, e i = 1 := fun h => hJ fun i hi => mem_bitSupport.mpr (h i hi)
      rw [ite_eq_right this, ite_eq_right hJ, smul_zero,
        zero_smul]
  rw [Finset.sum_congr rfl fun J _ => hterm J, ← Finset.sum_smul, ← Finset.sum_filter,
    filter_subset_powerset, sum_powerset_neg_two, characterSign_eq]

theorem sum_interval_sign (K I : Finset (Fin k)) (hK : K ⊆ I) :
    ∑ J ∈ I.powerset.filter (fun J => K ⊆ J), ((-1 : ℤ) ^ (J.card - K.card)) =
      if K = I then 1 else 0 := by
  have e : ∑ J ∈ I.powerset.filter (fun J => K ⊆ J), ((-1 : ℤ) ^ (J.card - K.card)) =
      ∑ L ∈ (I \ K).powerset, (-1 : ℤ) ^ L.card := by
    refine Finset.sum_nbij' (fun J => J \ K) (fun L => L ∪ K) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact Finset.sdiff_subset_sdiff hJ.1 (le_refl K)
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_powerset] at hL ⊢
      exact ⟨Finset.union_subset (hL.trans Finset.sdiff_subset) hK, Finset.subset_union_right⟩
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact Finset.sdiff_union_of_subset hJ.2
    · intro L hL
      simp only [Finset.mem_powerset] at hL
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hL
        disjoint_sdiff_self_left)
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      rw [Finset.card_sdiff_of_subset hJ.2]
  rw [e, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm hK h, fun h => h ▸ le_refl _⟩

theorem sum_interval_sign' (K I : Finset (Fin k)) (hK : K ⊆ I) :
    ∑ J ∈ I.powerset.filter (fun J => K ⊆ J), ((-1 : ℤ) ^ (I.card - J.card)) =
      if K = I then 1 else 0 := by
  have e : ∑ J ∈ I.powerset.filter (fun J => K ⊆ J), ((-1 : ℤ) ^ (I.card - J.card)) =
      ∑ L ∈ (I \ K).powerset, (-1 : ℤ) ^ L.card := by
    refine Finset.sum_nbij' (fun J => I \ J) (fun L => I \ L) ?_ ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact Finset.sdiff_subset_sdiff (le_refl I) hJ.2
    · intro L hL
      simp only [Finset.mem_filter, Finset.mem_powerset] at hL ⊢
      refine ⟨Finset.sdiff_subset, fun x hx => ?_⟩
      refine Finset.mem_sdiff.mpr ⟨hK hx, fun hxL => ?_⟩
      exact (Finset.mem_sdiff.mp (hL hxL)).2 hx
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      exact Finset.sdiff_sdiff_eq_self hJ.1
    · intro L hL
      simp only [Finset.mem_powerset] at hL
      exact Finset.sdiff_sdiff_eq_self (hL.trans Finset.sdiff_subset)
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
      rw [Finset.card_sdiff_of_subset hJ.1]
  rw [e, Finset.sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h => Finset.Subset.antisymm hK h, fun h => h ▸ le_refl _⟩

theorem sum_swap_powerset {N : Type} [AddCommMonoid N] (I : Finset (Fin k))
    (F : Finset (Fin k) → Finset (Fin k) → N) :
    ∑ J ∈ I.powerset, ∑ K ∈ J.powerset, F J K =
      ∑ K ∈ I.powerset, ∑ J ∈ I.powerset.filter (fun J => K ⊆ J), F J K := by
  refine Finset.sum_comm' fun J K => ?_
  simp only [Finset.mem_powerset, Finset.mem_filter]
  exact ⟨fun h => ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h => ⟨h.1.1, h.1.2⟩⟩

theorem mobius_upper (I : Finset (Fin k)) (φ : Finset (Fin k) → M) :
    ∑ J ∈ I.powerset, ∑ K ∈ J.powerset, ((-1 : ℤ) ^ (J.card - K.card)) • φ K = φ I := by
  rw [sum_swap_powerset]
  have h : ∀ K ∈ I.powerset, ∑ J ∈ I.powerset.filter (fun J => K ⊆ J),
      ((-1 : ℤ) ^ (J.card - K.card)) • φ K = if K = I then φ K else 0 := by
    intro K hK
    rw [← Finset.sum_smul, sum_interval_sign K I (Finset.mem_powerset.mp hK)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' I.powerset I,
    ite_eq_left (Finset.mem_powerset_self I)]

theorem mobius_lower (I : Finset (Fin k)) (φ : Finset (Fin k) → M) :
    ∑ J ∈ I.powerset, ((-1 : ℤ) ^ (I.card - J.card)) • ∑ K ∈ J.powerset, φ K = φ I := by
  simp_rw [Finset.smul_sum]
  rw [sum_swap_powerset]
  have h : ∀ K ∈ I.powerset, ∑ J ∈ I.powerset.filter (fun J => K ⊆ J),
      ((-1 : ℤ) ^ (I.card - J.card)) • φ K = if K = I then φ K else 0 := by
    intro K hK
    rw [← Finset.sum_smul, sum_interval_sign' K I (Finset.mem_powerset.mp hK)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' I.powerset I,
    ite_eq_left (Finset.mem_powerset_self I)]

theorem monomialCoefficient_eq_sum (I : Finset (Fin k)) (t : (Fin k → ZMod 2) → M) :
    ((-2 : ℤ) ^ I.card) • monomialCoefficient I t =
      ∑ J ∈ I.powerset, ((-1 : ℤ) ^ (I.card - J.card)) • evaluationAtSigns (indicatorOf J) t := by
  simp_rw [evaluationAtSigns_eq, trueSet_indicatorOf]
  exact (mobius_lower I fun K => ((-2 : ℤ) ^ K.card) • monomialCoefficient K t).symm

def cornerDifference (b : (Fin k → Bool) → M) (I : Finset (Fin k)) : M :=
  ∑ J ∈ I.powerset, ((-1 : ℤ) ^ (I.card - J.card)) • b (indicatorOf J)

theorem sum_cornerDifference (b : (Fin k → Bool) → M) (δ : Fin k → Bool) :
    ∑ I ∈ (trueSet δ).powerset, cornerDifference b I = b δ := by
  unfold cornerDifference
  rw [mobius_upper (trueSet δ) fun K => b (indicatorOf K), indicatorOf_trueSet]

def expansion (a : Finset (Fin k) → M) (e : Fin k → ZMod 2) : M :=
  ∑ I ∈ univ.filter (fun I => bitSupport e ⊆ I), ((-1 : ℤ) ^ (I.card - (bitSupport e).card)) • a I

theorem monomialCoefficient_expansion (a : Finset (Fin k) → M) (J : Finset (Fin k)) :
    monomialCoefficient J (expansion a) = a J := by
  unfold monomialCoefficient
  have h1 : ∀ e : Fin k → ZMod 2, (if ∀ i ∈ J, e i = 1 then expansion a e else 0) =
      (fun S : Finset (Fin k) => if J ⊆ S then ∑ I ∈ univ.filter (fun I => S ⊆ I),
        ((-1 : ℤ) ^ (I.card - S.card)) • a I else 0) (bitEquiv e) := by
    intro e
    change _ = if J ⊆ bitSupport e then _ else 0
    have hiff : (∀ i ∈ J, e i = 1) ↔ J ⊆ bitSupport e :=
      ⟨fun h i hi => mem_bitSupport.mpr (h i hi), fun h i hi => mem_bitSupport.mp (h hi)⟩
    simp only [hiff]
    rfl
  rw [Fintype.sum_congr _ _ h1, Fintype.sum_equiv bitEquiv _ (fun S => if J ⊆ S then
      ∑ I ∈ univ.filter (fun I => S ⊆ I), ((-1 : ℤ) ^ (I.card - S.card)) • a I else 0)
      (fun _ => rfl)]
  rw [← Finset.sum_filter]
  have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin k) => J ⊆ S),
      ∑ I ∈ univ.filter (fun I => S ⊆ I), ((-1 : ℤ) ^ (I.card - S.card)) • a I =
      ∑ I ∈ univ.filter (fun I : Finset (Fin k) => J ⊆ I),
        ∑ S ∈ I.powerset.filter (fun S => J ⊆ S), ((-1 : ℤ) ^ (I.card - S.card)) • a I := by
    refine Finset.sum_comm' fun S I => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    exact ⟨fun h => ⟨⟨h.2, h.1⟩, h.1.trans h.2⟩, fun h => ⟨h.1.2, h.1.1⟩⟩
  rw [h2]
  have h3 : ∀ I ∈ univ.filter (fun I : Finset (Fin k) => J ⊆ I),
      ∑ S ∈ I.powerset.filter (fun S => J ⊆ S), ((-1 : ℤ) ^ (I.card - S.card)) • a I =
        if J = I then a I else 0 := by
    intro I hI
    rw [← Finset.sum_smul, sum_interval_sign' J I (Finset.mem_filter.mp hI).2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
  simp

theorem evaluationAtSigns_expansion (a : Finset (Fin k) → M) (δ : Fin k → Bool) :
    evaluationAtSigns δ (expansion a) =
      ∑ J ∈ (trueSet δ).powerset, ((-2 : ℤ) ^ J.card) • a J := by
  rw [evaluationAtSigns_eq]
  simp_rw [monomialCoefficient_expansion]

theorem interpolation {N : Type} [AddCommGroup N] (π : M →+ N) (r : ℕ)
    (a : Finset (Fin k) → M) (b : (Fin k → Bool) → N)
    (h : ∀ I, π ((((-2 : ℤ) ^ I.card) * 2 ^ r) • a I) = cornerDifference b I)
    (δ : Fin k → Bool) :
    π ((2 ^ r : ℤ) • evaluationAtSigns δ (expansion a)) = b δ := by
  rw [evaluationAtSigns_expansion, Finset.smul_sum, map_sum, ← sum_cornerDifference b δ]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← h J, smul_smul, mul_comm]

end B0198.Moment.Cube
