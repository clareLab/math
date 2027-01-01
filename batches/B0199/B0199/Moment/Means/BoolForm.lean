module

public import B0199.Moment.Means.PrefixAction
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace B0199.Moment.Means

open Finset

section Combinatorics

variable {R : Type} [CommRing R] {t : ℕ}

theorem neg_one_pow_compl_union {A I : Finset (Fin t)} (h : Disjoint A I) :
    ((-1 : R) ^ (A ∪ I)ᶜ.card) = (-1) ^ Aᶜ.card * (-1) ^ I.card := by
  have hsub : I ⊆ Aᶜ := fun i hi => mem_compl.mpr fun ha => disjoint_left.mp h ha hi
  have e : (A ∪ I)ᶜ = Aᶜ \ I := by
    ext i
    simp only [mem_compl, mem_union, mem_sdiff]
    tauto
  have hc : Aᶜ.card = (A ∪ I)ᶜ.card + I.card := by
    rw [e, card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
  rw [hc, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

theorem mixed_sum_eq (x : Fin t → R) (F : Finset (Fin t) → Finset (Fin t) → R) :
    ∑ J : Finset (Fin t), ∑ I ∈ J.powerset, ∑ I' ∈ Jᶜ.powerset,
      (-1) ^ Jᶜ.card * ((∏ i ∈ I, x i) * (∏ i ∈ I', x i) * F (J \ I) (Jᶜ \ I')) =
    ∑ A : Finset (Fin t), (-1) ^ Aᶜ.card * F A Aᶜ := by
  classical
  have step : ∑ J : Finset (Fin t), ∑ I ∈ J.powerset, ∑ I' ∈ Jᶜ.powerset,
      (-1) ^ Jᶜ.card * ((∏ i ∈ I, x i) * (∏ i ∈ I', x i) * F (J \ I) (Jᶜ \ I')) =
      ∑ A : Finset (Fin t), ∑ W ∈ Aᶜ.powerset, ∑ I ∈ W.powerset,
        (-1) ^ (A ∪ I)ᶜ.card * ((∏ i ∈ I, x i) * (∏ i ∈ W \ I, x i) * F A (A ∪ W)ᶜ) := by
    simp only [← sum_product']
    simp only [sum_sigma']
    refine sum_nbij' (fun y => ⟨y.1 \ y.2.1, ⟨y.2.1 ∪ y.2.2, y.2.1⟩⟩)
      (fun z => ⟨z.1 ∪ z.2.2, (z.2.2, z.2.1 \ z.2.2)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨J, I, I'⟩ hy
      simp only [mem_sigma, mem_univ, mem_product, mem_powerset, true_and] at hy ⊢
      obtain ⟨hI, hI'⟩ := hy
      refine ⟨fun i hi => ?_, subset_union_left⟩
      have := @hI i
      have := @hI' i
      simp only [mem_union, mem_compl, mem_sdiff] at *
      tauto
    · rintro ⟨A, W, I⟩ hz
      simp only [mem_sigma, mem_univ, mem_product, mem_powerset, true_and] at hz ⊢
      obtain ⟨hW, hI⟩ := hz
      refine ⟨subset_union_right, fun i hi => ?_⟩
      have := @hW i
      have := @hI i
      simp only [mem_union, mem_compl, mem_sdiff] at *
      tauto
    · rintro ⟨J, I, I'⟩ hy
      simp only [mem_sigma, mem_univ, mem_product, mem_powerset, true_and] at hy
      obtain ⟨hI, hI'⟩ := hy
      simp only [Sigma.mk.injEq, heq_iff_eq, Prod.mk.injEq]
      refine ⟨?_, trivial, ?_⟩
      · ext i
        have := @hI i
        simp only [mem_union, mem_sdiff]
        tauto
      · ext i
        have := @hI i
        have := @hI' i
        simp only [mem_union, mem_sdiff, mem_compl] at *
        tauto
    · rintro ⟨A, W, I⟩ hz
      simp only [mem_sigma, mem_univ, mem_powerset, true_and] at hz
      obtain ⟨hW, hI⟩ := hz
      simp only [Sigma.mk.injEq, heq_iff_eq]
      refine ⟨?_, ?_, trivial⟩
      · ext i
        have := @hW i
        have := @hI i
        simp only [mem_union, mem_sdiff, mem_compl] at *
        tauto
      · ext i
        have := @hI i
        simp only [mem_union, mem_sdiff]
        tauto
    · rintro ⟨J, I, I'⟩ hy
      simp only [mem_sigma, mem_univ, mem_product, mem_powerset, true_and] at hy
      obtain ⟨hI, hI'⟩ := hy
      have e1 : J \ I ∪ I = J := by
        ext i
        have := @hI i
        simp only [mem_union, mem_sdiff]
        tauto
      have e2 : (I ∪ I') \ I = I' := by
        ext i
        have := @hI i
        have := @hI' i
        simp only [mem_union, mem_sdiff, mem_compl] at *
        tauto
      have e3 : (J \ I ∪ (I ∪ I'))ᶜ = Jᶜ \ I' := by
        ext i
        have := @hI i
        simp only [mem_union, mem_sdiff, mem_compl] at *
        tauto
      simp only [e1, e2, e3]
  rw [step]
  have inner : ∀ A : Finset (Fin t), ∑ W ∈ Aᶜ.powerset, ∑ I ∈ W.powerset,
      (-1) ^ (A ∪ I)ᶜ.card * ((∏ i ∈ I, x i) * (∏ i ∈ W \ I, x i) * F A (A ∪ W)ᶜ) =
      (-1) ^ Aᶜ.card * F A Aᶜ := by
    intro A
    have hW : ∀ W ∈ Aᶜ.powerset, ∑ I ∈ W.powerset,
        (-1) ^ (A ∪ I)ᶜ.card * ((∏ i ∈ I, x i) * (∏ i ∈ W \ I, x i) * F A (A ∪ W)ᶜ) =
        (if W = ∅ then 1 else 0) * ((-1) ^ Aᶜ.card * (∏ i ∈ W, x i) * F A (A ∪ W)ᶜ) := by
      intro W hWA
      rw [mem_powerset] at hWA
      have hsum : ∑ I ∈ W.powerset, (-1 : R) ^ I.card = if W = ∅ then 1 else 0 := by
        have h := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card (x := W))
        simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ite,
          Int.cast_zero] at h
        exact h
      rw [← hsum, sum_mul]
      refine sum_congr rfl fun I hI => ?_
      rw [mem_powerset] at hI
      have hdisj : Disjoint A I := disjoint_left.mpr fun i ha hi => mem_compl.mp (hWA (hI hi)) ha
      rw [neg_one_pow_compl_union hdisj, ← prod_union disjoint_sdiff, union_sdiff_of_subset hI]
      ring
    rw [sum_congr rfl hW]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' _ (∅ : Finset (Fin t)), ite_eq_left (empty_mem_powerset _), prod_empty,
      union_empty, mul_one]
  exact sum_congr rfl fun A _ => inner A

end Combinatorics

variable {G V : Type} [Group G] [AddCommGroup V] {p : ℕ}

def boolForm (β : V →+ V →+ ZMod p) {t : ℕ} (X Y : Finset (Fin t) → V) : ZMod p :=
  ∑ J : Finset (Fin t), (-1) ^ (univ \ J).card * β (X J) (Y (univ \ J))

theorem hom_sum_apply (β : V →+ V →+ ZMod p) {ι : Type} (s : Finset ι) (f : ι → V) (y : V) :
    β (∑ i ∈ s, f i) y = ∑ i ∈ s, β (f i) y := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, map_add, AddMonoidHom.add_apply, ih, sum_cons]

theorem hom_nsmul_apply (β : V →+ V →+ ZMod p) (n : ℕ) (x y : V) :
    β (n • x) y = n • β x y := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, map_add, AddMonoidHom.add_apply, ih, succ_nsmul]

omit [Group G] in
theorem boolForm_act [NeZero p] (β : V →+ V →+ ZMod p) {act : G → V → V} {t : ℕ}
    (η : Fin t → G → ZMod p) (g : G) (κ : ZMod p)
    (hκ : ∀ x y, β (act g x) (act g y) = κ * β x y) (X Y : Finset (Fin t) → V) :
    boolForm β (boolAct act η g X) (boolAct act η g Y) = κ * boolForm β X Y := by
  classical
  unfold boolForm boolAct
  have hexp : ∀ J : Finset (Fin t),
      β (∑ I ∈ J.powerset, (∏ i ∈ I, η i g).val • act g (X (J \ I)))
        (∑ I' ∈ (univ \ J).powerset, (∏ i ∈ I', η i g).val • act g (Y ((univ \ J) \ I'))) =
      ∑ I ∈ J.powerset, ∑ I' ∈ Jᶜ.powerset, (∏ i ∈ I, η i g) * (∏ i ∈ I', η i g) *
        (κ * β (X (J \ I)) (Y (Jᶜ \ I'))) := by
    intro J
    rw [← compl_eq_univ_sdiff, hom_sum_apply]
    refine sum_congr rfl fun I _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun I' _ => ?_
    rw [hom_nsmul_apply, map_nsmul, hκ, nsmul_eq_mul, nsmul_eq_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  simp only [hexp]
  simp only [← compl_eq_univ_sdiff, mul_sum]
  refine Eq.trans ?_ ((mixed_sum_eq (fun i => η i g) (fun A B => κ * β (X A) (Y B))).trans ?_)
  · refine sum_congr rfl fun J _ => sum_congr rfl fun I _ => sum_congr rfl fun I' _ => ?_
    ring
  · refine sum_congr rfl fun A _ => ?_
    ring

theorem boolForm_swap (β : V →+ V →+ ZMod p) {t : ℕ} (σ : ZMod p)
    (hσ : ∀ x y, β y x = σ * β x y) (X Y : Finset (Fin t) → V) :
    boolForm β Y X = σ * (-1) ^ t * boolForm β X Y := by
  classical
  unfold boolForm
  simp only [← compl_eq_univ_sdiff, mul_sum]
  refine Fintype.sum_bijective compl compl_involutive.bijective _ _ fun J => ?_
  rw [compl_compl, hσ (X Jᶜ) (Y J)]
  have hc : (Jᶜ).card + J.card = t := by
    rw [add_comm, card_add_card_compl, Fintype.card_fin]
  have ht : (-1 : ZMod p) ^ t = (-1) ^ Jᶜ.card * (-1) ^ J.card := by rw [← pow_add, hc]
  have h2 : ((-1 : ZMod p) ^ J.card) * (-1) ^ J.card = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [ht]
  linear_combination (-(σ * (-1) ^ Jᶜ.card * β (X Jᶜ) (Y J))) * h2

end B0199.Moment.Means
