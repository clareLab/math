module

public import B0014.NormalForm
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0014

open Finset Module Statements

open Classical

variable {n : ℕ}

theorem restrict_mono_mul (X : Set (Point n)) (j : Fin n) (C : Finset (Fin n)) :
    (fun x : X => mono {j} x) * (fun x : X => mono C x) = fun x : X => mono (insert j C) x := by
  funext x
  have h := congrFun (mono_mul {j} C) x.1
  rw [Pi.mul_apply, ← insert_eq] at h
  exact h

theorem standardOn_of_insert (X : Set (Point n)) {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A)
    (h : StandardOn X (insert j A)) : StandardOn X A := by
  unfold StandardOn NotInLowerSpan at h ⊢
  intro hA
  apply h
  have hm := Submodule.mem_map_of_mem
    (f := LinearMap.mulLeft (ZMod 2) (fun x : X => mono {j} x)) hA
  rw [Submodule.map_span, LinearMap.mulLeft_apply, restrict_mono_mul] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
  refine ⟨insert j C, ?_, ?_⟩
  · show monoKey n (insert j C) < monoKey n (insert j A)
    have hC' : monoKey n C < monoKey n A := hC
    by_cases hjC : j ∈ C
    · rw [insert_eq_of_mem hjC]
      exact hC'.trans (monoKey_lt_of_card_lt (card_lt_card (ssubset_insert hj)))
    · exact monoKey_insert_lt hjC hj hC'
  · rw [LinearMap.mulLeft_apply, restrict_mono_mul]

theorem standardOn_of_subset (X : Set (Point n)) {A B : Finset (Fin n)} (hAB : A ⊆ B)
    (hB : StandardOn X B) : StandardOn X A := by
  suffices h : ∀ k, ∀ A : Finset (Fin n), (B \ A).card = k → A ⊆ B → StandardOn X A from
    h _ A rfl hAB
  intro k
  induction k with
  | zero =>
    intro A hk hA
    have hBA : B ⊆ A := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)
    rw [subset_antisymm hA hBA]
    exact hB
  | succ k ih =>
    intro A hk hA
    obtain ⟨j, hj⟩ : (B \ A).Nonempty := card_pos.1 (by omega)
    have hjB : j ∈ B := (mem_sdiff.1 hj).1
    have hjA : j ∉ A := (mem_sdiff.1 hj).2
    refine standardOn_of_insert X hjA (ih (insert j A) ?_ (insert_subset hjB hA))
    rw [sdiff_insert, card_erase_of_mem hj, hk]
    rfl

theorem extendByZero_injective (X : Set (Point n)) :
    Function.Injective (Function.ExtendByZero.linearMap (ZMod 2) (ZMod 2)
      (Subtype.val : X → Point n)) := by
  intro g g' h
  funext x
  have hx := congrFun h x.1
  simp only [Function.ExtendByZero.linearMap_apply] at hx
  rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply] at hx
  exact hx

theorem mulLeft_eq_comp (v : BoolFun n) :
    LinearMap.mulLeft (ZMod 2) v =
      Function.ExtendByZero.linearMap (ZMod 2) (ZMod 2)
          (Subtype.val : ({x | v x = 1} : Set (Point n)) → Point n) ∘ₗ
        LinearMap.funLeft (ZMod 2) (ZMod 2)
          (Subtype.val : ({x | v x = 1} : Set (Point n)) → Point n) := by
  refine LinearMap.ext fun f => ?_
  funext x
  rw [LinearMap.mulLeft_apply, LinearMap.comp_apply, Pi.mul_apply]
  simp only [Function.ExtendByZero.linearMap_apply]
  by_cases h : v x = 1
  · have e := Subtype.val_injective.extend_apply
      (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (Subtype.val : ({x | v x = 1} : Set (Point n)) → Point n) f) 0
      (⟨x, h⟩ : ({x | v x = 1} : Set (Point n)))
    rw [h, one_mul]
    exact e.symm
  · rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h (ha ▸ a.2), Pi.zero_apply,
      zmod_two_eq_zero_of_ne_one _ h, zero_mul]

theorem restrictRank_eq (v : BoolFun n) (j : ℕ) :
    restrictRank v j = ((univ : Finset (Finset (Fin n))).filter
      fun A => A.card ≤ j ∧ StandardOn {x | v x = 1} A).card := by
  set T : Finset (Finset (Fin n)) := (univ : Finset (Finset (Fin n))).filter
    fun A => A.card ≤ j ∧ StandardOn {x | v x = 1} A with hT
  have hli : LinearIndependent (ZMod 2)
      (fun A : T => fun x : ({x | v x = 1} : Set (Point n)) => mono A.1 x) := by
    have h0 := linearIndependent_notInLowerSpan (K := ZMod 2) (monoKey n) (monoKey_injective n)
      (fun B : Finset (Fin n) => fun x : ({x | v x = 1} : Set (Point n)) => mono B x)
    refine h0.comp (fun A : T => ⟨A.1, (mem_filter.1 A.2).2.2⟩) ?_
    intro A A' h
    exact Subtype.ext (Subtype.mk.inj h)
  have hspan : (degLE n j).map (LinearMap.funLeft (ZMod 2) (ZMod 2)
      (Subtype.val : ({x | v x = 1} : Set (Point n)) → Point n)) =
      Submodule.span (ZMod 2) (Set.range fun A : T =>
        fun x : ({x | v x = 1} : Set (Point n)) => mono A.1 x) := by
    unfold degLE
    rw [Submodule.map_span, Set.image_image]
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, hA, rfl⟩
      refine Submodule.span_mono ?_ (mem_span_notInLowerSpan (K := ZMod 2) (monoKey n)
        (fun B : Finset (Fin n) => fun x : ({x | v x = 1} : Set (Point n)) => mono B x) A)
      rintro _ ⟨B, hB, rfl⟩
      have hBA : B.card ≤ A.card := by
        by_contra hc
        exact absurd hB.2 (not_le.2 (monoKey_lt_of_card_lt (not_le.1 hc)))
      exact ⟨⟨B, mem_filter.2 ⟨mem_univ B, hBA.trans hA, hB.1⟩⟩, rfl⟩
    · rintro _ ⟨A, rfl⟩
      exact ⟨A.1, (mem_filter.1 A.2).2.1, rfl⟩
  unfold restrictRank
  rw [mulLeft_eq_comp, Submodule.map_comp, ← LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (extendByZero_injective {x | v x = 1}) _), hspan,
    finrank_span_eq_card hli, Fintype.card_coe]

theorem local_lym (D : Finset (Finset (Fin n))) (hD : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D) {i : ℕ}
    (hi : 1 ≤ i) :
    i * (D.filter fun A => A.card = i).card ≤
      (n - i + 1) * (D.filter fun A => A.card = i - 1).card := by
  set U := D.filter fun A => A.card = i with hU
  set L := D.filter fun A => A.card = i - 1 with hL
  have hlow : ∀ A ∈ U, i ≤ (L.filter fun B => B ⊆ A).card := by
    intro A hA
    rw [mem_filter] at hA
    have himg : A.image (fun a => A.erase a) ⊆ L.filter fun B => B ⊆ A := by
      intro B hB
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hB
      refine mem_filter.2 ⟨mem_filter.2 ⟨hD A hA.1 _ (erase_subset a A), ?_⟩, erase_subset a A⟩
      rw [card_erase_of_mem ha, hA.2]
    have hinj : Set.InjOn (fun a => A.erase a) A := by
      intro a ha b hb hab
      by_contra hne
      have hb' : b ∈ A.erase a := mem_erase.2 ⟨Ne.symm hne, hb⟩
      rw [show A.erase a = A.erase b from hab] at hb'
      exact notMem_erase b A hb'
    calc i = (A.image fun a => A.erase a).card := by rw [card_image_of_injOn hinj, hA.2]
      _ ≤ _ := card_le_card himg
  have hup : ∀ B ∈ L, (U.filter fun A => B ⊆ A).card ≤ n - i + 1 := by
    intro B hB
    rw [mem_filter] at hB
    have himg : (U.filter fun A => B ⊆ A) ⊆ Bᶜ.image fun a => insert a B := by
      intro A hA
      rw [mem_filter, mem_filter] at hA
      obtain ⟨a, ha, hins⟩ := exists_eq_insert_iff.2 ⟨hA.2, by omega⟩
      exact mem_image.2 ⟨a, mem_compl.2 ha, hins⟩
    calc (U.filter fun A => B ⊆ A).card ≤ (Bᶜ.image fun a => insert a B).card :=
          card_le_card himg
      _ ≤ Bᶜ.card := card_image_le
      _ ≤ n - i + 1 := by
          rw [card_compl, Fintype.card_fin, hB.2]
          omega
  have hcount : ∑ A ∈ U, (L.filter fun B => B ⊆ A).card =
      ∑ B ∈ L, (U.filter fun A => B ⊆ A).card := by
    simp only [card_filter]
    exact sum_comm
  calc i * U.card = ∑ _A ∈ U, i := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ A ∈ U, (L.filter fun B => B ⊆ A).card := sum_le_sum hlow
    _ = ∑ B ∈ L, (U.filter fun A => B ⊆ A).card := hcount
    _ ≤ ∑ _B ∈ L, (n - i + 1) := sum_le_sum hup
    _ = (n - i + 1) * L.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem weighted_ratio_antitone (r C : ℕ → ℝ) (hr : Antitone r) (hC : ∀ l, 0 ≤ C l)
    (hpos : ∀ j, 0 < ∑ l ∈ range (j + 1), C l) :
    Antitone fun j => (∑ l ∈ range (j + 1), r l * C l) / ∑ l ∈ range (j + 1), C l := by
  refine antitone_nat_of_succ_le fun j => ?_
  show (∑ l ∈ range (j + 1 + 1), r l * C l) / ∑ l ∈ range (j + 1 + 1), C l ≤
    (∑ l ∈ range (j + 1), r l * C l) / ∑ l ∈ range (j + 1), C l
  rw [div_le_div_iff₀ (hpos (j + 1)) (hpos j), sum_range_succ (fun l => r l * C l) (j + 1),
    sum_range_succ C (j + 1)]
  have hle : r (j + 1) * ∑ l ∈ range (j + 1), C l ≤ ∑ l ∈ range (j + 1), r l * C l := by
    rw [mul_sum]
    refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hr ?_) (hC l)
    have := mem_range.1 hl
    omega
  have hC1 := hC (j + 1)
  nlinarith [mul_le_mul_of_nonneg_left hle hC1]

theorem card_fiber_eq_zero (D : Finset (Finset (Fin n))) {l : ℕ} (hl : n < l) :
    (D.filter fun A => A.card = l).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A _ hA
  have h := card_le_univ A
  rw [Fintype.card_fin] at h
  omega

theorem downset_ratio_antitone (D : Finset (Finset (Fin n))) (hD : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D)
    {i j : ℕ} (hij : i ≤ j) :
    ((D.filter fun A => A.card ≤ j).card : ℝ) / binomSum n j ≤
      ((D.filter fun A => A.card ≤ i).card : ℝ) / binomSum n i := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, ∀ l, c l = (D.filter fun A => A.card = l).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, ∀ l, r l = (c l : ℝ) / n.choose l := ⟨_, fun _ => rfl⟩
  have hcr : ∀ l, (c l : ℝ) = r l * n.choose l := by
    intro l
    by_cases hl : n < l
    · rw [hr, Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, mul_zero, hc]
      exact_mod_cast card_fiber_eq_zero D hl
    · have hpos : (0 : ℝ) < n.choose l := by exact_mod_cast Nat.choose_pos (not_lt.1 hl)
      rw [hr]
      exact (div_mul_cancel₀ _ hpos.ne').symm
  have hstep : ∀ l, r (l + 1) ≤ r l := by
    intro l
    by_cases hl : n ≤ l
    · have h0 : c (l + 1) = 0 := by
        rw [hc]
        exact card_fiber_eq_zero D (by omega)
      rw [hr, hr, h0, Nat.cast_zero, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hp0 : 0 < n.choose l := Nat.choose_pos (by omega)
      have hp1 : 0 < n.choose (l + 1) := Nat.choose_pos (by omega)
      have hlym := local_lym D hD (i := l + 1) (by omega)
      rw [Nat.add_sub_cancel, show n - (l + 1) + 1 = n - l by omega, ← hc, ← hc] at hlym
      have hch := Nat.choose_succ_right_eq n l
      have hnat : c (l + 1) * n.choose l ≤ c l * n.choose (l + 1) := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos l)
        calc (l + 1) * (c (l + 1) * n.choose l) = ((l + 1) * c (l + 1)) * n.choose l := by
              ring
          _ ≤ ((n - l) * c l) * n.choose l := Nat.mul_le_mul_right _ hlym
          _ = c l * (n.choose l * (n - l)) := by ring
          _ = (l + 1) * (c l * n.choose (l + 1)) := by rw [← hch]; ring
      rw [hr, hr, div_le_div_iff₀ (by exact_mod_cast hp1) (by exact_mod_cast hp0)]
      exact_mod_cast hnat
  have hpos : ∀ k, (0 : ℝ) < ∑ l ∈ range (k + 1), (n.choose l : ℝ) := by
    intro k
    have h1 : (n.choose 0 : ℝ) ≤ ∑ l ∈ range (k + 1), (n.choose l : ℝ) :=
      single_le_sum (f := fun l => (n.choose l : ℝ)) (fun l _ => Nat.cast_nonneg _)
        (mem_range.2 (Nat.succ_pos k))
    rw [Nat.choose_zero_right, Nat.cast_one] at h1
    linarith
  have hanti := weighted_ratio_antitone r (fun l => (n.choose l : ℝ))
    (antitone_nat_of_succ_le hstep) (fun l => Nat.cast_nonneg _) hpos
  have hsum : ∀ k, ((D.filter fun A => A.card ≤ k).card : ℝ) =
      ∑ l ∈ range (k + 1), r l * n.choose l := by
    intro k
    rw [card_eq_sum_card_fiberwise (f := card) (t := range (k + 1))]
    · push_cast
      refine sum_congr rfl fun l hl => ?_
      have hlk : l ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hl)
      have hfib : ((D.filter fun A => A.card ≤ k).filter fun A => A.card = l) =
          D.filter fun A => A.card = l := by
        ext A
        simp only [mem_filter]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · intro h
          exact ⟨⟨h.1, by omega⟩, h.2⟩
      rw [hfib, ← hc, hcr]
    · intro A hA
      rw [mem_coe, mem_filter] at hA
      rw [mem_coe, mem_range]
      exact Nat.lt_succ_of_le hA.2
  have hbin : ∀ k, (binomSum n k : ℝ) = ∑ l ∈ range (k + 1), (n.choose l : ℝ) := by
    intro k
    unfold binomSum
    push_cast
    rfl
  rw [hsum, hsum, hbin, hbin]
  exact hanti hij

theorem restrictRank_ratio_antitone (v : BoolFun n) {i j : ℕ} (hij : i ≤ j) :
    (restrictRank v j : ℝ) / binomSum n j ≤ (restrictRank v i : ℝ) / binomSum n i := by
  set D : Finset (Finset (Fin n)) := (univ : Finset (Finset (Fin n))).filter
    fun A => StandardOn {x | v x = 1} A with hD
  have hdown : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D := by
    intro A hA B hBA
    rw [hD, mem_filter] at hA ⊢
    exact ⟨mem_univ B, standardOn_of_subset _ hBA hA.2⟩
  have hk : ∀ k, restrictRank v k = (D.filter fun A => A.card ≤ k).card := by
    intro k
    rw [restrictRank_eq, hD, filter_filter]
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and]
    exact and_comm
  rw [hk, hk]
  exact downset_ratio_antitone D hdown hij

end B0014
