module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace B0113

open Finset

section GoodSubfamily

variable {T α : Type} [Fintype T] [DecidableEq T] [DecidableEq α]

omit [Fintype T] in
theorem sum_erase_le (F : Finset T) (f : T → T → ℕ) (M : ℕ)
    (hf : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → f x y ≤ M) :
    ∑ x ∈ F, ∑ y ∈ F.erase x, f x y ≤ F.card * (F.card - 1) * M := by
  calc ∑ x ∈ F, ∑ y ∈ F.erase x, f x y ≤ ∑ _x ∈ F, (F.card - 1) * M := by
        refine sum_le_sum fun x hx => ?_
        calc ∑ y ∈ F.erase x, f x y ≤ ∑ _y ∈ F.erase x, M :=
              sum_le_sum fun y hy => hf x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
          _ = (F.card - 1) * M := by rw [sum_const, card_erase_of_mem hx, smul_eq_mul]
    _ = F.card * (F.card - 1) * M := by rw [sum_const, smul_eq_mul, mul_assoc]

theorem exists_hall_subfamily (clean : T → Finset α) (v : T → ℕ) (a c : T → T → ℕ)
    {ρ s0 t B : ℕ} (hB : 2 ^ 20 * t ≤ B)
    (hclean : ∀ x, ρ ≤ (clean x).card) (hv : ∀ x, v x ≤ s0) (hs0 : s0 ≤ ρ)
    (hunion : ∀ x y, x ≠ y → ρ + a x y ≤ (clean x ∪ clean y).card + c x y)
    (hca : ∀ x y, x ≠ y → 65536 * c x y ≤ a x y)
    (hwindow : ∀ x y, x ≠ y → a x y + t ≤ B → c x y = 0)
    (hvote : ∀ F : Finset T, ∑ x ∈ F, v x ≤ s0 + ∑ x ∈ F, ∑ y ∈ F.erase x, c x y) :
    ∃ X : Finset T, (∀ F ⊆ X, ∑ x ∈ F, v x ≤ (F.biUnion clean).card) ∧
      ∑ x ∈ X, v x ≤ 2 * ρ ∧
      ∀ x ∉ X, 0 < v x → ∀ m n, m < v x → n ≤ m + ∑ y ∈ X, (t + c x y) →
        n ≤ ∑ y ∈ X, v y → 64 * t + n ≤ (clean x).card ∧ 4 * v x + n ≤ (clean x).card := by
  have hB' : 1048576 * t ≤ B := by norm_num at hB; exact hB
  by_cases hr : 256 * t < ρ
  · set X := univ.filter fun x => (clean x).card < 16 * v x with hX
    have hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 2047 * c x y ≤ ρ := by
      intro x hx y hy hxy
      have h1 := hunion x y hxy
      have h2 := hca x y hxy
      have h3 := card_union_le (clean x) (clean y)
      have h4 := (mem_filter.mp hx).2
      have h5 := (mem_filter.mp hy).2
      have h6 := hv x
      have h7 := hv y
      omega
    have hcard : X.card ≤ 31 := by
      by_contra hc
      push Not at hc
      obtain ⟨F, hFX, hFc⟩ := exists_subset_card_eq (show 32 ≤ X.card by omega)
      have hv1 := hvote F
      have hp := sum_erase_le F (fun x y => 2047 * c x y) ρ
        fun x hx y hy hxy => hpair x (hFX hx) y (hFX hy) hxy
      simp only [← mul_sum] at hp
      rw [hFc] at hp
      have hl : ∑ x ∈ F, ((clean x).card + 1) ≤ ∑ x ∈ F, 16 * v x :=
        sum_le_sum fun x hx => (mem_filter.mp (hFX hx)).2
      have hl2 : ∑ x ∈ F, (ρ + 1) ≤ ∑ x ∈ F, ((clean x).card + 1) :=
        sum_le_sum fun x _ => Nat.add_le_add_right (hclean x) 1
      rw [sum_const, hFc, smul_eq_mul] at hl2
      rw [← mul_sum] at hl
      omega
    refine ⟨X, ?_, ?_, ?_⟩
    · intro F hFX
      rcases Nat.lt_or_ge 1 F.card with h2 | h1
      · obtain ⟨x0, hx0, y0, hy0, hne⟩ := one_lt_card.mp h2
        obtain ⟨p, hp, hmax⟩ := exists_max_image F.offDiag (fun p => a p.1 p.2)
          ⟨(x0, y0), mem_offDiag.mpr ⟨hx0, hy0, hne⟩⟩
        rw [mem_offDiag] at hp
        have hv1 := hvote F
        have hFc : F.card ≤ 31 := (card_le_card hFX).trans hcard
        have hs := sum_erase_le F (fun x y => 65536 * c x y) (a p.1 p.2) fun x hx y hy hxy =>
          (hca x y hxy).trans (hmax (x, y) (mem_offDiag.mpr ⟨hx, hy, hxy⟩))
        simp only [← mul_sum] at hs
        have hFF : F.card * (F.card - 1) ≤ 31 * 30 := Nat.mul_le_mul hFc (by omega)
        have hFF' := Nat.mul_le_mul_right (a p.1 p.2) hFF
        have hu := hunion p.1 p.2 hp.2.2
        have hc := hca p.1 p.2 hp.2.2
        have hsub : (clean p.1 ∪ clean p.2).card ≤ (F.biUnion clean).card :=
          card_le_card (union_subset (subset_biUnion_of_mem clean hp.1)
            (subset_biUnion_of_mem clean hp.2.1))
        omega
      · rcases Nat.lt_or_ge 0 F.card with h0 | h0
        · obtain ⟨x, rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
          rw [sum_singleton, singleton_biUnion]
          exact (hv x).trans (hs0.trans (hclean x))
        · rw [card_eq_zero.mp (show F.card = 0 by omega), sum_empty]
          exact Nat.zero_le _
    · have hv1 := hvote X
      have hp := sum_erase_le X (fun x y => 2047 * c x y) ρ hpair
      simp only [← mul_sum] at hp
      have hXX : X.card * (X.card - 1) ≤ 31 * 30 := Nat.mul_le_mul hcard (by omega)
      have hXX' := Nat.mul_le_mul_right ρ hXX
      omega
    · intro x hx hvx m n hm hn _
      have hx' : 16 * v x ≤ (clean x).card := by
        by_contra hc
        exact hx (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      have hcy : ∀ y ∈ X, 4095 * c x y ≤ (clean x).card := by
        intro y hy
        have hxy : x ≠ y := fun e => hx (e ▸ hy)
        have h1 := hunion x y hxy
        have h2 := hca x y hxy
        have h3 := card_union_le (clean x) (clean y)
        have h4 := (mem_filter.mp hy).2
        have h6 := hv y
        have h7 := hclean x
        omega
      have hsum : ∑ y ∈ X, (t + c x y) = X.card * t + ∑ y ∈ X, c x y := by
        rw [sum_add_distrib, sum_const, smul_eq_mul]
      have hc2 : ∑ y ∈ X, 4095 * c x y ≤ ∑ _y ∈ X, (clean x).card := sum_le_sum hcy
      rw [← mul_sum, sum_const, smul_eq_mul] at hc2
      have hXt := Nat.mul_le_mul_right t hcard
      have hXl := Nat.mul_le_mul_right (clean x).card hcard
      have h7 := hclean x
      omega
  · push Not at hr
    set X := univ.filter fun x => 0 < v x ∧ (clean x).card ≤ 128 * (ρ + t) with hX
    have hzero : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c x y = 0 := by
      intro x hx y hy hxy
      refine hwindow x y hxy ?_
      have h1 := hunion x y hxy
      have h2 := hca x y hxy
      have h3 := card_union_le (clean x) (clean y)
      have h4 := (mem_filter.mp hx).2
      have h5 := (mem_filter.mp hy).2
      omega
    have hpairs : ∀ F ⊆ X, ∑ x ∈ F, ∑ y ∈ F.erase x, c x y = 0 := by
      intro F hFX
      refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
      exact hzero x (hFX hx) y (hFX (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
    refine ⟨X, ?_, ?_, ?_⟩
    · intro F hFX
      have hv1 := hvote F
      rw [hpairs F hFX] at hv1
      rcases F.eq_empty_or_nonempty with hF | ⟨x, hx⟩
      · rw [hF, sum_empty]
        exact Nat.zero_le _
      · have := card_le_card (subset_biUnion_of_mem clean hx)
        have := hclean x
        omega
    · have hv1 := hvote X
      rw [hpairs X (Subset.refl X)] at hv1
      omega
    · intro x hx hvx m n _ _ hn
      have hv1 := hvote X
      rw [hpairs X (Subset.refl X)] at hv1
      have hx' : 128 * (ρ + t) < (clean x).card := by
        by_contra hc
        exact hx (mem_filter.mpr ⟨mem_univ _, hvx, by omega⟩)
      have := hv x
      omega

end GoodSubfamily

end B0113
