module

public import B0192.SkewLaurent.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

namespace B0192

noncomputable section

namespace SkewLaurentSeries

section Ring

variable {E : Type*} [Ring E] (σ : RingAut E)

theorem term_neg (e : E) (n : ℤ) : term σ (-e) n = -term σ e n := by
  ext x
  change -e * (σ ^ n) x = -(e * (σ ^ n) x)
  rw [neg_mul]

theorem neg_mem_carrier {x : HahnSeries ℤ (AddMonoid.End E)} (hx : x ∈ carrier σ) :
    -x ∈ carrier σ := fun n => by
  obtain ⟨e, he⟩ := hx n
  exact ⟨-e, by rw [HahnSeries.coeff_neg, he, term_neg]⟩

def subring : Subring (HahnSeries ℤ (AddMonoid.End E)) :=
  { subsemiring σ with neg_mem' := neg_mem_carrier σ }

variable {σ}

instance : Ring (SkewLaurentSeries E σ) :=
  inferInstanceAs (Ring (subring σ))

theorem coeff_neg (f : SkewLaurentSeries E σ) (n : ℤ) : (-f).coeff n = -f.coeff n := by
  change (-f.toHahnSeries).coeff n 1 = _
  rw [HahnSeries.coeff_neg]
  rfl

end Ring

section Semiring

variable {S : Type*} [Semiring S] {σ : RingAut S}

theorem toHahnSeries_coeff_eq_zero {f : SkewLaurentSeries S σ} {n : ℤ} (h : f.coeff n = 0) :
    f.toHahnSeries.coeff n = 0 := by
  rw [coeff_toHahnSeries, h, term_zero]

theorem coeff_mul_eq_sum_range (f g : SkewLaurentSeries S σ) {N M : ℤ}
    (hf : ∀ i < N, f.coeff i = 0) (hg : ∀ j < M, g.coeff j = 0) (k : ℕ) :
    (f * g).coeff (N + M + k) = ∑ l ∈ Finset.range (k + 1),
      f.coeff (N + l) * (σ ^ (N + l)) (g.coeff (M + (k - l : ℕ))) := by
  classical
  rw [coeff_mul]
  let φ : ℕ → ℤ × ℤ := fun l => (N + l, M + (k - l : ℕ))
  have hφ : Set.InjOn φ (Finset.range (k + 1) : Set ℕ) := fun l _ l' _ h => by
    have h1 : (N + l : ℤ) = N + l' := congrArg Prod.fst h
    omega
  have himg : ∑ p ∈ (Finset.range (k + 1)).image φ, f.coeff p.1 * (σ ^ p.1) (g.coeff p.2) =
      ∑ l ∈ Finset.range (k + 1), f.coeff (N + l) * (σ ^ (N + l)) (g.coeff (M + (k - l : ℕ))) :=
    Finset.sum_image hφ
  rw [← himg]
  apply Finset.sum_subset
  · intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_antidiagonal.1 hp
    have h1 : N ≤ p.1 := le_of_not_gt fun h => hp1 (toHahnSeries_coeff_eq_zero (hf _ h))
    have h2 : M ≤ p.2 := le_of_not_gt fun h => hp2 (toHahnSeries_coeff_eq_zero (hg _ h))
    refine Finset.mem_image.2 ⟨(p.1 - N).toNat, Finset.mem_range.2 (by omega), Prod.ext ?_ ?_⟩
    · change N + ((p.1 - N).toNat : ℤ) = p.1
      omega
    · change M + ((k - (p.1 - N).toNat : ℕ) : ℤ) = p.2
      omega
  · intro p hp hpA
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hp
    change f.coeff (N + l) * (σ ^ (N + l)) (g.coeff (M + (k - l : ℕ))) = 0
    by_cases h1 : f.coeff (N + l) = 0
    · rw [h1, zero_mul]
    · by_cases h2 : g.coeff (M + (k - l : ℕ)) = 0
      · rw [h2, map_zero, mul_zero]
      · refine absurd (Finset.mem_antidiagonal.2 ⟨?_, ?_, ?_⟩) hpA
        · intro h0
          apply h1
          have h0' : f.toHahnSeries.coeff (N + l) = 0 := h0
          rw [coeff, h0']
          rfl
        · intro h0
          apply h2
          have h0' : g.toHahnSeries.coeff (M + (k - l : ℕ)) = 0 := h0
          rw [coeff, h0']
          rfl
        · have hl' := Finset.mem_range.1 hl
          change N + (l : ℤ) + (M + ((k - l : ℕ) : ℤ)) = N + M + k
          omega

theorem coeff_mul_eq_zero_of_lt (f g : SkewLaurentSeries S σ) {N M : ℤ}
    (hf : ∀ i < N, f.coeff i = 0) (hg : ∀ j < M, g.coeff j = 0) {n : ℤ} (hn : n < N + M) :
    (f * g).coeff n = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_antidiagonal.1 hp
  rcases lt_or_ge p.1 N with h | h
  · exact absurd (toHahnSeries_coeff_eq_zero (hf _ h)) hp1
  · exact absurd (toHahnSeries_coeff_eq_zero (hg _ (by omega))) hp2

theorem eq_zero_iff_coeff (f : SkewLaurentSeries S σ) : f = 0 ↔ ∀ n, f.coeff n = 0 :=
  ⟨fun h n => by rw [h, coeff_zero], fun h => ext fun n => by rw [h n, coeff_zero]⟩

theorem exists_order {f : SkewLaurentSeries S σ} (hf : f ≠ 0) :
    ∃ N, f.coeff N ≠ 0 ∧ ∀ i < N, f.coeff i = 0 := by
  classical
  obtain ⟨b, hb⟩ := f.bddBelow_support
  have hex : ∃ n, f.coeff n ≠ 0 := by
    by_contra h
    exact hf ((eq_zero_iff_coeff f).2 fun n => not_not.1 fun h' => h ⟨n, h'⟩)
  obtain ⟨N, hN, hmin⟩ := Int.exists_least_of_bdd ⟨b, fun z hz => hb hz⟩ hex
  exact ⟨N, hN, fun i hi => not_not.1 fun h => absurd (hmin i h) (not_le.2 hi)⟩

end Semiring

section DivisionRing

variable {E : Type*} [DivisionRing E] {σ : RingAut E}

def inverseSeq (c : ℕ → E) (s : ℕ → E → E) (d : E → E) (k : ℕ) : E :=
  d ((if k = 0 then 1 else 0) - ∑ l ∈ Finset.range k,
    c (l + 1) * s (l + 1) (if h : k - 1 - l < k then inverseSeq c s d (k - 1 - l) else 0))
termination_by k

theorem inverseSeq_eq (c : ℕ → E) (s : ℕ → E → E) (d : E → E) (k : ℕ) :
    inverseSeq c s d k = d ((if k = 0 then 1 else 0) - ∑ l ∈ Finset.range k,
      c (l + 1) * s (l + 1) (inverseSeq c s d (k - 1 - l))) := by
  rw [inverseSeq]
  congr 2
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [dite_eq_left (by have := Finset.mem_range.1 hl; omega)]

theorem zpow_apply_zpow_neg (n : ℤ) (y : E) : (σ ^ n) ((σ ^ (-n)) y) = y := by
  change (σ ^ n * σ ^ (-n)) y = y
  rw [← zpow_add, add_neg_cancel, zpow_zero]
  rfl

theorem exists_mul_eq_one {f : SkewLaurentSeries E σ} (hf : f ≠ 0) :
    ∃ g : SkewLaurentSeries E σ, f * g = 1 := by
  classical
  obtain ⟨N, hN, hlow⟩ := exists_order hf
  let c : ℕ → E := fun l => f.coeff (N + l)
  let s : ℕ → E → E := fun l x => (σ ^ (N + l)) x
  let d : E → E := fun x => (σ ^ (-N)) ((f.coeff N)⁻¹ * x)
  let gc : ℤ → E := fun j => if -N ≤ j then inverseSeq c s d (j + N).toNat else 0
  have hgc : BddBelow (Function.support gc) := ⟨-N, fun j hj => by
    by_contra hlt
    exact hj (ite_eq_right hlt)⟩
  let g : SkewLaurentSeries E σ := mk gc hgc
  have hg : ∀ j < -N, g.coeff j = 0 := fun j hj => by
    rw [coeff_mk]
    exact ite_eq_right (not_le.2 hj)
  have hgk : ∀ m : ℕ, g.coeff (-N + m) = inverseSeq c s d m := fun m => by
    rw [coeff_mk]
    change (if -N ≤ -N + (m : ℤ) then inverseSeq c s d ((-N + m) + N).toNat else 0) = _
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  refine ⟨g, ext fun n => ?_⟩
  rw [coeff_one]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_right hn.ne, coeff_mul_eq_zero_of_lt f g hlow hg (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    have hk := coeff_mul_eq_sum_range f g hlow hg k
    rw [show N + -N + (k : ℤ) = k by omega] at hk
    rw [hk, Finset.sum_range_succ']
    have hterm : ∀ l ∈ Finset.range k, f.coeff (N + ((l + 1 : ℕ) : ℤ)) *
        (σ ^ (N + ((l + 1 : ℕ) : ℤ))) (g.coeff (-N + ((k - (l + 1) : ℕ) : ℤ))) =
          c (l + 1) * s (l + 1) (inverseSeq c s d (k - 1 - l)) := fun l hl => by
      rw [hgk]
      congr 3
      omega
    rw [Finset.sum_congr rfl hterm]
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
    rw [hgk, inverseSeq_eq]
    change _ + f.coeff N * (σ ^ N) ((σ ^ (-N)) ((f.coeff N)⁻¹ * _)) = _
    rw [zpow_apply_zpow_neg, mul_inv_cancel_left₀ hN, add_sub_cancel]
    simp only [Nat.cast_eq_zero]

instance : Nontrivial (SkewLaurentSeries E σ) :=
  ⟨⟨0, 1, fun h => by
    have h' := congrArg (fun f : SkewLaurentSeries E σ => f.coeff 0) h
    simp only [coeff_zero, coeff_one] at h'
    exact zero_ne_one h'⟩⟩

theorem isUnit_or_eq_zero (f : SkewLaurentSeries E σ) : IsUnit f ∨ f = 0 := by
  by_cases hf : f = 0
  · exact Or.inr hf
  · left
    obtain ⟨g, hg⟩ := exists_mul_eq_one hf
    have hg0 : g ≠ 0 := fun h => by
      rw [h, mul_zero] at hg
      exact zero_ne_one hg
    obtain ⟨h, hh⟩ := exists_mul_eq_one hg0
    have hfh : f = h := by
      calc f = f * (g * h) := by rw [hh, mul_one]
        _ = h := by rw [← mul_assoc, hg, one_mul]
    exact ⟨⟨f, g, hg, by rw [hfh, hh]⟩, rfl⟩

noncomputable instance : DivisionRing (SkewLaurentSeries E σ) :=
  DivisionRing.ofIsUnitOrEqZero isUnit_or_eq_zero

end DivisionRing

end SkewLaurentSeries

end

end B0192
