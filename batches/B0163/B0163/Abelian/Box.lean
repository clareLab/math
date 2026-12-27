module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

namespace B0163

variable {r : ℕ} {F : Type*} [AddCommGroup F] [Fintype F] [DecidableEq F]

variable (r F) in
def box (j : ℕ) : Finset ((Fin r → ℤ) × F) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(j : ℤ)) j) ×ˢ Finset.univ

omit [AddCommGroup F] [DecidableEq F] in
theorem mem_box {j : ℕ} {u : (Fin r → ℤ) × F} : u ∈ box r F j ↔ ∀ i, |u.1 i| ≤ j := by
  simp [box, Fintype.mem_piFinset, abs_le]

omit [AddCommGroup F] [DecidableEq F] in
theorem box_mono {a b : ℕ} (h : a ≤ b) : box r F a ⊆ box r F b := fun u hu =>
  mem_box.2 fun i => (mem_box.1 hu i).trans (by exact_mod_cast h)

omit [DecidableEq F] in
theorem add_mem_box {a b : ℕ} {u v : (Fin r → ℤ) × F} (hu : u ∈ box r F a)
    (hv : v ∈ box r F b) : u + v ∈ box r F (a + b) := mem_box.2 fun i => by
  rw [Prod.fst_add, Pi.add_apply, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (mem_box.1 hu i) (mem_box.1 hv i))

omit [DecidableEq F] in
theorem neg_mem_box {a : ℕ} {u : (Fin r → ℤ) × F} (hu : u ∈ box r F a) : -u ∈ box r F a :=
  mem_box.2 fun i => by
    rw [Prod.fst_neg, Pi.neg_apply, abs_neg]
    exact mem_box.1 hu i

omit [DecidableEq F] in
theorem zero_mem_box (a : ℕ) : (0 : (Fin r → ℤ) × F) ∈ box r F a :=
  mem_box.2 fun i => by simp

omit [AddCommGroup F] [DecidableEq F] in
theorem card_box (j : ℕ) : (box r F j).card = (2 * j + 1) ^ r * Fintype.card F := by
  rw [box, Finset.card_product, Fintype.card_piFinset, Int.card_Icc, Finset.card_univ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 2
  omega

omit [AddCommGroup F] [DecidableEq F] in
theorem card_box_pos (j : ℕ) [Nonempty F] : 0 < (box r F j).card := by
  rw [card_box]
  exact Nat.mul_pos (pow_pos (by omega) _) Fintype.card_pos

theorem one_sub_mul_add_pow_le {a t ε : ℝ} (r : ℕ) (ha : 0 < a) (ht : 0 ≤ t) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hrt : r * t ≤ ε * a) : (1 - ε) * (a + t) ^ r ≤ a ^ r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [pow_zero, mul_one]
    linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hta : t ≤ a := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) ht, mul_nonneg (sub_nonneg.2 hε1) ha.le]
  have hB := one_add_mul_le_pow (a := -(t / a)) (by
    have : t / a ≤ 1 := (div_le_one ha).2 hta
    linarith) r
  have h1 : 1 - ε ≤ (1 + -(t / a)) ^ r := by
    have : (r : ℝ) * (t / a) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ ha]
      exact hrt
    linarith
  have h2 : (1 + -(t / a)) ^ r * a ^ r = (a - t) ^ r := by
    rw [← mul_pow]
    congr 1
    rw [add_mul, one_mul, neg_mul, div_mul_cancel₀ t ha.ne', sub_eq_add_neg]
  have h3 : (a - t) ^ r * (a + t) ^ r ≤ a ^ r * a ^ r := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) r
  have hapos : 0 < a ^ r := pow_pos ha r
  have h4 : (1 - ε) * a ^ r * (a + t) ^ r ≤ a ^ r * a ^ r := by
    have : (1 - ε) * a ^ r ≤ (a - t) ^ r := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 hapos.le
    calc (1 - ε) * a ^ r * (a + t) ^ r ≤ (a - t) ^ r * (a + t) ^ r :=
          mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) r)
      _ ≤ a ^ r * a ^ r := h3
  have h5 : a ^ r * ((1 - ε) * (a + t) ^ r) ≤ a ^ r * a ^ r := by linarith
  exact le_of_mul_le_mul_left h5 hapos

omit [AddCommGroup F] [DecidableEq F] in
theorem card_box_add_le (b c : ℕ) (h : 129 * (r * (2 * c)) ≤ 2 * b + 1) :
    ((box r F (b + c)).card : ℝ) ≤ (1 + 1 / 128) * (box r F b).card := by
  rw [card_box, card_box]
  push_cast
  have key := one_sub_mul_add_pow_le (a := 2 * (b : ℝ) + 1) (t := 2 * c) (ε := 1 / 129) r
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by
      have : (129 : ℝ) * (r * (2 * c)) ≤ 2 * b + 1 := by exact_mod_cast h
      linarith)
  have e : 2 * ((b : ℝ) + c) + 1 = 2 * b + 1 + 2 * c := by ring
  rw [e]
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right key hF
  linarith

omit [AddCommGroup F] [DecidableEq F] in
theorem card_box_le_two_mul (j c : ℕ) (hc : c ≤ j) (h : 2 * (r * (2 * c)) ≤ 2 * (j - c) + 1) :
    ((box r F j).card : ℝ) ≤ 2 * (box r F (j - c)).card := by
  rw [card_box, card_box]
  push_cast
  have key := one_sub_mul_add_pow_le (a := 2 * ((j - c : ℕ) : ℝ) + 1) (t := 2 * c) (ε := 1 / 2) r
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by
      have : (2 : ℝ) * (r * (2 * c)) ≤ 2 * ((j - c : ℕ) : ℝ) + 1 := by exact_mod_cast h
      linarith)
  have e : 2 * (j : ℝ) + 1 = 2 * ((j - c : ℕ) : ℝ) + 1 + 2 * c := by
    rw [Nat.cast_sub hc]
    ring
  rw [e]
  have hF : (0 : ℝ) ≤ Fintype.card F := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right key hF
  linarith

theorem card_image_add_sdiff_box_le (b c : ℕ) {v : (Fin r → ℤ) × F} (hv : v ∈ box r F c) :
    (((box r F b).image (v + ·)) \ box r F b).card ≤
      (box r F (b + c)).card - (box r F b).card := by
  have hsub : (box r F b).image (v + ·) \ box r F b ⊆ box r F (b + c) \ box r F b := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx.1
    refine ⟨?_, hx.2⟩
    rw [add_comm v u]
    exact add_mem_box hu hv
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  exact Finset.card_sdiff_of_subset (box_mono (Nat.le_add_right b c))

theorem box_sub_subset_filter (j c : ℕ) (hc : c ≤ j) {x : (Fin r → ℤ) × F}
    (hx : x ∈ box r F c) :
    box r F (j - c) ⊆ (box r F j).filter fun u => u + x ∈ box r F j := by
  intro u hu
  rw [Finset.mem_filter]
  refine ⟨box_mono (Nat.sub_le j c) hu, ?_⟩
  have h := add_mem_box hu hx
  rwa [Nat.sub_add_cancel hc] at h

omit [AddCommGroup F] [DecidableEq F] in
theorem single_mem_box_one (i : Fin r) (z : ℤ) (hz : |z| ≤ 1) (φ : F) :
    ((Pi.single i z, φ) : (Fin r → ℤ) × F) ∈ box r F 1 :=
  mem_box.2 fun l => by
    by_cases h : l = i
    · subst h
      simpa using hz
    · simp [h]

omit [DecidableEq F] in
theorem closure_box_one :
    AddSubmonoid.closure (↑(box r F 1) : Set ((Fin r → ℤ) × F)) = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro ⟨n, φ⟩ -
  have hdecomp : ((n, φ) : (Fin r → ℤ) × F) =
      ∑ i : Fin r, (n i) • ((Pi.single i 1, 0) : (Fin r → ℤ) × F) + (0, φ) := by
    refine Prod.ext ?_ ?_
    · funext l
      simp [Finset.sum_apply, Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hdecomp]
  refine AddSubmonoid.add_mem _ (AddSubmonoid.sum_mem _ fun i _ => ?_)
    (AddSubmonoid.subset_closure (Finset.mem_coe.2 (mem_box.2 fun l => by simp)))
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n i)
  · rw [hm, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
      (Finset.mem_coe.2 (single_mem_box_one i 1 (by simp) 0))) m
  · rw [hm, neg_zsmul, natCast_zsmul, show -(m • ((Pi.single i 1, 0) : (Fin r → ℤ) × F)) =
      m • -((Pi.single i 1, 0) : (Fin r → ℤ) × F) by
        exact (neg_nsmul _ _).symm]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
      (Finset.mem_coe.2 (neg_mem_box (single_mem_box_one i 1 (by simp) 0)))) m

end B0163
