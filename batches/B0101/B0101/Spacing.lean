module

public import B0101.Character
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0101

open Finset

theorem sum_inv_sq_le_two {ι : Type*} (Z : Finset ι) (γ : ι → ℝ) (h1 : ∀ i ∈ Z, 1 ≤ γ i)
    (h2 : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → 1 ≤ |γ i - γ j|) : ∑ i ∈ Z, (γ i ^ 2)⁻¹ ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun i => ⌊γ i⌋₊) Z := by
    intro i hi j hj hij
    by_contra hne
    have h := h2 i hi j hj hne
    have hi0 : 0 ≤ γ i := by linarith [h1 i hi]
    have hj0 : 0 ≤ γ j := by linarith [h1 j hj]
    have a1 := Nat.floor_le hi0
    have a2 := Nat.lt_floor_add_one (γ i)
    have a3 := Nat.floor_le hj0
    have a4 := Nat.lt_floor_add_one (γ j)
    have hij' : (⌊γ i⌋₊ : ℝ) = ⌊γ j⌋₊ := by exact_mod_cast hij
    rw [hij'] at a1 a2
    have : |γ i - γ j| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hb : ∀ i ∈ Z, (γ i ^ 2)⁻¹ ≤ ((⌊γ i⌋₊ : ℝ) ^ 2)⁻¹ := by
    intro i hi
    have hi0 : 0 ≤ γ i := by linarith [h1 i hi]
    have hfle : (⌊γ i⌋₊ : ℝ) ≤ γ i := Nat.floor_le hi0
    have hfpos : (0 : ℝ) < ⌊γ i⌋₊ := by exact_mod_cast Nat.floor_pos.2 (h1 i hi)
    gcongr
  calc ∑ i ∈ Z, (γ i ^ 2)⁻¹ ≤ ∑ i ∈ Z, ((⌊γ i⌋₊ : ℝ) ^ 2)⁻¹ := sum_le_sum hb
    _ = ∑ k ∈ Z.image (fun i => ⌊γ i⌋₊), ((k : ℝ) ^ 2)⁻¹ :=
        (sum_image (f := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ k ∈ Ioo 0 ((Z.image (fun i => ⌊γ i⌋₊)).sup id + 1), ((k : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [mem_Ioo]
          refine ⟨?_, Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
          exact Nat.floor_pos.2 (h1 i hi)
        · intro k _ _
          positivity
    _ ≤ 2 := (sum_Ioo_inv_sq_le 0 _).trans (by norm_num)

theorem sum_inv_sq_le_four {ι : Type*} (Z : Finset ι) (β : ι → ℝ) (M : ℝ) (hM : 0 < M)
    (h1 : ∀ i ∈ Z, 1 ≤ M * |β i|) (h2 : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → 1 ≤ M * |β i - β j|) :
    ∑ i ∈ Z, ((M * β i) ^ 2)⁻¹ ≤ 4 := by
  classical
  rw [← sum_filter_add_sum_filter_not Z (fun i => 0 < β i)]
  have a1 : ∀ i ∈ Z.filter (fun i => 0 < β i), 1 ≤ M * β i := by
    intro i hi
    rw [mem_filter] at hi
    have := h1 i hi.1
    rwa [abs_of_pos hi.2] at this
  have a2 : ∀ i ∈ Z.filter (fun i => 0 < β i), ∀ j ∈ Z.filter (fun i => 0 < β i), i ≠ j →
      1 ≤ |M * β i - M * β j| := by
    intro i hi j hj hij
    rw [mem_filter] at hi hj
    rw [← mul_sub, abs_mul, abs_of_pos hM]
    exact h2 i hi.1 j hj.1 hij
  have a3 : ∀ i ∈ Z.filter (fun i => ¬ 0 < β i), 1 ≤ -(M * β i) := by
    intro i hi
    rw [mem_filter] at hi
    have := h1 i hi.1
    rw [abs_of_nonpos (not_lt.1 hi.2)] at this
    linarith
  have a4 : ∀ i ∈ Z.filter (fun i => ¬ 0 < β i), ∀ j ∈ Z.filter (fun i => ¬ 0 < β i), i ≠ j →
      1 ≤ |-(M * β i) - -(M * β j)| := by
    intro i hi j hj hij
    rw [mem_filter] at hi hj
    rw [show -(M * β i) - -(M * β j) = -(M * (β i - β j)) by ring, abs_neg, abs_mul,
      abs_of_pos hM]
    exact h2 i hi.1 j hj.1 hij
  have hp := sum_inv_sq_le_two _ (fun i => M * β i) a1 a2
  have hn := sum_inv_sq_le_two _ (fun i => -(M * β i)) a3 a4
  simp only [neg_sq] at hn
  linarith

def fareyFractions (B : ℕ) : Finset ℚ :=
  ((Icc 1 B ×ˢ range B).filter (fun p : ℕ × ℕ => p.2 < p.1)).image
    (fun p => (p.2 : ℚ) / p.1)

theorem card_fareyFractions_le (B : ℕ) : #(fareyFractions B) ≤ B ^ 2 := by
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp [card_product, sq]

theorem mem_fareyFractions {B : ℕ} {θ : ℚ} :
    θ ∈ fareyFractions B ↔ ∃ q k : ℕ, 1 ≤ q ∧ q ≤ B ∧ k < q ∧ θ = k / q := by
  constructor
  · intro hθ
    obtain ⟨⟨q, k⟩, hp, rfl⟩ := mem_image.1 hθ
    simp only [mem_filter, mem_product, mem_Icc, mem_range] at hp
    exact ⟨q, k, hp.1.1.1, hp.1.1.2, hp.2, rfl⟩
  · rintro ⟨q, k, h1, h2, h3, rfl⟩
    refine mem_image.2 ⟨(q, k), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3⟩

theorem zero_mem_fareyFractions {B : ℕ} (hB : 1 ≤ B) : (0 : ℚ) ∈ fareyFractions B :=
  mem_fareyFractions.2 ⟨1, 0, le_rfl, hB, one_pos, by simp⟩

theorem separation {P q k q' k' : ℕ} (hP : Nat.Coprime P q) (hP' : Nat.Coprime P q')
    (hq : 0 < q) (hq' : 0 < q') (hk : k < q) (hk' : k' < q')
    (hne : (k : ℚ) / q ≠ (k' : ℚ) / q') :
    1 / ((q * q' : ℕ) : ℝ) ≤
      |(P : ℝ) * ((k : ℝ) / q - (k' : ℝ) / q') -
        round ((P : ℝ) * ((k : ℝ) / q - (k' : ℝ) / q'))| := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqR' : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
  set X : ℤ := (k : ℤ) * q' - (k' : ℤ) * q with hX
  have hm : ((q * q' : ℕ) : ℝ) * ((P : ℝ) * ((k : ℝ) / q - (k' : ℝ) / q')) =
      ((P * X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    field_simp
  refine one_div_le_abs_sub_round (Nat.mul_pos hq hq') hm ?_
  intro n hn
  rw [hn] at hm
  have hZ : ((q * q' : ℕ) : ℤ) * n = P * X := by exact_mod_cast hm
  have hcop : IsCoprime ((q * q' : ℕ) : ℤ) (P : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.symm (Nat.Coprime.mul_right hP hP'))
  have hdvd : ((q * q' : ℕ) : ℤ) ∣ X := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨n, hZ.symm⟩
  have hlt : |X| < ((q * q' : ℕ) : ℤ) := by
    have e1 : (k : ℤ) * q' < q * q' :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hk) (by exact_mod_cast hq')
    have e2 : (k' : ℤ) * q < q' * q :=
      mul_lt_mul_of_pos_right (by exact_mod_cast hk') (by exact_mod_cast hq)
    have e3 : (0 : ℤ) ≤ k * q' := by positivity
    have e4 : (0 : ℤ) ≤ k' * q := by positivity
    rw [abs_lt, hX]
    push_cast
    constructor <;> linarith
  have hX0 : X = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  apply hne
  rw [div_eq_div_iff (by exact_mod_cast hq.ne') (by exact_mod_cast hq'.ne')]
  have : (k : ℤ) * q' = k' * q := by rw [hX] at hX0; linarith
  exact_mod_cast this

end B0101
