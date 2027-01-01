module

public import B0199.Statements.Realizations
public import B0199.Cohomology.Maps
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField Matrix

theorem sum_range_eq_add_last {M : Type} [AddCommMonoid M] (n : ℕ) (hn : 0 < n) (f : ℕ → M) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range (n - 1), f i + f (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Finset.sum_range_succ]

theorem sum_range_eq_first_add {M : Type} [AddCommMonoid M] (n : ℕ) (hn : 0 < n) (f : ℕ → M) :
    ∑ i ∈ Finset.range n, f i = f 0 + ∑ i ∈ Finset.range (n - 1), f (i + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [Finset.sum_range_succ', add_comm]

variable (p : ℕ) [Fact p.Prime]

theorem sub_one_pos : 0 < p - 1 := by
  have := (Fact.out : p.Prime).one_lt
  omega

theorem companionP_sum_pow {R : Type} [Ring R] [Algebra ℚ_[p] R] (Y : R)
    (hY : ∑ i ∈ Finset.range p, Y ^ i = 0) (a : Fin (p - 1)) :
    ∑ j : Fin (p - 1), companionP p j a • Y ^ (j : ℕ) = Y ^ ((a : ℕ) + 1) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hsplit : ∀ j : Fin (p - 1), companionP p j a • Y ^ (j : ℕ) =
      (if (j : ℕ) = (a : ℕ) + 1 then Y ^ (j : ℕ) else 0) -
        (if (a : ℕ) = p - 2 then Y ^ (j : ℕ) else 0) := by
    intro j
    simp only [companionP, sub_smul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_sub_distrib]
  by_cases ha : (a : ℕ) = p - 2
  · have h1 : ∑ j : Fin (p - 1), (if (j : ℕ) = (a : ℕ) + 1 then Y ^ (j : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have : ¬ ((j : ℕ) = (a : ℕ) + 1) := by omega
        simp only [this, ↓reduceIte]
    have h2 : ∑ j : Fin (p - 1), (if (a : ℕ) = p - 2 then Y ^ (j : ℕ) else 0) =
        ∑ j ∈ Finset.range (p - 1), Y ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => by simp only [ha, ↓reduceIte]
    rw [h1, h2, zero_sub, ha, show p - 2 + 1 = p - 1 by omega]
    have hs := hY
    rw [sum_range_eq_add_last p (by omega)] at hs
    exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans hs)
  · have h2 : ∀ j : Fin (p - 1), (if (a : ℕ) = p - 2 then Y ^ (j : ℕ) else 0) = 0 :=
      fun j => by simp only [ha, ↓reduceIte]
    simp only [h2, Finset.sum_const_zero, sub_zero]
    have hlt : (a : ℕ) + 1 < p - 1 := by omega
    rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, hlt⟩]
    · simp
    · intro j _ hj
      have : ¬ ((j : ℕ) = (a : ℕ) + 1) := fun h => hj (Fin.ext h)
      simp only [this, ↓reduceIte]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem companionP_col_lt (a : Fin (p - 1)) (ha : (a : ℕ) + 1 < p - 1) :
    (companionP p).col a = Pi.single ⟨(a : ℕ) + 1, ha⟩ 1 := by
  funext k
  have ha' : ¬ ((a : ℕ) = p - 2) := by omega
  simp only [col_apply, companionP, ha', ↓reduceIte, sub_zero]
  by_cases hk : (k : ℕ) = (a : ℕ) + 1
  · rw [show k = ⟨(a : ℕ) + 1, ha⟩ from Fin.ext hk, Pi.single_eq_same]
    simp
  · rw [Pi.single_eq_of_ne (fun h => hk (by rw [h]))]
    simp [hk]

theorem companionP_col_last (a : Fin (p - 1)) (ha : (a : ℕ) = p - 2) :
    (companionP p).col a = -1 := by
  funext k
  have hk : ¬ ((k : ℕ) = p - 2 + 1) := by omega
  simp [col_apply, companionP, ha, hk]

theorem companionP_pow_mulVec (a : ℕ) (ha : a < p - 1) :
    (companionP p ^ a) *ᵥ Pi.single ⟨0, sub_one_pos p⟩ 1 = Pi.single ⟨a, ha⟩ 1 := by
  induction a with
  | zero => rw [pow_zero, one_mulVec]
  | succ a ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega), mulVec_single_one,
      companionP_col_lt p ⟨a, by omega⟩ ha]

theorem companionP_sum_pow_eq_zero :
    ∑ i ∈ Finset.range p, companionP p ^ i = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  set M := ∑ i ∈ Finset.range p, companionP p ^ i with hM
  have hlast : (companionP p ^ (p - 1)) *ᵥ Pi.single ⟨0, sub_one_pos p⟩ 1 = -1 := by
    have h1 : companionP p ^ (p - 1) = companionP p * companionP p ^ (p - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, ← mulVec_mulVec, companionP_pow_mulVec p (p - 2) (by omega),
      mulVec_single_one, companionP_col_last p _ rfl]
  have hfirst : ∑ i ∈ Finset.range (p - 1),
      (companionP p ^ i) *ᵥ Pi.single ⟨0, sub_one_pos p⟩ 1 = 1 := by
    rw [Finset.sum_range (fun i => (companionP p ^ i) *ᵥ Pi.single ⟨0, sub_one_pos p⟩ 1)]
    refine (Finset.sum_congr rfl fun (j : Fin (p - 1)) _ =>
      companionP_pow_mulVec p j j.2).trans ?_
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h0 : M *ᵥ Pi.single ⟨0, sub_one_pos p⟩ 1 = 0 := by
    rw [hM, sum_mulVec, sum_range_eq_add_last p (by omega) (fun i => (companionP p ^ i) *ᵥ
      Pi.single ⟨0, sub_one_pos p⟩ 1), hfirst, hlast, add_neg_cancel]
  have hcomm : ∀ a : ℕ, M * companionP p ^ a = companionP p ^ a * M := by
    intro a
    rw [hM, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← pow_add, ← pow_add, add_comm]
  ext k a
  have : M k a = (M *ᵥ Pi.single a 1) k := by rw [mulVec_single_one, col_apply]
  rw [this, ← companionP_pow_mulVec p a a.2, mulVec_mulVec, hcomm, ← mulVec_mulVec, h0,
    mulVec_zero]
  rfl

theorem companionP_pow_prime : companionP p ^ p = 1 := by
  have h := geom_sum_mul (companionP p) p
  rw [companionP_sum_pow_eq_zero, zero_mul] at h
  exact (sub_eq_zero.mp h.symm)

theorem companionP_pow_mul (n : ℕ) : companionP p ^ (p * n) = 1 := by
  rw [pow_mul, companionP_pow_prime, one_pow]

theorem companionP_inv_sum_pow_eq_zero :
    ∑ i ∈ Finset.range p, (companionP p ^ (p - 1)) ^ i = 0 := by
  have hp := (Fact.out : p.Prime).one_lt
  have key : ∀ n i : ℕ, i < n - 1 → (n - 1) * (i + 1) = n * i + (n - 1 - i) := by
    intro n i hi
    obtain ⟨k, hk⟩ : ∃ k, n = i + 2 + k := ⟨n - i - 2, by omega⟩
    subst hk
    rw [show i + 2 + k - 1 - i = 1 + k by omega, show i + 2 + k - 1 = i + 1 + k by omega]
    ring
  have hterm : ∀ i ∈ Finset.range (p - 1), (companionP p ^ (p - 1)) ^ (i + 1) =
      companionP p ^ (p - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← pow_mul, key p i hi, pow_add, companionP_pow_mul, one_mul]
  rw [sum_range_eq_first_add p (by omega), Finset.sum_congr rfl hterm, pow_zero]
  have hrefl := Finset.sum_range_reflect (fun i => companionP p ^ (i + 1)) (p - 1)
  rw [show ∑ i ∈ Finset.range (p - 1), companionP p ^ (p - 1 - i) =
    ∑ i ∈ Finset.range (p - 1), companionP p ^ (p - 1 - 1 - i + 1) from
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        congr 1
        omega, hrefl, ← pow_zero (companionP p),
    ← sum_range_eq_first_add p (by omega) (fun i => companionP p ^ i)]
  exact companionP_sum_pow_eq_zero p

end B0199.Cyclic
