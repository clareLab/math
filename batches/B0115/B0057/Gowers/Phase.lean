module

public import B0057.Gowers.CauchySchwarz
public import B0057.Circle.Distance
public import B0057.Cube.Mobius

@[expose] public section

namespace B0057

open Finset Statements
open scoped BigOperators ComplexConjugate

theorem conjPow_toCircle (n : ℕ) (θ : UnitAddCircle) :
    conjPow n (AddCircle.toCircle θ : ℂ) = AddCircle.toCircle (((-1 : ℤ) ^ n) • θ) := by
  induction n with
  | zero => simp [conjPow_zero]
  | succ n ih =>
    rw [conjPow_succ, ih, ← coe_toCircle_neg, pow_succ, mul_neg_one, neg_smul]

theorem coe_toCircle_sum {ι : Type*} (s : Finset ι) (θ : ι → UnitAddCircle) :
    (AddCircle.toCircle (∑ i ∈ s, θ i) : ℂ) = ∏ i ∈ s, (AddCircle.toCircle (θ i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, coe_toCircle_add, ih]

theorem sum_bool_cube_eq {A : Type*} [AddCommGroup A] {s : ℕ} (F : Finset (Fin s) → A) :
    ∑ ω : Fin s → Bool, F (univ.filter fun i => ω i) = ∑ S : Finset (Fin s), F S := by
  refine Fintype.sum_bijective (fun ω => univ.filter fun i => ω i) ⟨fun ω ω' h => ?_,
    fun S => ⟨fun i => decide (i ∈ S), by ext i; simp⟩⟩ _ _ fun _ => rfl
  funext i
  have := congrArg (fun T => i ∈ T) h
  simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
  cases hω : ω i <;> cases hω' : ω' i <;> simp_all

theorem sum_cube_neg_one_pow_eq_zero {G : Type*} [AddCommGroup G] {s : ℕ}
    (P : G → UnitAddCircle) (hP : IsNonclassicalPoly s P) (h : Fin (s + 1) → G) (x : G) :
    ∑ ω : Fin (s + 1) → Bool, ((-1 : ℤ) ^ #{i | ω i}) • P (x + cubeSum ω h) = 0 := by
  have e : ∀ ω : Fin (s + 1) → Bool, cubeSum ω h = ∑ i ∈ univ.filter (fun i => ω i), h i := by
    intro ω
    rw [cubeSum, sum_filter]
  simp only [e]
  rw [sum_bool_cube_eq (fun S => ((-1 : ℤ) ^ S.card) • P (x + ∑ i ∈ S, h i))]
  have hc := hP h x
  rw [cubeDiff] at hc
  have : ∑ S : Finset (Fin (s + 1)), ((-1 : ℤ) ^ S.card) • P (x + ∑ i ∈ S, h i) =
      ((-1 : ℤ) ^ (s + 1)) • ∑ S : Finset (Fin (s + 1)),
        ((-1 : ℤ) ^ (s + 1 - S.card)) • P (x + ∑ i ∈ S, h i) := by
    rw [smul_sum]
    refine sum_congr rfl fun S _ => ?_
    have hS : S.card ≤ s + 1 := by simpa using card_le_univ S
    rw [smul_smul, neg_one_pow_sub hS, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  rw [this, hc, smul_zero]

theorem gowersAvg_mul_conj_toCircle {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (f : G → ℂ) (P : G → UnitAddCircle) (hP : IsNonclassicalPoly s P) :
    gowersAvg (s + 1) (fun x => f x * conj (AddCircle.toCircle (P x) : ℂ)) =
      gowersAvg (s + 1) f := by
  simp only [gowersAvg, gowersInner]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => ?_
  simp only [cubeProduct, conjPow_mul, prod_mul_distrib]
  have h1 : ∏ ω : Fin (s + 1) → Bool,
      conjPow #{i | ω i} (conj (AddCircle.toCircle (P (x + cubeSum ω h)) : ℂ)) = 1 := by
    simp only [← coe_toCircle_neg, conjPow_toCircle]
    rw [← coe_toCircle_sum]
    have := sum_cube_neg_one_pow_eq_zero P hP h x
    have e : ∑ ω : Fin (s + 1) → Bool, ((-1 : ℤ) ^ #{i | ω i}) • -P (x + cubeSum ω h) =
        -∑ ω : Fin (s + 1) → Bool, ((-1 : ℤ) ^ #{i | ω i}) • P (x + cubeSum ω h) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun ω _ => smul_neg _ _
    rw [e, this, neg_zero, coe_toCircle_zero]
  rw [h1, mul_one]

theorem norm_expect_mul_conj_le_gowersNorm {G : Type*} [AddCommGroup G] [Fintype G] {s : ℕ}
    (f : G → ℂ) (P : G → UnitAddCircle) (hP : IsNonclassicalPoly s P) :
    ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ ≤ gowersNorm (s + 1) f := by
  set g : G → ℂ := fun x => f x * conj (AddCircle.toCircle (P x) : ℂ) with hg
  let F : (Fin (s + 1) → Bool) → G → ℂ := fun ω => if ω = fun _ => false then g else fun _ => 1
  have hF : ∀ ω, ω ≠ (fun _ => false) → ∀ x, ‖F ω x‖ ≤ 1 := by
    intro ω hω x
    simp [F, hω]
  have hin : gowersInner (s + 1) F = 𝔼 x, g x := by
    simp only [gowersInner, cubeProduct]
    refine Finset.expect_congr rfl fun x _ => ?_
    have : ∀ h : Fin (s + 1) → G, ∏ ω, conjPow #{i | ω i} (F ω (x + cubeSum ω h)) = g x := by
      intro h
      rw [prod_eq_single (fun _ => false)]
      · simp [F, cubeSum, conjPow_zero]
      · intro ω _ hω
        simp [F, hω, conjPow]
      · intro h'
        exact absurd (mem_univ _) h'
    simp only [this, Fintype.expect_const]
  have key := norm_gowersInner_pow_le s (fun _ => false) F hF
  rw [hin] at key
  have hFω : F (fun _ => false) = g := by simp [F]
  rw [hFω, hg, gowersAvg_mul_conj_toCircle f P hP] at key
  rw [gowersNorm_eq]
  have hn : (2 : ℝ) ^ (s + 1) = ((2 ^ (s + 1) : ℕ) : ℝ) := by push_cast; rfl
  rw [hn]
  have h0 : 0 ≤ ‖𝔼 x, g x‖ := norm_nonneg _
  calc ‖𝔼 x, g x‖ = (‖𝔼 x, g x‖ ^ 2 ^ (s + 1)) ^ (((2 ^ (s + 1) : ℕ) : ℝ)⁻¹) := by
        rw [Real.pow_rpow_inv_natCast h0 (by positivity)]
    _ ≤ ‖gowersAvg (s + 1) f‖ ^ (((2 ^ (s + 1) : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) key (by positivity)

end B0057
