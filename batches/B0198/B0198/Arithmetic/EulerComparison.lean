module

public import B0198.Arithmetic.FiniteEulerFactors

@[expose] public section

namespace B0198.Arithmetic

open Finset NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

noncomputable def eulerRatio (χ : RayCharacter K) (p : PrimeIdeal K) : ℝ :=
  if χ.value p.asIdeal = 1 then 1 else
    (primeNorm p + ‖χ.value p.asIdeal‖) / (primeNorm p - 1)

theorem eulerRatio_pos (χ : RayCharacter K) (p : PrimeIdeal K) : 0 < eulerRatio χ p := by
  have hp := primeNorm_two_le p
  unfold eulerRatio
  split
  · exact one_pos
  exact div_pos (add_pos_of_pos_of_nonneg (primeNorm_pos p) (norm_nonneg _)) (by linarith)

theorem harmonicSum_erase_bound (χ : RayCharacter K) {s : Finset (PrimeIdeal K)}
    {p : PrimeIdeal K} (hp : p ∉ s) {B Y : ℝ} (hb : 0 < B)
    (h : ∀ X : ℝ, 0 ≤ X → X ≤ Y → ‖harmonicSum (primePart χ (insert p s)) X‖ ≤ B) :
    ∀ X : ℝ, 0 ≤ X → X ≤ Y → ‖harmonicSum (primePart χ s) X‖ ≤ B * eulerRatio χ p := by
  by_cases hv : χ.value p.asIdeal = 1
  · simpa [harmonicSum, primePart, prod_insert hp, hv, eulerRatio] using h
  let q := primeNorm p
  have hq : 2 ≤ q := primeNorm_two_le p
  have hq' : 0 < q := primeNorm_pos p
  let F := harmonicSum (primePart χ s)
  let G := harmonicSum (primePart χ (insert p s))
  have he (n : ℕ) (X : ℝ) (hx : 0 ≤ X) (hy : X ≤ Y) (hn : X < n) :
      ‖F X‖ ≤ B * eulerRatio χ p := by
    induction n generalizing X with
    | zero => simp at hn; exact False.elim (hn.not_ge hx)
    | succ n ih =>
      by_cases hl : X < 1
      · have ht : idealsUpTo K X = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun I hi => hl.not_ge ?_
          exact (one_le_idealNorm I).trans ((mem_idealsUpTo hx I).mp hi)
        simp only [F, harmonicSum, ht, sum_empty, norm_zero]
        exact (mul_pos hb (eulerRatio_pos χ p)).le
      have hd : 0 ≤ X / q := div_nonneg hx hq'.le
      have hu := (div_le_self hx (show 1 ≤ q by linarith)).trans hy
      have hw : X / q < n := by
        rw [Nat.cast_succ] at hn
        rw [div_lt_iff₀ hq']
        have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (by
          intro h0
          simp [h0] at hn
          exact hl hn))
        nlinarith
      have ha : F X = G X + (F (X / q) - χ.value p.asIdeal * G (X / q)) / (q : ℂ) :=
        sub_eq_iff_eq_add'.mp (harmonicSum_change_prime χ hp hx)
      rw [ha]
      refine (norm_add_le _ _).trans ((add_le_add (h X hx hy) le_rfl).trans ?_)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq']
      have hs := norm_sub_le (F (X / q)) (χ.value p.asIdeal * G (X / q))
      rw [norm_mul] at hs
      refine (add_le_add le_rfl (div_le_div_of_nonneg_right
        (hs.trans (add_le_add (ih _ hd hu hw) (mul_le_mul_of_nonneg_left
          (h _ hd hu) (norm_nonneg _)))) hq'.le)).trans_eq ?_
      rw [eulerRatio, ite_eq_right hv]
      change B + (B * ((q + _) / (q - 1)) + _ * B) / q = B * ((q + _) / (q - 1))
      have hq1 : 0 < q - 1 := by linarith
      field_simp
      ring
  intro X hx hy
  obtain ⟨n, hn⟩ := exists_nat_gt X
  exact he n X hx hy hn

theorem harmonicSum_euler_bound (χ : RayCharacter K) (s : Finset (PrimeIdeal K))
    {B Y : ℝ} (hb : 0 < B)
    (h : ∀ X : ℝ, 0 ≤ X → X ≤ Y → ‖harmonicSum (primePart χ s) X‖ ≤ B) :
    ∀ X : ℝ, 0 ≤ X → X ≤ Y →
      ‖harmonicSum (fun _ : IntegralIdeal K => 1) X‖ ≤ B * ∏ p ∈ s, eulerRatio χ p := by
  induction s using Finset.induction_on generalizing B with
  | empty => simpa [harmonicSum, primePart] using h
  | @insert p s hp ih =>
    rw [prod_insert hp, ← mul_assoc]
    exact ih (mul_pos hb (eulerRatio_pos χ p)) (harmonicSum_erase_bound χ hp hb h)

end B0198.Arithmetic
