module

public import B0206.Mixed.Kernel

@[expose] public section

namespace B0206.Mixed

open Finset

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

theorem two_rpow_mul_two_rpow (a b : ℝ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (Real.rpow_add two_pos a b).symm

theorem lp_le_mul_lp {ι : Type*} (s : Finset ι) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, x i ≤ c * y i) :
    (∑ i ∈ s, x i ^ r) ^ (1 / r) ≤ c * (∑ i ∈ s, y i ^ r) ^ (1 / r) := by
  have h1 : ∑ i ∈ s, x i ^ r ≤ c ^ r * ∑ i ∈ s, y i ^ r := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← Real.mul_rpow hc (hy i)]
    exact Real.rpow_le_rpow (hx i) (hxy i) hr.le
  have hys : 0 ≤ ∑ i ∈ s, y i ^ r := sum_nonneg fun i _ => Real.rpow_nonneg (hy i) _
  calc (∑ i ∈ s, x i ^ r) ^ (1 / r) ≤ (c ^ r * ∑ i ∈ s, y i ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (hx i) _) h1 (by positivity)
    _ = c * (∑ i ∈ s, y i ^ r) ^ (1 / r) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hc _) hys, ← Real.rpow_mul hc,
          mul_one_div_cancel hr.ne', Real.rpow_one]

theorem rpow_one_div_rpow {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) : (x ^ (1 / r)) ^ r = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hr, Real.rpow_one]

theorem rpow_rpow_one_div {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) : (x ^ r) ^ (1 / r) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hr, Real.rpow_one]

section Decomposition

variable {E : Type*} {A B : E → ℝ}

noncomputable def jTerm (A B : E → ℝ) (p : ℝ) (x : E) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * jFun A B ((2 : ℝ) ^ (j : ℝ)) x

theorem jFun_nonneg [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A) (x : E) (t : ℝ) :
    0 ≤ jFun A B t x :=
  (hA.nonneg x).trans (le_max_left _ _)

theorem jTerm_nonneg [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A) (p : ℝ) (x : E) (j : ℤ) :
    0 ≤ jTerm A B p x j :=
  mul_nonneg (two_rpow_pos _).le (jFun_nonneg hA x _)

theorem jTerm_zero [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A) (hB : IsNormFun B)
    (p : ℝ) (j : ℤ) :
    jTerm A B p 0 j = 0 := by
  simp [jTerm, jFun, normFun_zero hA, normFun_zero hB]

theorem jSum_eq (p : ℝ) (s : Finset ℤ) (f : ℤ → E) :
    jSum A B p s f = (∑ j ∈ s, jTerm A B p (f j) j ^ p) ^ (1 / p) := rfl

theorem B_le_jTerm (p : ℝ) (x : E) (j : ℤ) :
    B x ≤ (2 : ℝ) ^ (-(j : ℝ) / p) * jTerm A B p x j := by
  unfold jTerm jFun
  have h1 : (2 : ℝ) ^ (j : ℝ) * B x ≤ max (A x) ((2 : ℝ) ^ (j : ℝ) * B x) := le_max_right _ _
  have h2 : (2 : ℝ) ^ (-(j : ℝ) / p) *
      ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) * (2 : ℝ) ^ (j : ℝ)) = 1 := by
    rw [two_rpow_mul_two_rpow, two_rpow_mul_two_rpow, ← Real.rpow_zero 2]
    congr 1
    ring
  calc B x = (2 : ℝ) ^ (-(j : ℝ) / p) * ((2 : ℝ) ^ (-(j : ℝ) * (1 - 1 / p)) *
        ((2 : ℝ) ^ (j : ℝ) * B x)) := by rw [← mul_assoc _ _ (B x), ← mul_assoc, h2, one_mul]
    _ ≤ _ := by gcongr

theorem A_le_jTerm (p : ℝ) (x : E) (j : ℤ) :
    A x ≤ (2 : ℝ) ^ ((j : ℝ) * (1 - 1 / p)) * jTerm A B p x j := by
  unfold jTerm jFun
  rw [← mul_assoc, two_rpow_mul_two_rpow,
    show (j : ℝ) * (1 - 1 / p) + -(j : ℝ) * (1 - 1 / p) = 0 by ring, Real.rpow_zero, one_mul]
  exact le_max_left _ _

theorem jTerm_eq_two_rpow_mul (r p : ℝ) (x : E) (j : ℤ) :
    jTerm A B r x j = (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p)) * jTerm A B p x j := by
  unfold jTerm
  rw [← mul_assoc, two_rpow_mul_two_rpow]
  congr 2
  ring

theorem jSum_singleton [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A) {p : ℝ} (hp : p ≠ 0)
    (j : ℤ) (x : E) :
    jSum A B p {j} (fun _ => x) = jTerm A B p x j := by
  rw [jSum_eq, sum_singleton, rpow_rpow_one_div (jTerm_nonneg hA p x j) hp]

theorem kNorm_nonneg [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A) (hB : IsNormFun B)
    (p : ℝ) (f : E) :
    0 ≤ kNorm A B p f :=
  Real.rpow_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg
    (mul_nonneg (two_rpow_pos _).le (kFun_nonneg hA hB (two_rpow_pos _).le f)) _) _

theorem exists_common_decomposition [AddCommGroup E] [Module ℝ E] (hA : IsNormFun A)
    (hB : IsNormFun B) {p : ℝ} (hp : 0 < p)
    (hdec : ∀ x : E, ∃ (s : Finset ℤ) (f : ℤ → E), x = ∑ j ∈ s, f j ∧
      jSum A B p s f ≤ 3 * kNorm A B p x)
    {ι : Type*} [Fintype ι] (F : ι → E) :
    ∃ (S : Finset ℤ) (g : ι → ℤ → E), (∀ i, F i = ∑ j ∈ S, g i j) ∧
      ∀ i, (∑ j ∈ S, jTerm A B p (g i j) j ^ p) ^ (1 / p) ≤ 3 * kNorm A B p (F i) := by
  classical
  choose s f hf hle using fun i => hdec (F i)
  refine ⟨univ.biUnion s, fun i j => if j ∈ s i then f i j else 0, fun i => ?_, fun i => ?_⟩
  · rw [sum_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem s (mem_univ i))]
    exact hf i
  · have e : ∀ j, jTerm A B p (if j ∈ s i then f i j else 0) j ^ p =
        if j ∈ s i then jTerm A B p (f i j) j ^ p else 0 := by
      intro j
      split_ifs
      · rfl
      · rw [jTerm_zero hA hB, Real.zero_rpow hp.ne']
    rw [sum_congr rfl fun j _ => e j, sum_ite_mem,
      inter_eq_right.2 (subset_biUnion_of_mem s (mem_univ i))]
    exact hle i

end Decomposition

theorem kappa_pos {r : ℝ} (hr : 1 < r) : 0 < kappa r := by
  unfold kappa
  have hr0 : 0 < r := by linarith
  have h1 : (2 : ℝ) ^ (-1 / r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hr0)
  have h2 : 1 < (2 : ℝ) ^ (1 - 1 / r) := by
    have : 1 / r < 1 := (div_lt_one hr0).2 hr
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have h3 : 0 < (1 - (2 : ℝ) ^ (-1 / r))⁻¹ := inv_pos.2 (by linarith)
  have h4 : 0 < ((2 : ℝ) ^ (1 - 1 / r) - 1)⁻¹ := inv_pos.2 (by linarith)
  linarith

theorem geometric_kernel_sum {ρ X C : ℝ} (hX : 1 < X) (hρ : ρ = X⁻¹) :
    C * ρ * (1 - ρ)⁻¹ = C / (X - 1) := by
  subst hρ
  have hX0 : X ≠ 0 := by positivity
  have hX1 : X - 1 ≠ 0 := by linarith
  have hX2 : 1 - X⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one]
    linarith
  field_simp

section Upper

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → ℝ}

theorem kNorm_tensor_le {r p c : ℝ} (hr : 1 < r) (hrp : r < p) (hc : 0 ≤ c)
    (hA : IsNormFun A) (hB : IsNormFun B) {n : ℕ} {An Bn : (Fin n → E) → ℝ}
    (hAn : IsNormFun An) (hBn : IsNormFun Bn)
    (hBle : ∀ F, Bn F ≤ (∑ i, B (F i) ^ r) ^ (1 / r))
    {V₁ : E → ℝ} {Vn : (Fin n → E) → ℝ} (hV₁0 : ∀ f, 0 ≤ V₁ f)
    (hV₁ : ∀ f, V₁ f ≤ 4 * kNorm A B r f)
    (hK : ∀ F t, 0 < t → kFun An Bn t F ≤ c * t ^ (1 - 1 / r) * Vn F)
    (hVn : ∀ F, Vn F ≤ (∑ i, V₁ (F i) ^ r) ^ (1 / r))
    (hJ : ∀ (s : Finset ℤ) (f : ℤ → E), kNorm A B r (∑ j ∈ s, f j) ≤ kappa r * jSum A B r s f)
    (hdec : ∀ x : E, ∃ (s : Finset ℤ) (f : ℤ → E), x = ∑ j ∈ s, f j ∧
      jSum A B p s f ≤ 3 * kNorm A B p x)
    (F : Fin n → E) :
    kNorm An Bn p F ≤ 3 * ((1 - (2 : ℝ) ^ (-1 / p))⁻¹ +
      4 * c * kappa r / ((2 : ℝ) ^ (1 / r - 1 / p) - 1)) *
        (∑ i, kNorm A B p (F i) ^ r) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hδ : 0 < 1 / r - 1 / p := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hr0 hrp
  have hκr := (kappa_pos hr).le
  obtain ⟨S, g, hFg, hg⟩ := exists_common_decomposition hA hB hp0 hdec F
  set α : Fin n → ℤ → ℝ := fun i j => jTerm A B p (g i j) j with hα
  have hα0 : ∀ i j, 0 ≤ α i j := fun i j => jTerm_nonneg hA p _ j
  set u : ℤ → ℝ := fun j => (∑ i, α i j ^ r) ^ (1 / r) with hu
  have hu0 : ∀ j, 0 ≤ u j := fun j =>
    Real.rpow_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hα0 i j) _) _
  set Fj : ℤ → Fin n → E := fun j i => g i j with hFj
  have hFsum : F = ∑ j ∈ S, Fj j := by
    funext i
    rw [hFg i, Finset.sum_apply]
  have hb1 : ∀ l j : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) ≤ (2 : ℝ) ^ (-(1 / p) * ((j : ℝ) - l)) * u j := by
    intro l j
    have h1 := kFun_le_right hAn hBn (two_rpow_pos (l : ℝ)).le (Fj j)
    have h3 : (∑ i, B (Fj j i) ^ r) ^ (1 / r) ≤ (2 : ℝ) ^ (-(j : ℝ) / p) * u j :=
      lp_le_mul_lp univ hr0 (two_rpow_pos _).le (fun i => hB.nonneg _) (fun i => hα0 i j)
        (fun i => B_le_jTerm p (g i j) j)
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j)
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
          ((2 : ℝ) ^ (l : ℝ) * ((2 : ℝ) ^ (-(j : ℝ) / p) * u j)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left ((hBle _).trans h3) (two_rpow_pos _).le)
      _ = (2 : ℝ) ^ (-(1 / p) * ((j : ℝ) - l)) * u j := by
          rw [← mul_assoc, ← mul_assoc, two_rpow_mul_two_rpow, two_rpow_mul_two_rpow]
          congr 2
          ring
  have hb2 : ∀ l j : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) ≤
        4 * c * kappa r * (2 : ℝ) ^ ((1 / r - 1 / p) * ((j : ℝ) - l)) * u j := by
    intro l j
    have h1 := hK (Fj j) _ (two_rpow_pos (l : ℝ))
    have h3 : ∀ i, V₁ (Fj j i) ≤ (4 * kappa r * (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p))) * α i j := by
      intro i
      have h := hJ {j} (fun _ => g i j)
      rw [sum_singleton, jSum_singleton hA hr0.ne', jTerm_eq_two_rpow_mul r p] at h
      calc V₁ (Fj j i) ≤ 4 * kNorm A B r (g i j) := hV₁ _
        _ ≤ 4 * (kappa r * ((2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p)) * α i j)) := by gcongr
        _ = _ := by ring
    have h4 : (∑ i, V₁ (Fj j i) ^ r) ^ (1 / r) ≤
        (4 * kappa r * (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p))) * u j :=
      lp_le_mul_lp univ hr0 (by positivity) (fun i => hV₁0 _) (fun i => hα0 i j) h3
    have h5 : ((2 : ℝ) ^ (l : ℝ)) ^ (1 - 1 / r) = (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / r)) := by
      rw [← Real.rpow_mul (by norm_num)]
    have e : (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / r)) *
        (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p)) = (2 : ℝ) ^ ((1 / r - 1 / p) * ((j : ℝ) - l)) := by
      rw [two_rpow_mul_two_rpow, two_rpow_mul_two_rpow]
      congr 1
      ring
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j)
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * (c * ((2 : ℝ) ^ (l : ℝ)) ^ (1 - 1 / r) *
          ((4 * kappa r * (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p))) * u j)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left ((hVn _).trans h4) (by positivity))
      _ = 4 * c * kappa r * ((2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
          (2 : ℝ) ^ ((l : ℝ) * (1 - 1 / r)) * (2 : ℝ) ^ ((j : ℝ) * (1 / r - 1 / p))) * u j := by
          rw [h5]
          ring
      _ = _ := by rw [e]
  set ρ₁ : ℝ := (2 : ℝ) ^ (-(1 / p)) with hρ₁
  set ρ₂ : ℝ := (2 : ℝ) ^ (-(1 / r - 1 / p)) with hρ₂
  set C : ℝ := 4 * c * kappa r with hC
  have hC0 : 0 ≤ C := by positivity
  have hρ₁0 : 0 ≤ ρ₁ := (two_rpow_pos _).le
  have hρ₂0 : 0 ≤ ρ₂ := (two_rpow_pos _).le
  have hρ₁1 : ρ₁ < 1 := two_rpow_neg_lt_one (by positivity)
  have hρ₂1 : ρ₂ < 1 := two_rpow_neg_lt_one hδ
  set k : ℤ → ℝ := fun m => (if 0 ≤ m then ρ₁ ^ (m - 0).toNat else 0) +
    (if m ≤ -1 then C * ρ₂ * ρ₂ ^ (-1 - m).toNat else 0) with hk
  have hk0 : ∀ m, 0 ≤ k m := fun m => add_nonneg (by split_ifs <;> positivity)
    (by split_ifs <;> positivity)
  have hks : HasSum k ((1 - ρ₁)⁻¹ + C * ρ₂ * (1 - ρ₂)⁻¹) := by
    refine (hasSum_geom_right hρ₁0 hρ₁1 0).add ?_
    convert (hasSum_geom_left hρ₂0 hρ₂1 (-1)).mul_left (C * ρ₂) using 1
    funext m
    split_ifs <;> simp
  have hpt : ∀ l j : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) ≤ k (j - l) * u j := by
    intro l j
    by_cases h : 0 ≤ j - l
    · have hn : ¬ (j - l ≤ -1) := by omega
      have hk1 : k (j - l) = ρ₁ ^ (j - l).toNat := by
        simp only [hk, ite_eq_left h, ite_eq_right hn, add_zero, sub_zero]
      have e : ρ₁ ^ (j - l).toNat = (2 : ℝ) ^ (-(1 / p) * ((j : ℝ) - l)) := by
        have := two_rpow_int_toNat (q := 1 / p) (m := j - l) (a := 0) h
        rw [sub_zero] at this
        rw [hρ₁, this]
        congr 1
        push_cast
        ring
      rw [hk1, e]
      exact hb1 l j
    · have h' : j - l ≤ -1 := by omega
      have hk2 : k (j - l) = C * ρ₂ * ρ₂ ^ (-1 - (j - l)).toNat := by
        simp only [hk, ite_eq_right h, ite_eq_left h', zero_add]
      have e : C * ρ₂ * ρ₂ ^ (-1 - (j - l)).toNat =
          C * (2 : ℝ) ^ ((1 / r - 1 / p) * ((j : ℝ) - l)) := by
        have := two_rpow_int_toNat (q := 1 / r - 1 / p) (m := -1) (a := j - l) h'
        rw [hρ₂, mul_assoc, this, two_rpow_mul_two_rpow]
        congr 2
        push_cast
        ring
      rw [hk2, e]
      exact hb2 l j
  have hsum : ∀ l : ℤ, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) F ≤ ∑ j ∈ S, k (j - l) * u j := by
    intro l
    rw [hFsum]
    calc (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) * kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (∑ j ∈ S, Fj j)
        ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
          ∑ j ∈ S, kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) := by
          gcongr
          exact kFun_sum_le hAn hBn (two_rpow_pos _).le S Fj
      _ = ∑ j ∈ S, (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
          kFun An Bn ((2 : ℝ) ^ (l : ℝ)) (Fj j) := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun j _ => hpt l j
  have hF0 : ∀ l : ℤ, 0 ≤ (2 : ℝ) ^ (-(l : ℝ) * (1 - 1 / p)) *
      kFun An Bn ((2 : ℝ) ^ (l : ℝ)) F :=
    fun l => mul_nonneg (two_rpow_pos _).le (kFun_nonneg hAn hBn (two_rpow_pos _).le F)
  obtain ⟨-, hyoung⟩ := lp_norm_young hk0 hks hp1 S hu0 hF0 hsum
  have hW0 : ∀ i, 0 ≤ kNorm A B p (F i) := fun i => kNorm_nonneg hA hB p (F i)
  have hmink : (∑ j ∈ S, u j ^ p) ^ (1 / p) ≤ 3 * (∑ i, kNorm A B p (F i) ^ r) ^ (1 / r) := by
    set q : ℝ := p / r with hq
    have hq1 : 1 ≤ q := (one_le_div hr0).2 hrp.le
    have hm := lp_sum_le_sum_lp univ hq1 S (fun i j => α i j ^ r)
      (fun i j => Real.rpow_nonneg (hα0 i j) _)
    have e1 : ∀ j, u j ^ p = (∑ i, α i j ^ r) ^ q := fun j => by
      rw [hu, ← Real.rpow_mul (sum_nonneg fun i _ => Real.rpow_nonneg (hα0 i j) _)]
      congr 1
      rw [hq]
      ring
    have e2 : ∀ i j, (α i j ^ r) ^ q = α i j ^ p := fun i j => by
      rw [← Real.rpow_mul (hα0 i j)]
      congr 1
      rw [hq]
      field_simp
    have hm' : (∑ j ∈ S, u j ^ p) ^ (1 / q) ≤ ∑ i, (∑ j ∈ S, α i j ^ p) ^ (1 / q) := by
      rw [sum_congr rfl fun j _ => e1 j]
      refine hm.trans_eq (sum_congr rfl fun i _ => ?_)
      rw [sum_congr rfl fun j _ => e2 i j]
    have e3 : ∀ i, (∑ j ∈ S, α i j ^ p) ^ (1 / q) ≤ (3 * kNorm A B p (F i)) ^ r := by
      intro i
      have hs0 : 0 ≤ ∑ j ∈ S, α i j ^ p := sum_nonneg fun j _ => Real.rpow_nonneg (hα0 i j) _
      calc (∑ j ∈ S, α i j ^ p) ^ (1 / q) = ((∑ j ∈ S, α i j ^ p) ^ (1 / p)) ^ r := by
            rw [← Real.rpow_mul hs0]
            congr 1
            rw [hq]
            field_simp
        _ ≤ (3 * kNorm A B p (F i)) ^ r :=
            Real.rpow_le_rpow (Real.rpow_nonneg hs0 _) (hg i) hr0.le
    have hus : 0 ≤ ∑ j ∈ S, u j ^ p := sum_nonneg fun j _ => Real.rpow_nonneg (hu0 j) _
    calc (∑ j ∈ S, u j ^ p) ^ (1 / p) = ((∑ j ∈ S, u j ^ p) ^ (1 / q)) ^ (1 / r) := by
          rw [← Real.rpow_mul hus]
          congr 1
          rw [hq]
          field_simp
      _ ≤ (∑ i, (3 * kNorm A B p (F i)) ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hus _) (hm'.trans (sum_le_sum fun i _ => e3 i))
            (by positivity)
      _ ≤ 3 * (∑ i, kNorm A B p (F i) ^ r) ^ (1 / r) :=
          lp_le_mul_lp univ hr0 (by norm_num) (fun i => by have := hW0 i; positivity) hW0
            (fun i => le_rfl)
  have hconst : (1 - ρ₁)⁻¹ + C * ρ₂ * (1 - ρ₂)⁻¹ =
      (1 - (2 : ℝ) ^ (-1 / p))⁻¹ + 4 * c * kappa r / ((2 : ℝ) ^ (1 / r - 1 / p) - 1) := by
    rw [hρ₁, neg_div, geometric_kernel_sum (Real.one_lt_rpow (by norm_num) hδ)
      (Real.rpow_neg (by norm_num) _)]
  have hκ0 : 0 ≤ (1 - ρ₁)⁻¹ + C * ρ₂ * (1 - ρ₂)⁻¹ := by
    have := inv_pos.2 (sub_pos.2 hρ₁1)
    have := inv_pos.2 (sub_pos.2 hρ₂1)
    positivity
  calc kNorm An Bn p F ≤ ((1 - ρ₁)⁻¹ + C * ρ₂ * (1 - ρ₂)⁻¹) * (∑ j ∈ S, u j ^ p) ^ (1 / p) :=
        hyoung
    _ ≤ ((1 - ρ₁)⁻¹ + C * ρ₂ * (1 - ρ₂)⁻¹) *
        (3 * (∑ i, kNorm A B p (F i) ^ r) ^ (1 / r)) := mul_le_mul_of_nonneg_left hmink hκ0
    _ = _ := by rw [hconst]; ring

end Upper

end B0206.Mixed
