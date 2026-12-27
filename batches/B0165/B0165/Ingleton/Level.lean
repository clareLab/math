module

public import B0165.Ingleton.Restriction
public import B0165.Ingleton.Gap
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S T : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T]
variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} {A : Ω → S}
  {B : Ω → T}

def integerCuts (k : ℕ) : Finset ℝ := (Icc (-(50 * k : ℤ)) (50 * k)).image (fun z : ℤ => (z : ℝ))

omit [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T] in
theorem card_integerCuts_le {k : ℕ} (hk : 1 ≤ k) : (integerCuts k).card ≤ 2 ^ (32 * k) := by
  have h1 : (integerCuts k).card ≤ 100 * k + 1 := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [Int.card_Icc, show 50 * (k : ℤ) + 1 - -(50 * k) = ((100 * k + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 7) ≤ 2 ^ (32 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (k + 7) = 2 ^ k * 128 := by rw [pow_add]; norm_num
  omega

omit [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T] in
theorem exists_integer_cut {k : ℕ} {u aX aY j Rr : ℝ} (hu : 1 ≤ u) (hku : 5 / 2 * u ≤ k)
    (hR : Rr < 16 * k) (haX : -u ≤ aX) (haY : -u ≤ aY) (hj : -u ≤ j)
    (hlev : Rr - k + 6 * u ≤ (aX + aY) / 2 - j) :
    ∃ r ∈ integerCuts k, 2 * (Rr - k + 5 * u) - aY - 2 * u ≤ r ∧ r ≤ aX + 2 * u := by
  set z := max (2 * (Rr - k + 5 * u) - aY - 2 * u) (-(50 * k : ℝ)) with hz
  have hz1 : 2 * (Rr - k + 5 * u) - aY - 2 * u ≤ z := le_max_left _ _
  have hz2 : -(50 * k : ℝ) ≤ z := le_max_right _ _
  have hz3 : z ≤ aX + 2 * u - 1 := max_le (by linarith) (by linarith)
  have hz4 : z ≤ 34 * k := max_le (by linarith) (by linarith)
  have c1 := Int.le_ceil z
  have c2 := Int.ceil_lt_add_one z
  refine ⟨(⌈z⌉ : ℝ), mem_image.2 ⟨⌈z⌉, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩, by linarith, by linarith⟩
  · have : ((-(50 * k : ℤ) : ℤ) : ℝ) ≤ (⌈z⌉ : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌈z⌉ : ℤ) : ℝ) ≤ ((50 * k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem sum_filter_le_add {P Q₁ Q₂ : Ω → Prop} [DecidablePred P] [DecidablePred Q₁]
    [DecidablePred Q₂] (hμ : ∀ ω, 0 ≤ μ ω)
    (h : ∀ ω, P ω → Q₁ ω ∨ Q₂ ω) :
    ∑ ω ∈ univ.filter P, μ ω ≤ ∑ ω ∈ univ.filter Q₁, μ ω + ∑ ω ∈ univ.filter Q₂, μ ω := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hμ ω
  by_cases hP : P ω
  · rcases h ω hP with h1 | h2
    · rw [ite_eq_left hP, ite_eq_left h1]
      split_ifs <;> linarith
    · rw [ite_eq_left hP, ite_eq_left h2]
      split_ifs <;> linarith
  · rw [ite_eq_right hP]
    split_ifs <;> linarith

theorem sum_filter_le_add_four {P Q₁ Q₂ Q₃ Q₄ : Ω → Prop} [DecidablePred P] [DecidablePred Q₁]
    [DecidablePred Q₂] [DecidablePred Q₃] [DecidablePred Q₄] (hμ : ∀ ω, 0 ≤ μ ω)
    (h : ∀ ω, P ω → Q₁ ω ∨ Q₂ ω ∨ Q₃ ω ∨ Q₄ ω) :
    ∑ ω ∈ univ.filter P, μ ω ≤ ∑ ω ∈ univ.filter Q₁, μ ω + (∑ ω ∈ univ.filter Q₂, μ ω +
      (∑ ω ∈ univ.filter Q₃, μ ω + ∑ ω ∈ univ.filter Q₄, μ ω)) := by
  rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have := hμ ω
  by_cases hP : P ω
  · rw [ite_eq_left hP]
    have h' := h ω hP
    split_ifs <;> first | linarith | (exfalso; tauto)
  · rw [ite_eq_right hP]
    split_ifs <;> linarith

theorem one_div_two_pow_le (k : ℕ) : 1 / (2 : ℝ) ^ (32 * k) ≤ exp (-(16 * k : ℝ)) := by
  have h1 : exp (1 / 2 : ℝ) < 2 := by
    have e : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have := Real.exp_one_lt_d9
    nlinarith [exp_pos (1 / 2 : ℝ)]
  have h2 : exp (16 * k : ℝ) ≤ (2 : ℝ) ^ (32 * k) := by
    rw [show (16 * k : ℝ) = ((32 * k : ℕ) : ℝ) * (1 / 2) by push_cast; ring, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le h1.le _
  rw [exp_neg, one_div]
  exact inv_anti₀ (exp_pos _) h2

theorem sum_mul_classMass_le (hμ : IsLaw μ) (k : ℕ) (C : Finset ℝ) (n : ℕ) {c : ℝ}
    (hC : ∑ ι ∈ univ.filter (fun ι : T × L × Fin (8 * k + 1) =>
      intervalIndex C (kernelValue μ B X k ι.2.1 ι.1 ι.2.2) = 2 * n),
      law μ (fun ω => (B ω, X ω)) (ι.1, ι.2.1) / (8 * k + 1) ≤ c) :
    ∑ ω, μ ω * classMass μ B X k C id n (X ω) ≤ c := by
  refine le_trans (le_of_eq ?_) hC
  rw [sum_mul_comp_univ hμ.1 X, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  unfold classMass
  simp only [Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_div_assoc', law_mul_condProb hμ.1 B X β x, id_eq]
  split_ifs <;> ring1

omit [Fintype S] in
theorem sum_fail_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) {k : ℕ} (hk3 : 3 ≤ k) (hR : 16 * k ≤ log √((d₁ : ℝ) * d₂) - log lam)
    (C : Finset ℝ) (hCq : ∀ n, ∑ ω, μ ω * classMass μ B X k C id n (X ω) ≤ exp (-(16 * k : ℝ)))
    (q : ℝ) (hq : q = 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u)) :
    ∑ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ IsAdmissible μ A B X u k (A ω) (B ω) (X ω) ∧
      exp (-k) ≤ sectionMass μ A B X u (A ω) (B ω) (X ω) ∧
      IsAdmissible μ A B Y u k (A ω) (B ω) (Y ω) ∧
      exp (-k) ≤ sectionMass μ A B Y u (A ω) (B ω) (Y ω) ∧
      log √((d₁ : ℝ) * d₂) - log lam - k + 6 * u ≤
        (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
          pairDensity μ A B (A ω) (B ω) ∧
      ¬ ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u), μ ω ≤ 2 * exp (-k) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : L → R → ℝ, ∀ x y, Φ x y = ∑ n ∈ range (C.card + 1),
      classMass μ B X k C id n x * classMass μ B Y k C (fun v => q - v) n y := ⟨_, fun _ _ => rfl⟩
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hE15 : exp (15 * k : ℝ) * (exp (-(15 / 2 * k)) * exp (-(15 / 2 * k))) = 1 := by
    rw [← exp_add, ← exp_add, show (15 * k : ℝ) + (-(15 / 2 * k) + -(15 / 2 * k)) = 0 by ring,
      exp_zero]
  have step1 : ∀ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ IsAdmissible μ A B X u k (A ω) (B ω) (X ω) ∧
      exp (-k) ≤ sectionMass μ A B X u (A ω) (B ω) (X ω) ∧
      IsAdmissible μ A B Y u k (A ω) (B ω) (Y ω) ∧
      exp (-k) ≤ sectionMass μ A B Y u (A ω) (B ω) (Y ω) ∧
      log √((d₁ : ℝ) * d₂) - log lam - k + 6 * u ≤
        (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
          pairDensity μ A B (A ω) (B ω) ∧
      ¬ ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u),
      μ ω ≤ exp (15 * k : ℝ) * (μ ω * Φ (X ω) (Y ω)) := by
    intro ω hω
    rw [mem_filter] at hω
    obtain ⟨-, h0, aX, gX, aY, gY, hlev, hcut⟩ := hω
    have kX := exp_le_kernelProb hμ.1 A B X hu hk3 aX gX
    have kY := exp_le_kernelProb hμ.1 A B Y hu hk3 aY gY
    have hsame : ∀ U V, pairDensity μ A X (A ω) (X ω) - pairDensity μ A B (A ω) (B ω) ≤ U →
        U ≤ pairDensity μ A X (A ω) (X ω) + 2 * u →
        pairDensity μ A Y (A ω) (Y ω) - pairDensity μ A B (A ω) (B ω) ≤ V →
        V ≤ pairDensity μ A Y (A ω) (Y ω) + 2 * u →
        ∃ n ∈ range (C.card + 1), intervalIndex C U = 2 * n ∧
          intervalIndex C (q - V) = 2 * n := by
      intro U V h1 h2 h3 h4
      obtain ⟨n, hn, e1, e2⟩ := exists_same_class C (s := q - V) (t := U) (by linarith)
        (fun r hr hr' => hcut ⟨r, hr, by linarith [hr'.1], by linarith [hr'.2]⟩)
      exact ⟨n, hn, e1, e2⟩
    have hprod := kernelProb_mul_le hμ.1 B X Y k C q (X ω) (Y ω) _ _ _ _ hsame
    rw [← hΦ] at hprod
    have hpos := exp_pos (-(15 / 2 * k : ℝ))
    have h2 : exp (-(15 / 2 * k)) * exp (-(15 / 2 * k)) ≤ Φ (X ω) (Y ω) :=
      (mul_le_mul kX kY hpos.le (hpos.le.trans kX)).trans hprod
    have h3 : 1 ≤ exp (15 * k : ℝ) * Φ (X ω) (Y ω) := by
      rw [← hE15]
      exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
    nlinarith
  have hcX : ∀ n x, 0 ≤ classMass μ B X k C id n x ∧ classMass μ B X k C id n x ≤ 1 :=
    fun n x => ⟨classMass_nonneg hμ.1 B X k C id n x, classMass_le_one hμ.1 B X k C id n x⟩
  have hcY : ∀ n y, 0 ≤ classMass μ B Y k C (fun v => q - v) n y ∧
      classMass μ B Y k C (fun v => q - v) n y ≤ 1 :=
    fun n y => ⟨classMass_nonneg hμ.1 B Y k C _ n y, classMass_le_one hμ.1 B Y k C _ n y⟩
  have sq1 : ∀ n, ∑ ω, μ ω * classMass μ B X k C id n (X ω) ^ 2 ≤
      ∑ ω, μ ω * classMass μ B X k C id n (X ω) := fun n =>
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
      have := hcX n (X ω)
      nlinarith) (hμ.1 ω)
  have sq2 : ∀ n, ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) ^ 2 ≤
      ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) := fun n =>
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (by
      have := hcY n (Y ω)
      nlinarith) (hμ.1 ω)
  have tot1 : ∑ n ∈ range (C.card + 1), ∑ ω, μ ω * classMass μ B X k C id n (X ω) ≤ 1 := by
    calc _ = ∑ ω, ∑ n ∈ range (C.card + 1), μ ω * classMass μ B X k C id n (X ω) := sum_comm
      _ ≤ ∑ ω, μ ω := sum_le_sum fun ω _ => by
          rw [← mul_sum]
          have := sum_classMass_le hμ.1 B X k C id (C.card + 1) (X ω)
          nlinarith [hμ.1 ω]
      _ = 1 := hμ.2
  have tot2 : ∑ n ∈ range (C.card + 1),
      ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) ≤ 1 := by
    calc _ = ∑ ω, ∑ n ∈ range (C.card + 1),
          μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) := sum_comm
      _ ≤ ∑ ω, μ ω := sum_le_sum fun ω _ => by
          rw [← mul_sum]
          have := sum_classMass_le hμ.1 B Y k C (fun v => q - v) (C.card + 1) (Y ω)
          nlinarith [hμ.1 ω]
      _ = 1 := hμ.2
  have mix : ∀ n, ∑ ω, μ ω * (classMass μ B X k C id n (X ω) *
      classMass μ B Y k C (fun v => q - v) n (Y ω)) ≤
      exp (-(16 * k : ℝ)) * ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) +
      exp (-(16 * k : ℝ)) * (√(∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
        √(∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω))) := by
    intro n
    have hm := hE.sum_mul_mul_le hb hμ hS (fun x => classMass μ B X k C id n x)
      (fun y => classMass μ B Y k C (fun v => q - v) n y)
    have hd : 0 < √((d₁ : ℝ) * d₂) := by
      obtain ⟨-, -, hd₁, hd₂, -⟩ := hE.pos_facts hb hμ
      positivity
    have hratio : lam / √((d₁ : ℝ) * d₂) ≤ exp (-(16 * k : ℝ)) := by
      rw [show lam / √((d₁ : ℝ) * d₂) = exp (-(log √((d₁ : ℝ) * d₂) - log lam)) by
        rw [neg_sub, exp_sub, exp_log hlam, exp_log hd]]
      exact exp_le_exp.2 (by linarith)
    have hEY : 0 ≤ ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) :=
      sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hcY n (Y ω)).1
    have h1 : (∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
        (∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω)) ≤
        exp (-(16 * k : ℝ)) * ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) :=
      mul_le_mul_of_nonneg_right (hCq n) hEY
    have h2 : lam / √((d₁ : ℝ) * d₂) *
        √(∑ ω, μ ω * classMass μ B X k C id n (X ω) ^ 2) *
        √(∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) ^ 2) ≤
        exp (-(16 * k : ℝ)) * (√(∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
          √(∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω))) := by
      rw [mul_assoc]
      exact mul_le_mul hratio (mul_le_mul (Real.sqrt_le_sqrt (sq1 n))
        (Real.sqrt_le_sqrt (sq2 n)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (exp_pos _).le
    exact hm.trans (add_le_add h1 h2)
  have hcs := Real.sum_sqrt_mul_sqrt_le (range (C.card + 1))
    (f := fun n => ∑ ω, μ ω * classMass μ B X k C id n (X ω))
    (g := fun n => ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω))
    (fun n => sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hcX n (X ω)).1)
    (fun n => sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (hcY n (Y ω)).1)
  have hcs1 : √(∑ n ∈ range (C.card + 1), ∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
      √(∑ n ∈ range (C.card + 1), ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω)) ≤
      1 := by
    have a1 := (Real.sqrt_le_sqrt tot1).trans_eq Real.sqrt_one
    have a2 := (Real.sqrt_le_sqrt tot2).trans_eq Real.sqrt_one
    have := Real.sqrt_nonneg (∑ n ∈ range (C.card + 1), ∑ ω, μ ω * classMass μ B X k C id n (X ω))
    nlinarith [Real.sqrt_nonneg (∑ n ∈ range (C.card + 1),
      ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω))]
  have hfin : ∑ ω, μ ω * Φ (X ω) (Y ω) ≤ 2 * exp (-(16 * k : ℝ)) := by
    have e : ∑ ω, μ ω * Φ (X ω) (Y ω) = ∑ n ∈ range (C.card + 1), ∑ ω, μ ω *
        (classMass μ B X k C id n (X ω) * classMass μ B Y k C (fun v => q - v) n (Y ω)) := by
      simp only [hΦ, mul_sum]
      rw [sum_comm]
    rw [e]
    calc _ ≤ ∑ n ∈ range (C.card + 1), (exp (-(16 * k : ℝ)) *
          ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) +
          exp (-(16 * k : ℝ)) * (√(∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
            √(∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω)))) :=
          sum_le_sum fun n _ => mix n
      _ = exp (-(16 * k : ℝ)) * ∑ n ∈ range (C.card + 1),
            ∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω) +
          exp (-(16 * k : ℝ)) * ∑ n ∈ range (C.card + 1),
            √(∑ ω, μ ω * classMass μ B X k C id n (X ω)) *
            √(∑ ω, μ ω * classMass μ B Y k C (fun v => q - v) n (Y ω)) := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ exp (-(16 * k : ℝ)) * 1 + exp (-(16 * k : ℝ)) * 1 := by
          refine add_le_add (mul_le_mul_of_nonneg_left tot2 (exp_pos _).le)
            (mul_le_mul_of_nonneg_left (hcs.trans hcs1) (exp_pos _).le)
      _ = 2 * exp (-(16 * k : ℝ)) := by ring
  have hΦnn : ∀ x y, 0 ≤ Φ x y := fun x y => by
    rw [hΦ]
    exact sum_nonneg fun n _ => mul_nonneg (hcX n x).1 (hcY n y).1
  calc _ ≤ ∑ ω ∈ univ.filter _, exp (15 * k : ℝ) * (μ ω * Φ (X ω) (Y ω)) := sum_le_sum step1
    _ ≤ ∑ ω, exp (15 * k : ℝ) * (μ ω * Φ (X ω) (Y ω)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg (exp_pos _).le (mul_nonneg (hμ.1 ω) (hΦnn _ _))
    _ = exp (15 * k : ℝ) * ∑ ω, μ ω * Φ (X ω) (Y ω) := by rw [mul_sum]
    _ ≤ exp (15 * k : ℝ) * (2 * exp (-(16 * k : ℝ))) :=
        mul_le_mul_of_nonneg_left hfin (exp_pos _).le
    _ = 2 * exp (-k) := by
        rw [mul_left_comm, ← exp_add, show (15 * k : ℝ) + -(16 * k) = -k by ring]

end

end B0165
