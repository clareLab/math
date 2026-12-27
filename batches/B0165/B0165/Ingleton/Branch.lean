module

public import B0165.Ingleton.Level
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S T : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T]
variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} {A : Ω → S}
  {B : Ω → T}

def branchEvent (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (B : Ω → T) (lam : ℝ)
    (d₁ d₂ : ℕ) (u : ℝ) (ω : Ω) : Prop :=
  0 < μ ω ∧ max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * u < deficitDensity μ X Y A B ω ∧
    geometricRatio μ X Y B lam ω ≤ geometricRatio μ X Y A lam ω ∧
    -u ≤ pairDensity μ A B (A ω) (B ω) ∧ -u ≤ condDensity μ X Y B (X ω) (Y ω) (B ω) ∧
    -u ≤ condDensity μ A B X (A ω) (B ω) (X ω) ∧ -u ≤ condDensity μ A B Y (A ω) (B ω) (Y ω) ∧
    -u ≤ pairDensity μ A X (A ω) (X ω) ∧ -u ≤ pairDensity μ A Y (A ω) (Y ω)

def levelMass (μ : Ω → ℝ) (X : Ω → L) (Y : Ω → R) (A : Ω → S) (lam : ℝ) (d₁ d₂ : ℕ) (u : ℝ)
    (k : ℕ) : ℝ :=
  ∑ α, ∑ x, ∑ y,
    law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
      (exp (log √((d₁ : ℝ) * d₂) - log lam -
        (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
      (if log √((d₁ : ℝ) * d₂) - log lam - k + 3 * u ≤
        (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0))

theorem sum_sum_law_eq_one (hμ : IsLaw μ) (B : Ω → T) (X : Ω → L) :
    ∑ β, ∑ x, law μ (fun ω => (B ω, X ω)) (β, x) = 1 := by
  rw [← sum_law_univ hμ (fun ω => (B ω, X ω)), Fintype.sum_prod_type]

theorem sum_level_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) {k : ℕ} (hk3 : 3 ≤ k) :
    ∑ ω ∈ univ.filter (fun ω => branchEvent μ X Y A B lam d₁ d₂ u ω ∧
      ⌊geometricRatio μ X Y A lam ω⌋₊ = k), μ ω ≤
      (48 * k + 5) * exp (-k) + levelMass μ X Y A lam d₁ d₂ u k := by
  have htq : 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 3 * u) + 4 * u ≤
      2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u) := by linarith
  have hrestr := fun (C : Finset ℝ) (hC : C.card ≤ 2 ^ (32 * k)) =>
    sum_restriction_le hb hμ hE hlam hS (A := A) C (32 * k) hC k
      (2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u)) u
      (log √((d₁ : ℝ) * d₂) - log lam - k + 3 * u) htq
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have he := exp_pos (-(k : ℝ))
  by_cases hR : log √((d₁ : ℝ) * d₂) - log lam < 16 * k
  · have hsub : univ.filter (fun ω => branchEvent μ X Y A B lam d₁ d₂ u ω ∧
        ⌊geometricRatio μ X Y A lam ω⌋₊ = k) ⊆ univ.filter (fun ω => 0 < μ ω ∧
        (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
        ∃ r ∈ integerCuts k, 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u) -
          pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
          r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u) := by
      intro ω hω
      rw [mem_filter] at hω ⊢
      obtain ⟨-, ⟨h0, hδ, hLB, hj, hiB, hcX, hcY, haX, haY⟩, hk⟩ := hω
      obtain ⟨-, hku, hkL, -, -, -, -, hlev⟩ :=
        level_facts hb hμ hE hu h0 hδ hLB hk hcX hcY hiB
      exact ⟨mem_univ _, h0, hkL, exists_integer_cut hu hku hR haX haY hj hlev⟩
    calc _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hμ.1 ω
      _ ≤ ((32 * k : ℕ) + 1 : ℝ) * exp (-k) + levelMass μ X Y A lam d₁ d₂ u k :=
          hrestr (integerCuts k) (card_integerCuts_le (by omega))
      _ ≤ _ := by
          push_cast
          nlinarith
  · have hR' : 16 * k ≤ log √((d₁ : ℝ) * d₂) - log lam := not_lt.1 hR
    have hw1 : ∑ ι : T × L × Fin (8 * k + 1),
        law μ (fun ω => (B ω, X ω)) (ι.1, ι.2.1) / (8 * k + 1) ≤ 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      have h8 : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
      have e : ∀ β x, ∑ _i : Fin (8 * k + 1), law μ (fun ω => (B ω, X ω)) (β, x) / (8 * k + 1) =
          law μ (fun ω => (B ω, X ω)) (β, x) := by
        intro β x
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
      simp only [e]
      rw [sum_sum_law_eq_one hμ B X]
    obtain ⟨C, hCcard, hCgap⟩ := exists_quantile_cuts
      (fun ι : T × L × Fin (8 * k + 1) => law μ (fun ω => (B ω, X ω)) (ι.1, ι.2.1) / (8 * k + 1))
      (fun ι => div_nonneg (law_nonneg hμ.1 _ _) (by positivity)) hw1
      (fun ι => kernelValue μ B X k ι.2.1 ι.1 ι.2.2) (2 ^ (32 * k)) (by positivity)
    have hCq : ∀ n, ∑ ω, μ ω * classMass μ B X k C id n (X ω) ≤ exp (-(16 * k : ℝ)) :=
      fun n => sum_mul_classMass_le hμ k C n ((hCgap n).trans (by
        push_cast
        exact one_div_two_pow_le k))
    have hsplit : ∀ ω, (branchEvent μ X Y A B lam d₁ d₂ u ω ∧
        ⌊geometricRatio μ X Y A lam ω⌋₊ = k) →
        (0 < μ ω ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
          ∃ r ∈ C, 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u) -
            pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
            r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u) ∨
        ((IsAdmissible μ A B X u k (A ω) (B ω) (X ω) ∧
          sectionMass μ A B X u (A ω) (B ω) (X ω) < exp (-k)) ∨
        ((IsAdmissible μ A B Y u k (A ω) (B ω) (Y ω) ∧
          sectionMass μ A B Y u (A ω) (B ω) (Y ω) < exp (-k)) ∨
        (0 < μ ω ∧ IsAdmissible μ A B X u k (A ω) (B ω) (X ω) ∧
          exp (-k) ≤ sectionMass μ A B X u (A ω) (B ω) (X ω) ∧
          IsAdmissible μ A B Y u k (A ω) (B ω) (Y ω) ∧
          exp (-k) ≤ sectionMass μ A B Y u (A ω) (B ω) (Y ω) ∧
          log √((d₁ : ℝ) * d₂) - log lam - k + 6 * u ≤
            (pairDensity μ A X (A ω) (X ω) + pairDensity μ A Y (A ω) (Y ω)) / 2 -
              pairDensity μ A B (A ω) (B ω) ∧
          ¬ ∃ r ∈ C, 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u) -
            pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
            r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u))) := by
      intro ω ⟨⟨h0, hδ, hLB, hj, hiB, hcX, hcY, haX, haY⟩, hk⟩
      obtain ⟨-, -, hkL, hx1, hx2, hy1, hy2, hlev⟩ :=
        level_facts hb hμ hE hu h0 hδ hLB hk hcX hcY hiB
      have admX : IsAdmissible μ A B X u k (A ω) (B ω) (X ω) :=
        ⟨law_pos hμ.1 (fun ω => (A ω, B ω, X ω)) h0, hj, hx1, hx2⟩
      have admY : IsAdmissible μ A B Y u k (A ω) (B ω) (Y ω) :=
        ⟨law_pos hμ.1 (fun ω => (A ω, B ω, Y ω)) h0, hj, hy1, hy2⟩
      by_cases hcut : ∃ r ∈ C, 2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u) -
          pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧ r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u
      · exact Or.inl ⟨h0, hkL, hcut⟩
      · by_cases hbX : sectionMass μ A B X u (A ω) (B ω) (X ω) < exp (-k)
        · exact Or.inr (Or.inl ⟨admX, hbX⟩)
        · by_cases hbY : sectionMass μ A B Y u (A ω) (B ω) (Y ω) < exp (-k)
          · exact Or.inr (Or.inr (Or.inl ⟨admY, hbY⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h0, admX, not_lt.1 hbX, admY, not_lt.1 hbY, hlev,
              hcut⟩))
    have b1 := hrestr C (hCcard)
    have b2 := sum_bad_le hμ A B X u k
    have b3 := sum_bad_le hμ A B Y u k
    have b4 := sum_fail_le hb hμ hE hlam hS hu hk3 hR' C hCq
      (2 * (log √((d₁ : ℝ) * d₂) - log lam - k + 5 * u)) rfl (A := A)
    calc _ ≤ _ := sum_filter_le_add_four hμ.1 hsplit
      _ ≤ (((32 * k : ℕ) : ℝ) + 1) * exp (-k) + levelMass μ X Y A lam d₁ d₂ u k +
            ((8 * k + 1) * exp (-k) + ((8 * k + 1) * exp (-k) + 2 * exp (-k))) :=
          add_le_add b1 (add_le_add b2 (add_le_add b3 b4))
      _ = _ := by
          push_cast
          ring

theorem sum_mul_geometric_le {K : Finset ℕ} {u : ℝ} (_hu : 1 ≤ u)
    (hK : ∀ k ∈ K, 3 ≤ k ∧ 5 / 2 * u ≤ k) :
    ∑ k ∈ K, (48 * k + 5 : ℝ) * exp (-k) ≤ 300 * exp (-u) := by
  set r := exp (-(1 / 2 : ℝ)) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 2 / 3 := by
    have h1 := add_one_le_exp (1 / 2 : ℝ)
    have h2 : r * exp (1 / 2 : ℝ) = 1 := by
      rw [hr, ← exp_add]
      norm_num
    nlinarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    linarith
  have hsum := sum_le_hasSum K (fun k _ => mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k))
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm)
  have hbound : r / (1 - r) ^ 2 ≤ 6 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  calc ∑ k ∈ K, (48 * k + 5 : ℝ) * exp (-k) ≤ ∑ k ∈ K, 50 * exp (-u) * (k * r ^ k) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨h3, h52⟩ := hK k hk
        have h3' : (3 : ℝ) ≤ k := by exact_mod_cast h3
        have e1 : r ^ k = exp (-(k / 2 : ℝ)) := by
          rw [hr, ← exp_nat_mul]
          congr 1
          ring
        have e2 : exp (-(k : ℝ)) = exp (-(k / 2 : ℝ)) * exp (-(k / 2 : ℝ)) := by
          rw [← exp_add]
          congr 1
          ring
        have e3 : exp (-(k / 2 : ℝ)) ≤ exp (-u) := exp_le_exp.2 (by linarith)
        rw [e1, e2]
        have hp := exp_pos (-(k / 2 : ℝ))
        calc (48 * k + 5 : ℝ) * (exp (-(k / 2 : ℝ)) * exp (-(k / 2 : ℝ))) ≤
              (50 * k) * (exp (-(k / 2 : ℝ)) * exp (-(k / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (50 * k) * (exp (-(k / 2 : ℝ)) * exp (-u)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 hp.le) (by positivity)
          _ = 50 * exp (-u) * (k * exp (-(k / 2 : ℝ))) := by ring
    _ = 50 * exp (-u) * ∑ k ∈ K, (k * r ^ k) := by rw [mul_sum]
    _ ≤ 50 * exp (-u) * 6 := by
        refine mul_le_mul_of_nonneg_left (hsum.trans hbound) (by positivity)
    _ = 300 * exp (-u) := by ring

theorem sum_exp_indicator_le (K : Finset ℕ) (c u : ℝ) :
    ∑ k ∈ K, exp (c - k) * (if c + 3 * u ≤ k then 1 else 0) ≤ 2 * exp (-(3 * u)) := by
  set m₀ := ⌈c + 3 * u⌉₊ with hm₀
  set M := K.sup id + 1 with hM
  set x := exp (-1 : ℝ) with hx
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]
    have := add_one_le_exp (1 : ℝ)
    linarith
  have hterm : ∀ k ∈ K, exp (c - k) * (if c + 3 * u ≤ k then 1 else 0) ≤
      exp c * (if k ∈ Ico m₀ M then x ^ k else 0) := by
    intro k hk
    by_cases hc : c + 3 * u ≤ k
    · have hkm : m₀ ≤ k := Nat.ceil_le.2 hc
      have hkM : k < M := Nat.lt_succ_of_le (le_sup (f := id) hk)
      rw [ite_eq_left hc, ite_eq_left (mem_Ico.2 ⟨hkm, hkM⟩), mul_one, hx, ← exp_nat_mul, ← exp_add]
      exact le_of_eq (by congr 1; ring)
    · rw [ite_eq_right hc, mul_zero]
      exact mul_nonneg (exp_pos _).le (by split_ifs <;> positivity)
  calc _ ≤ ∑ k ∈ K, exp c * (if k ∈ Ico m₀ M then x ^ k else 0) := sum_le_sum hterm
    _ ≤ ∑ k ∈ range M, exp c * (if k ∈ Ico m₀ M then x ^ k else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2
          (Nat.lt_succ_of_le (le_sup (f := id) hk))) fun k _ _ =>
          mul_nonneg (exp_pos _).le (by split_ifs <;> positivity)
    _ = exp c * ∑ k ∈ Ico m₀ M, x ^ k := by
        rw [← mul_sum, ← sum_filter]
        congr 2
        ext k
        simp only [mem_filter, mem_range, mem_Ico]
        omega
    _ ≤ exp c * (x ^ m₀ / (1 - x)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hx0 (by linarith)) (exp_pos _).le
    _ ≤ 2 * exp (-(3 * u)) := by
        have hm : exp c * x ^ m₀ ≤ exp (-(3 * u)) := by
          rw [hx, ← exp_nat_mul, ← exp_add]
          exact exp_le_exp.2 (by have := Nat.le_ceil (c + 3 * u); linarith)
        have h1x : 1 / 2 ≤ 1 - x := by linarith
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith [exp_pos (-(3 * u)), mul_nonneg hx0 (exp_pos c).le]

end

end B0165
