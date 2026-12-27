module

public import B0165.Ingleton.Branch

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S T : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype S] [Fintype T]
variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} {A : Ω → S}
  {B : Ω → T}

theorem sum_levelMass_le (hμ : IsLaw μ) (lam u : ℝ) (K : Finset ℕ) :
    ∑ k ∈ K, levelMass μ X Y A lam d₁ d₂ u k ≤ 2 * exp (-(3 * u)) := by
  unfold levelMass
  have key : ∀ α x y, ∑ k ∈ K, exp (log √((d₁ : ℝ) * d₂) - log lam -
      (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
      (if log √((d₁ : ℝ) * d₂) - log lam - k + 3 * u ≤
        (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0) ≤
      2 * exp (-(3 * u)) := by
    intro α x y
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (sum_exp_indicator_le K
      (log √((d₁ : ℝ) * d₂) - log lam - (pairDensity μ A X α x + pairDensity μ A Y α y) / 2) u)
    congr 1
    exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ rfl rfl
  have hW : ∀ α x y, 0 ≤ law μ (fun ω => (A ω, X ω)) (α, x) *
      law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α :=
    fun α x y => div_nonneg (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _))
      (law_nonneg hμ.1 _ _)
  have hsumW : ∑ α, ∑ x, ∑ y, law μ (fun ω => (A ω, X ω)) (α, x) *
      law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α ≤ 1 := by
    rw [← sum_law_univ hμ A]
    refine sum_le_sum fun α _ => ?_
    have e : ∑ x, ∑ y, law μ (fun ω => (A ω, X ω)) (α, x) *
        law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α =
        law μ A α * law μ A α / law μ A α := by
      have hx : ∑ x, law μ (fun ω => (A ω, X ω)) (α, x) = law μ A α :=
        (law_eq_sum_fiber μ A X α).symm
      have hy : ∑ y, law μ (fun ω => (A ω, Y ω)) (α, y) = law μ A α :=
        (law_eq_sum_fiber μ A Y α).symm
      calc _ = (∑ x, law μ (fun ω => (A ω, X ω)) (α, x)) *
            (∑ y, law μ (fun ω => (A ω, Y ω)) (α, y)) / law μ A α := by
            rw [sum_mul_sum, sum_div]
            refine sum_congr rfl fun x _ => ?_
            rw [sum_div]
        _ = _ := by rw [hx, hy]
    rw [e]
    rcases (law_nonneg hμ.1 A α).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · rw [mul_div_assoc, div_self h0.ne', mul_one]
  calc _ = ∑ α, ∑ x, ∑ y, law μ (fun ω => (A ω, X ω)) (α, x) *
        law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α * ∑ k ∈ K,
        exp (log √((d₁ : ℝ) * d₂) - log lam -
          (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
        (if log √((d₁ : ℝ) * d₂) - log lam - k + 3 * u ≤
          (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun α _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum]
    _ ≤ ∑ α, ∑ x, ∑ y, law μ (fun ω => (A ω, X ω)) (α, x) *
        law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α * (2 * exp (-(3 * u))) :=
        sum_le_sum fun α _ => sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (key α x y) (hW α x y)
    _ = 2 * exp (-(3 * u)) * ∑ α, ∑ x, ∑ y, law μ (fun ω => (A ω, X ω)) (α, x) *
        law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α := by
        rw [mul_sum]
        refine sum_congr rfl fun α _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ ≤ 2 * exp (-(3 * u)) * 1 := mul_le_mul_of_nonneg_left hsumW (by positivity)
    _ = 2 * exp (-(3 * u)) := mul_one _

theorem sum_branch_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ ω ∈ univ.filter (branchEvent μ X Y A B lam d₁ d₂ u), μ ω ≤
      300 * exp (-u) + 2 * exp (-(3 * u)) := by
  have hK : ∀ k ∈ (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
      (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊), 3 ≤ k ∧ 5 / 2 * u ≤ k := by
    intro k hk
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hk
    rw [mem_filter] at hω
    obtain ⟨-, h0, hδ, hLB, hj, hiB, hcX, hcY, -, -⟩ := hω
    obtain ⟨h3, h52, -⟩ := level_facts hb hμ hE hu h0 hδ hLB rfl hcX hcY hiB
    exact ⟨h3, h52⟩
  rw [← sum_fiberwise_of_maps_to (g := fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊)
    (t := (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
      (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊)) (fun ω hω => mem_image_of_mem _ hω)]
  calc _ ≤ ∑ k ∈ (univ.filter (branchEvent μ X Y A B lam d₁ d₂ u)).image
        (fun ω => ⌊geometricRatio μ X Y A lam ω⌋₊),
        ((48 * k + 5) * exp (-k) + levelMass μ X Y A lam d₁ d₂ u k) := by
        refine sum_le_sum fun k hk => ?_
        rw [filter_filter]
        exact sum_level_le hb hμ hE hlam hS hu (hK k hk).1
    _ = _ := sum_add_distrib
    _ ≤ 300 * exp (-u) + 2 * exp (-(3 * u)) :=
        add_le_add (sum_mul_geometric_le hu hK) (sum_levelMass_le hμ lam u _)

theorem sum_filter_le_of_cover {ι : Type} [Fintype ι] {P : Ω → Prop} [DecidablePred P]
    (Q : ι → Ω → Prop) [∀ i, DecidablePred (Q i)] (b : ι → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (h : ∀ ω, 0 < μ ω → P ω → ∃ i, Q i ω)
    (hb : ∀ i, ∑ ω ∈ univ.filter (Q i), μ ω ≤ b i) :
    ∑ ω ∈ univ.filter P, μ ω ≤ ∑ i, b i := by
  refine le_trans ?_ (sum_le_sum fun i _ => hb i)
  rw [sum_filter]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hnn : 0 ≤ ∑ i, (if Q i ω then μ ω else 0) :=
    sum_nonneg fun i _ => by split_ifs <;> simp [hμ ω]
  rcases (hμ ω).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · by_cases hP : P ω
    · obtain ⟨i, hi⟩ := h ω h0 hP
      rw [ite_eq_left hP]
      refine le_trans (le_of_eq (ite_eq_left hi).symm) (single_le_sum
        (f := fun i => if Q i ω then μ ω else 0) (fun i _ => ?_) (mem_univ i))
      split_ifs <;> simp [hμ ω]
    · rw [ite_eq_right hP]
      exact hnn

theorem sum_tail_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    {u : ℝ} (hu : 1 ≤ u) :
    ∑ ω ∈ univ.filter (fun ω => max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 8 * u <
      deficitDensity μ X Y A B ω), μ ω ≤ 613 * exp (-u) := by
  have h := sum_filter_le_of_cover (P := fun ω => max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) +
      8 * u < deficitDensity μ X Y A B ω)
    ![fun ω => pairDensity μ A B (A ω) (B ω) < -u,
      fun ω => condDensity μ X Y A (X ω) (Y ω) (A ω) < -u,
      fun ω => condDensity μ X Y B (X ω) (Y ω) (B ω) < -u,
      fun ω => condDensity μ A B X (A ω) (B ω) (X ω) < -u,
      fun ω => condDensity μ A B Y (A ω) (B ω) (Y ω) < -u,
      fun ω => pairDensity μ A X (A ω) (X ω) < -u,
      fun ω => pairDensity μ A Y (A ω) (Y ω) < -u,
      fun ω => pairDensity μ B X (B ω) (X ω) < -u,
      fun ω => pairDensity μ B Y (B ω) (Y ω) < -u,
      branchEvent μ X Y A B lam d₁ d₂ u,
      branchEvent μ X Y B A lam d₁ d₂ u]
    ![exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u), exp (-u),
      300 * exp (-u) + 2 * exp (-(3 * u)), 300 * exp (-u) + 2 * exp (-(3 * u))] hμ.1 ?_ ?_
  · refine h.trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have h3 : exp (-(3 * u)) ≤ exp (-u) := exp_le_exp.2 (by linarith)
    linarith
  · intro ω h0 hδ
    by_cases d1 : pairDensity μ A B (A ω) (B ω) < -u
    · exact ⟨0, d1⟩
    by_cases d2 : condDensity μ X Y A (X ω) (Y ω) (A ω) < -u
    · exact ⟨1, d2⟩
    by_cases d3 : condDensity μ X Y B (X ω) (Y ω) (B ω) < -u
    · exact ⟨2, d3⟩
    by_cases d4 : condDensity μ A B X (A ω) (B ω) (X ω) < -u
    · exact ⟨3, d4⟩
    by_cases d5 : condDensity μ A B Y (A ω) (B ω) (Y ω) < -u
    · exact ⟨4, d5⟩
    by_cases d6 : pairDensity μ A X (A ω) (X ω) < -u
    · exact ⟨5, d6⟩
    by_cases d7 : pairDensity μ A Y (A ω) (Y ω) < -u
    · exact ⟨6, d7⟩
    by_cases d8 : pairDensity μ B X (B ω) (X ω) < -u
    · exact ⟨7, d8⟩
    by_cases d9 : pairDensity μ B Y (B ω) (Y ω) < -u
    · exact ⟨8, d9⟩
    rw [not_lt] at d1 d2 d3 d4 d5 d6 d7 d8 d9
    by_cases hL : geometricRatio μ X Y B lam ω ≤ geometricRatio μ X Y A lam ω
    · refine ⟨9, ?_⟩
      show branchEvent μ X Y A B lam d₁ d₂ u ω
      exact ⟨h0, hδ, hL, d1, d3, d4, d5, d6, d7⟩
    · refine ⟨10, ?_⟩
      show branchEvent μ X Y B A lam d₁ d₂ u ω
      refine ⟨h0, by rw [deficitDensity_comm]; exact hδ, (not_le.1 hL).le,
        by rw [pairDensity_comm]; exact d1, d2, by rw [condDensity_comm]; exact d4,
        by rw [condDensity_comm]; exact d5, d8, d9⟩
  · intro i
    fin_cases i
    · exact sum_pairDensity_lt_le hμ A B u
    · exact sum_condDensity_lt_le hμ X Y A u
    · exact sum_condDensity_lt_le hμ X Y B u
    · exact sum_condDensity_lt_le hμ A B X u
    · exact sum_condDensity_lt_le hμ A B Y u
    · exact sum_pairDensity_lt_le hμ A X u
    · exact sum_pairDensity_lt_le hμ A Y u
    · exact sum_pairDensity_lt_le hμ B X u
    · exact sum_pairDensity_lt_le hμ B Y u
    · exact sum_branch_le hb hμ hE hlam hS hu
    · exact sum_branch_le hb hμ hE hlam hS hu

end

end B0165
