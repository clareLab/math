module

public import B0197.Heis.Lattice

@[expose] public section

namespace B0197

open Statements

noncomputable section

variable {k : ℕ}

theorem polar_mem_lattice (hk : 0 < k) (a b : Fin k → ℤ) (s : ℤ) : polar a b s ∈ lattice k := by
  obtain ⟨L, hL, -⟩ := isWord_central (k := k) hk (s - ∑ i, a i * b i)
  rw [polar_eq_mul]
  exact (((isWord_hpoint_left a).mul (isWord_hpoint_right b)).mul hL).mem_lattice

theorem exists_lattice_near (hk : 0 < k) (g : Heis k) :
    ∃ p ∈ lattice k, heisDist p g ≤ √(2 * k) + 4 := by
  obtain ⟨a, ha⟩ : ∃ a : Fin k → ℤ, a = fun i => ⌊g.x i⌋ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin k → ℤ, b = fun i => ⌊g.y i⌋ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = g.t + (∑ i, (a i : ℝ) * b i) / 2 -
      symp (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) g.x g.y / 2 := ⟨_, rfl⟩
  refine ⟨polar a b ⌊q⌋, polar_mem_lattice hk a b ⌊q⌋, ?_⟩
  rw [heisDist_eq_one_left]
  refine (heisDist_one_le hk _).trans ?_
  have hx : ∀ i, ((polar a b ⌊q⌋)⁻¹ * g).x i = Int.fract (g.x i) := fun i => by
    show -((a i : ℤ) : ℝ) + g.x i = Int.fract (g.x i)
    rw [← Int.self_sub_floor]
    simp only [ha]
    ring
  have hy : ∀ i, ((polar a b ⌊q⌋)⁻¹ * g).y i = Int.fract (g.y i) := fun i => by
    show -((b i : ℤ) : ℝ) + g.y i = Int.fract (g.y i)
    rw [← Int.self_sub_floor]
    simp only [hb]
    ring
  have ht : ((polar a b ⌊q⌋)⁻¹ * g).t = Int.fract q := by
    show -((⌊q⌋ : ℝ) - (∑ i, (a i : ℝ) * b i) / 2) + g.t +
      symp (-(fun i => (a i : ℝ))) (-(fun i => (b i : ℝ))) g.x g.y / 2 = Int.fract q
    rw [symp_neg_left, ← Int.self_sub_floor]
    rw [hq]
    ring
  have hN : horizNorm (hproj ((polar a b ⌊q⌋)⁻¹ * g)) ≤ √(2 * k) := by
    apply Real.sqrt_le_sqrt
    calc ∑ i, ((hproj ((polar a b ⌊q⌋)⁻¹ * g)).1 i ^ 2 +
          (hproj ((polar a b ⌊q⌋)⁻¹ * g)).2 i ^ 2) ≤ ∑ _i : Fin k, (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [hproj, hx, hy]
          have h1 := Int.fract_nonneg (g.x i)
          have h2 := Int.fract_lt_one (g.x i)
          have h3 := Int.fract_nonneg (g.y i)
          have h4 := Int.fract_lt_one (g.y i)
          nlinarith
      _ = 2 * k := by simp [mul_comm]
  have hT : √|((polar a b ⌊q⌋)⁻¹ * g).t| ≤ 1 := by
    rw [ht, abs_of_nonneg (Int.fract_nonneg q)]
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (Int.fract_lt_one q).le
  linarith

end

end B0197
