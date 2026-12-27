module

public import B0165.Ingleton.Deficit
public import B0165.Spectral.Triangular

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {Ω L R S : Type} [Fintype Ω] [Fintype L] [Fintype R] [Fintype S]
variable {E : L → R → Prop} {d₁ d₂ : ℕ} {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} {A : Ω → S}

omit [Fintype L] [Fintype R] [Fintype S] in
theorem exp_geometricRatio {lam : ℝ} (hlam : 0 < lam) (hμ : ∀ ω, 0 ≤ μ ω) {ω : Ω}
    (h0 : 0 < μ ω) :
    exp (geometricRatio μ X Y A lam ω) = √(law μ (fun ω => (A ω, X ω)) (A ω, X ω)) *
      √(law μ (fun ω => (A ω, Y ω)) (A ω, Y ω)) /
        (law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω) * lam) := by
  have h1 : 0 < law μ (fun ω => (A ω, X ω)) (A ω, X ω) := law_pos hμ (fun ω => (A ω, X ω)) h0
  have h2 : 0 < law μ (fun ω => (A ω, Y ω)) (A ω, Y ω) := law_pos hμ (fun ω => (A ω, Y ω)) h0
  have h3 : 0 < law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω) :=
    law_pos hμ (fun ω => (X ω, Y ω, A ω)) h0
  unfold geometricRatio
  rw [← law_swap μ X A (X ω) (A ω), ← law_swap μ Y A (Y ω) (A ω)]
  rw [show (log (law μ (fun ω => (A ω, X ω)) (A ω, X ω)) +
      log (law μ (fun ω => (A ω, Y ω)) (A ω, Y ω))) / 2 -
      log (law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω)) - log lam =
      log √(law μ (fun ω => (A ω, X ω)) (A ω, X ω)) +
        log √(law μ (fun ω => (A ω, Y ω)) (A ω, Y ω)) -
        (log (law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω)) + log lam) by
      rw [Real.log_sqrt h1.le, Real.log_sqrt h2.le]
      ring]
  rw [exp_sub, exp_add, exp_add, exp_log (Real.sqrt_pos.2 h1), exp_log (Real.sqrt_pos.2 h2),
    exp_log h3, exp_log hlam]

omit [Fintype S] in
theorem degree_mul_sqrt_eq (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam) (α : S) (x : L) (y : R)
    (hA : 0 < law μ A α) (ha : 0 < law μ (fun ω => (A ω, X ω)) (α, x))
    (hb' : 0 < law μ (fun ω => (A ω, Y ω)) (α, y)) :
    (d₂ : ℝ) / Fintype.card L * √(law μ (fun ω => (A ω, X ω)) (α, x) / law μ A α) *
      √(law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α) =
      lam * (law μ (fun ω => (A ω, X ω)) (α, x) / law μ A α *
        (law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α)) *
        exp (log √((d₁ : ℝ) * d₂) - log lam -
          (pairDensity μ A X α x + pairDensity μ A Y α y) / 2) := by
  obtain ⟨hm, hn, hd₁, hd₂, he⟩ := hE.pos_facts hb hμ
  have hfa := div_pos ha hA
  have hfb := div_pos hb' hA
  have p1 : 0 < (d₂ : ℝ) / Fintype.card L := div_pos hd₂ hm
  have p2 := Real.sqrt_pos.2 hfa
  have p3 := Real.sqrt_pos.2 hfb
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos (mul_pos p1 p2) p3))
    (Set.mem_Ioi.2 (mul_pos (mul_pos hlam (mul_pos hfa hfb)) (exp_pos _)))
  rw [Real.log_mul (mul_pos p1 p2).ne' p3.ne', Real.log_mul p1.ne' p2.ne',
    Real.log_div hd₂.ne' hm.ne', Real.log_sqrt hfa.le, Real.log_sqrt hfb.le,
    Real.log_mul (mul_pos hlam (mul_pos hfa hfb)).ne' (exp_pos _).ne',
    Real.log_mul hlam.ne' (mul_pos hfa hfb).ne', Real.log_mul hfa.ne' hfb.ne', Real.log_exp,
    Real.log_div ha.ne' hA.ne', Real.log_div hb'.ne' hA.ne', Real.log_sqrt (by positivity),
    Real.log_mul hd₁.ne' hd₂.ne']
  unfold pairDensity
  rw [hE.law_fst hb hμ, hE.law_snd hb hμ, one_div, one_div, Real.log_inv, Real.log_inv]
  have h1 : log (edgeCount E : ℝ) = log (Fintype.card L : ℝ) + log (d₁ : ℝ) := by
    rw [edgeCount_of_isBiregular hb, Real.log_mul hm.ne' hd₁.ne']
  have h2 : log (edgeCount E : ℝ) = log (Fintype.card R : ℝ) + log (d₂ : ℝ) := by
    rw [edgeCount_of_isBiregular' hb, Real.log_mul hn.ne' hd₂.ne']
  linarith

omit [Fintype S] in
theorem sum_cut_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (C : Finset ℝ) (h : ℕ) (hC : C.card ≤ 2 ^ h) (q u t : ℝ) (htq : 2 * t + 4 * u ≤ q) (α : S)
    (hA : 0 < law μ A α) :
    ∑ x, ∑ y, biadjacency E x y * (√(law μ (fun ω => (A ω, X ω)) (α, x)) *
      √(law μ (fun ω => (A ω, Y ω)) (α, y)) *
      (if ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧ r ≤ pairDensity μ A X α x + 2 * u
        then 1 else 0)) ≤
    law μ A α * ((h + 1) * lam + lam * ∑ x, ∑ y,
      law μ (fun ω => (A ω, X ω)) (α, x) / law μ A α *
        (law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α) *
        exp (log √((d₁ : ℝ) * d₂) - log lam -
          (pairDensity μ A X α x + pairDensity μ A Y α y) / 2) *
        (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) := by
  set pA := law μ A α with hpA
  obtain ⟨f, hf⟩ : ∃ f : L → ℝ, ∀ x, f x = √(law μ (fun ω => (A ω, X ω)) (α, x) / pA) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : R → ℝ, ∀ y, g y = √(law μ (fun ω => (A ω, Y ω)) (α, y) / pA) :=
    ⟨_, fun _ => rfl⟩
  have hsx : ∀ x, √(law μ (fun ω => (A ω, X ω)) (α, x)) = √pA * f x := by
    intro x
    rw [hf, ← Real.sqrt_mul hA.le]
    congr 1
    field_simp
  have hsy : ∀ y, √(law μ (fun ω => (A ω, Y ω)) (α, y)) = √pA * g y := by
    intro y
    rw [hg, ← Real.sqrt_mul hA.le]
    congr 1
    field_simp
  have hpp : √pA * √pA = pA := Real.mul_self_sqrt hA.le
  have hf2 : ∑ x, f x ^ 2 = 1 := by
    have hsum : ∑ x, law μ (fun ω => (A ω, X ω)) (α, x) = pA := (law_eq_sum_fiber μ A X α).symm
    calc ∑ x, f x ^ 2 = ∑ x, law μ (fun ω => (A ω, X ω)) (α, x) / pA :=
          sum_congr rfl fun x _ => by
            rw [hf, Real.sq_sqrt (div_nonneg (law_nonneg hμ.1 _ _) hA.le)]
      _ = (∑ x, law μ (fun ω => (A ω, X ω)) (α, x)) / pA := (sum_div _ _ _).symm
      _ = 1 := by rw [hsum, div_self hA.ne']
  have hg2 : ∑ y, g y ^ 2 = 1 := by
    have hsum : ∑ y, law μ (fun ω => (A ω, Y ω)) (α, y) = pA := (law_eq_sum_fiber μ A Y α).symm
    calc ∑ y, g y ^ 2 = ∑ y, law μ (fun ω => (A ω, Y ω)) (α, y) / pA :=
          sum_congr rfl fun y _ => by
            rw [hg, Real.sq_sqrt (div_nonneg (law_nonneg hμ.1 _ _) hA.le)]
      _ = (∑ y, law μ (fun ω => (A ω, Y ω)) (α, y)) / pA := (sum_div _ _ _).symm
      _ = 1 := by rw [hsum, div_self hA.ne']
  have e1 : ∑ x, ∑ y, biadjacency E x y * (√(law μ (fun ω => (A ω, X ω)) (α, x)) *
      √(law μ (fun ω => (A ω, Y ω)) (α, y)) *
      (if ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧ r ≤ pairDensity μ A X α x + 2 * u
        then 1 else 0)) =
      pA * (∑ x, ∑ y, (if ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X α x + 2 * u then centered E d₂ x y * f x * g y else 0) +
        ∑ x, ∑ y, (d₂ : ℝ) / Fintype.card L * f x * g y *
          (if ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧
            r ≤ pairDensity μ A X α x + 2 * u then 1 else 0)) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hsx, hsy]
    split_ifs
    · simp only [centered]
      linear_combination (biadjacency E x y * f x * g y) * hpp
    · ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA.le
  · have hcut := abs_sum_cut_le (centered E d₂) hS hlam.le C h hC
      (fun x => pairDensity μ A X α x + 2 * u) (fun y => q - pairDensity μ A Y α y - 2 * u) f g
    rw [hf2, hg2, Real.sqrt_one, mul_one, mul_one] at hcut
    exact (le_abs_self _).trans hcut
  · rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hcut : ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X α x + 2 * u
    · obtain ⟨r, hrC, hr1, hr2⟩ := hcut
      rw [ite_eq_left ⟨r, hrC, hr1, hr2⟩, ite_eq_left (by linarith), mul_one, mul_one]
      rcases (law_nonneg hμ.1 (fun ω => (A ω, X ω)) (α, x)).eq_or_lt with ha | ha
      · rw [hf x, ← ha]
        simp only [zero_div, Real.sqrt_zero, mul_zero, zero_mul]
        exact le_rfl
      rcases (law_nonneg hμ.1 (fun ω => (A ω, Y ω)) (α, y)).eq_or_lt with hb' | hb'
      · rw [hg y, ← hb']
        simp only [zero_div, Real.sqrt_zero, mul_zero, zero_mul]
        exact le_rfl
      have key := degree_mul_sqrt_eq hb hμ hE hlam α x y hA ha hb'
      rw [← hpA] at key
      rw [hf x, hg y, key, mul_assoc]
    · rw [ite_eq_right hcut, mul_zero]
      refine mul_nonneg hlam.le (mul_nonneg (mul_nonneg (mul_nonneg
        (div_nonneg (law_nonneg hμ.1 _ _) hA.le) (div_nonneg (law_nonneg hμ.1 _ _) hA.le))
        (exp_pos _).le) ?_)
      split_ifs <;> norm_num

theorem sum_restriction_le (hb : IsBiregular E d₁ d₂) (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y)
    {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2))
    (C : Finset ℝ) (h : ℕ) (hC : C.card ≤ 2 ^ h) (k : ℕ) (q u t : ℝ) (htq : 2 * t + 4 * u ≤ q) :
    ∑ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
      ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u), μ ω ≤
    (h + 1) * exp (-k) + ∑ α, ∑ x, ∑ y,
      law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
        (exp (log √((d₁ : ℝ) * d₂) - log lam -
          (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
        (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : L × R × S → ℝ, ∀ s, φ s =
      √(law μ (fun ω => (A ω, X ω)) (s.2.2, s.1)) * √(law μ (fun ω => (A ω, Y ω)) (s.2.2, s.2.1)) *
        (if ∃ r ∈ C, q - pairDensity μ A Y s.2.2 s.2.1 - 2 * u ≤ r ∧
          r ≤ pairDensity μ A X s.2.2 s.1 + 2 * u then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hφnn : ∀ s, 0 ≤ φ s := fun s => by
    rw [hφ]
    refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
    split_ifs <;> norm_num
  have hc0 : 0 < exp (-(k : ℝ)) / lam := div_pos (exp_pos _) hlam
  have step1 : ∀ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
      ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
        r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u),
      μ ω ≤ exp (-(k : ℝ)) / lam * (μ ω * (φ (X ω, Y ω, A ω) /
        law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω))) := by
    intro ω hω
    rw [mem_filter] at hω
    obtain ⟨-, h0, hk, hcut⟩ := hω
    have hexp := exp_geometricRatio hlam hμ.1 h0 (X := X) (Y := Y) (A := A)
    have h1 : 1 ≤ exp (geometricRatio μ X Y A lam ω + -(k : ℝ)) := one_le_exp (by linarith)
    rw [exp_add, hexp] at h1
    rw [hφ]
    simp only
    rw [ite_eq_left hcut, mul_one]
    calc μ ω = μ ω * 1 := (mul_one _).symm
      _ ≤ μ ω * (√(law μ (fun ω => (A ω, X ω)) (A ω, X ω)) *
          √(law μ (fun ω => (A ω, Y ω)) (A ω, Y ω)) /
          (law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω) * lam) * exp (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 h0.le
      _ = _ := by ring
  have step3 : ∑ s ∈ supportImage μ (fun ω => (X ω, Y ω, A ω)), φ s ≤
      ∑ s : L × R × S, biadjacency E s.1 s.2.1 * φ s := by
    calc ∑ s ∈ supportImage μ (fun ω => (X ω, Y ω, A ω)), φ s =
          ∑ s ∈ supportImage μ (fun ω => (X ω, Y ω, A ω)), biadjacency E s.1 s.2.1 * φ s :=
          sum_congr rfl fun s hs => by
            obtain ⟨ω, hω, rfl⟩ := mem_supportImage.1 hs
            dsimp only
            rw [biadjacency_apply, ite_eq_left (hE.edge hμ.1 hω), one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ =>
          mul_nonneg (biadjacency_nonneg E _ _) (hφnn s)
  have step4 : ∑ s : L × R × S, biadjacency E s.1 s.2.1 * φ s =
      ∑ α, ∑ x, ∑ y, biadjacency E x y * φ (x, y, α) := by
    calc ∑ s : L × R × S, biadjacency E s.1 s.2.1 * φ s =
          ∑ x, ∑ y, ∑ α, biadjacency E x y * φ (x, y, α) := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]
      _ = ∑ x, ∑ α, ∑ y, biadjacency E x y * φ (x, y, α) := sum_congr rfl fun x _ => sum_comm
      _ = _ := sum_comm
  have step5 : ∀ α, exp (-(k : ℝ)) / lam * ∑ x, ∑ y, biadjacency E x y * φ (x, y, α) ≤
      (h + 1) * exp (-(k : ℝ)) * law μ A α + ∑ x, ∑ y,
        law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
          (exp (log √((d₁ : ℝ) * d₂) - log lam -
            (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
          (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) := by
    intro α
    have hT : 0 ≤ ∑ x, ∑ y,
        law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
          (exp (log √((d₁ : ℝ) * d₂) - log lam -
            (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
          (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) := by
      refine sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (div_nonneg
        (mul_nonneg (law_nonneg hμ.1 _ _) (law_nonneg hμ.1 _ _)) (law_nonneg hμ.1 _ _))
        (mul_nonneg (exp_pos _).le ?_)
      split_ifs <;> norm_num
    rcases (law_nonneg hμ.1 A α).eq_or_lt with hA | hA
    · have hφ0 : ∀ x y, φ (x, y, α) = 0 := by
        intro x y
        have ha : law μ (fun ω => (A ω, X ω)) (α, x) = 0 :=
          le_antisymm ((law_pair_le_fst hμ.1 A X α x).trans hA.symm.le) (law_nonneg hμ.1 _ _)
        rw [hφ]
        simp only
        rw [ha, Real.sqrt_zero, zero_mul, zero_mul]
      simp only [hφ0, mul_zero, sum_const_zero]
      exact add_nonneg (mul_nonneg (by positivity) (law_nonneg hμ.1 _ _)) hT
    · have hc := sum_cut_le hb hμ hE hlam hS C h hC q u t htq α hA
      have hφx : ∀ x y, φ (x, y, α) = √(law μ (fun ω => (A ω, X ω)) (α, x)) *
          √(law μ (fun ω => (A ω, Y ω)) (α, y)) *
          (if ∃ r ∈ C, q - pairDensity μ A Y α y - 2 * u ≤ r ∧
            r ≤ pairDensity μ A X α x + 2 * u then 1 else 0) := fun x y => hφ _
      simp only [hφx]
      refine (mul_le_mul_of_nonneg_left hc hc0.le).trans (le_of_eq ?_)
      have e : ∀ x y, exp (-(k : ℝ)) * law μ A α *
          (law μ (fun ω => (A ω, X ω)) (α, x) / law μ A α *
            (law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α) *
            exp (log √((d₁ : ℝ) * d₂) - log lam -
              (pairDensity μ A X α x + pairDensity μ A Y α y) / 2) *
            (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) =
          law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
            (exp (log √((d₁ : ℝ) * d₂) - log lam -
              (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
            (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0)) := by
        intro x y
        rw [show log √((d₁ : ℝ) * d₂) - log lam -
            (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k =
            (log √((d₁ : ℝ) * d₂) - log lam -
            (pairDensity μ A X α x + pairDensity μ A Y α y) / 2) + -(k : ℝ) by ring, exp_add]
        field_simp
      rw [← sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
      simp only [← mul_sum]
      field_simp
  calc ∑ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
        ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
          r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u), μ ω
      ≤ ∑ ω ∈ univ.filter (fun ω => 0 < μ ω ∧ (k : ℝ) ≤ geometricRatio μ X Y A lam ω ∧
        ∃ r ∈ C, q - pairDensity μ A Y (A ω) (Y ω) - 2 * u ≤ r ∧
          r ≤ pairDensity μ A X (A ω) (X ω) + 2 * u),
          exp (-(k : ℝ)) / lam * (μ ω * (φ (X ω, Y ω, A ω) /
            law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω))) := sum_le_sum step1
    _ ≤ ∑ ω, exp (-(k : ℝ)) / lam * (μ ω * (φ (X ω, Y ω, A ω) /
            law μ (fun ω => (X ω, Y ω, A ω)) (X ω, Y ω, A ω))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          mul_nonneg hc0.le (mul_nonneg (hμ.1 ω) (div_nonneg (hφnn _) (law_nonneg hμ.1 _ _)))
    _ = exp (-(k : ℝ)) / lam * ∑ s ∈ supportImage μ (fun ω => (X ω, Y ω, A ω)), φ s := by
        rw [← mul_sum, sum_mul_div_law hμ.1 (fun ω => (X ω, Y ω, A ω)) φ]
    _ ≤ exp (-(k : ℝ)) / lam * ∑ s : L × R × S, biadjacency E s.1 s.2.1 * φ s :=
        mul_le_mul_of_nonneg_left step3 hc0.le
    _ = ∑ α, exp (-(k : ℝ)) / lam * ∑ x, ∑ y, biadjacency E x y * φ (x, y, α) := by
        rw [step4, mul_sum]
    _ ≤ ∑ α, ((h + 1) * exp (-(k : ℝ)) * law μ A α + ∑ x, ∑ y,
        law μ (fun ω => (A ω, X ω)) (α, x) * law μ (fun ω => (A ω, Y ω)) (α, y) / law μ A α *
          (exp (log √((d₁ : ℝ) * d₂) - log lam -
            (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 - k) *
          (if t ≤ (pairDensity μ A X α x + pairDensity μ A Y α y) / 2 then 1 else 0))) :=
        sum_le_sum fun α _ => step5 α
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_law_univ hμ A, mul_one]

end

end B0165
