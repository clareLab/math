module

public import B0165.Ingleton.Tail
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

theorem exp_seven_sub_exp_six : (613 : ℝ) ≤ exp 7 - exp 6 := by
  have he := Real.exp_one_gt_d9
  have h6 : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
  have h7 : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
  have h1 : (2.718 : ℝ) ≤ exp 1 := by linarith
  have h2 : (2.718 : ℝ) ^ 6 ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  rw [h6, h7, show exp 1 ^ 7 - exp 1 ^ 6 = exp 1 ^ 6 * (exp 1 - 1) by ring]
  calc (613 : ℝ) ≤ (2.718 : ℝ) ^ 6 * (2.718 - 1) := by norm_num
    _ ≤ exp 1 ^ 6 * (exp 1 - 1) := mul_le_mul h2 (by linarith) (by norm_num) (by positivity)

variable {Ω : Type} [Fintype Ω]

theorem sum_mul_le_of_tail {μ : Ω → ℝ} (hμ : IsLaw μ) (δ : Ω → ℝ) (G : ℝ)
    (htail : ∀ n : ℕ, 1 ≤ n →
      ∑ ω ∈ univ.filter (fun ω => G + 8 * (n : ℝ) < δ ω), μ ω ≤ 613 * exp (-(n : ℝ))) :
    ∑ ω, μ ω * δ ω ≤ G + 64 := by
  obtain ⟨Z, hZ⟩ : ∃ Z : Ω → ℝ, ∀ ω, Z ω = max (δ ω - G) 0 := ⟨_, fun _ => rfl⟩
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => by rw [hZ]; exact le_max_right _ _
  have hδZ : ∀ ω, δ ω ≤ G + Z ω := fun ω => by
    have := le_max_left (δ ω - G) 0
    rw [hZ]
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈∑ ω, Z ω⌉₊ + 7 := ⟨_, rfl⟩
  have hN7 : 7 ≤ N := by omega
  have hZN : ∀ ω, Z ω ≤ 8 * N := fun ω => by
    have h1 : Z ω ≤ ∑ ω, Z ω := single_le_sum (fun ω _ => hZ0 ω) (mem_univ ω)
    have h2 := Nat.le_ceil (∑ ω, Z ω)
    have h3 : (N : ℝ) = ⌈∑ ω, Z ω⌉₊ + 7 := by rw [hN]; push_cast; ring
    have := hZ0 ω
    nlinarith
  have hpt : ∀ ω, Z ω ≤ 8 * ∑ n ∈ range N, (if 8 * (n : ℝ) < Z ω then (1 : ℝ) else 0) := by
    intro ω
    have hc : ⌈Z ω / 8⌉₊ ≤ N := Nat.ceil_le.2 (by have := hZN ω; linarith)
    have hsub : range ⌈Z ω / 8⌉₊ ⊆ (range N).filter (fun n => 8 * (n : ℝ) < Z ω) := by
      intro n hn
      rw [mem_range] at hn
      rw [mem_filter, mem_range]
      refine ⟨lt_of_lt_of_le hn hc, ?_⟩
      have := Nat.lt_ceil.1 hn
      linarith
    rw [sum_boole]
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    have h1 : Z ω / 8 ≤ ⌈Z ω / 8⌉₊ := Nat.le_ceil _
    have h2 : (⌈Z ω / 8⌉₊ : ℝ) ≤
        (((range N).filter (fun n : ℕ => 8 * (n : ℝ) < Z ω)).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have e : ∀ n : ℕ, ∑ ω, μ ω * (if 8 * (n : ℝ) < Z ω then (1 : ℝ) else 0) =
      ∑ ω ∈ univ.filter (fun ω => 8 * (n : ℝ) < Z ω), μ ω := fun n => by
    rw [sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
  set x := exp (-1 : ℝ) with hx
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx1 : x < 1 := by
    rw [hx, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by norm_num)
  have hP : ∀ n ∈ range N, ∑ ω ∈ univ.filter (fun ω => 8 * (n : ℝ) < Z ω), μ ω ≤
      if n < 7 then 1 else 613 * x ^ n := by
    intro n _
    split_ifs with h7
    · calc _ ≤ ∑ ω, μ ω :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hμ.1 ω
        _ = 1 := hμ.2
    · have hn1 : 1 ≤ n := by omega
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have ef : univ.filter (fun ω => 8 * (n : ℝ) < Z ω) =
          univ.filter (fun ω => G + 8 * (n : ℝ) < δ ω) := by
        ext ω
        simp only [mem_filter, mem_univ, true_and, hZ]
        constructor
        · intro h
          rcases le_total (δ ω - G) 0 with h' | h'
          · rw [max_eq_right h'] at h
            linarith
          · rw [max_eq_left h'] at h
            linarith
        · intro h
          have := le_max_left (δ ω - G) 0
          linarith
      rw [ef]
      refine (htail n hn1).trans (le_of_eq ?_)
      rw [hx, ← exp_nat_mul, show (n : ℝ) * -1 = -(n : ℝ) by ring]
  have hsumP : ∑ n ∈ range N, (if n < 7 then (1 : ℝ) else 613 * x ^ n) ≤
      7 + 613 * (x ^ 7 / (1 - x)) := by
    rw [← sum_range_add_sum_Ico _ hN7]
    have s1 : ∑ n ∈ range 7, (if n < 7 then (1 : ℝ) else 613 * x ^ n) = 7 := by
      rw [sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn)]
      simp
    have s2 : ∑ n ∈ Ico 7 N, (if n < 7 then (1 : ℝ) else 613 * x ^ n) =
        613 * ∑ n ∈ Ico 7 N, x ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_right (show ¬ n < 7 by have := (mem_Ico.1 hn).1; omega)]
    rw [s1, s2]
    have := geom_sum_Ico_le_of_lt_one (m := 7) (n := N) hx0 hx1
    linarith
  have key : 613 * (x ^ 7 / (1 - x)) ≤ 1 := by
    have k1 : x ^ 7 * exp 7 = 1 := by
      rw [hx, ← exp_nat_mul, ← exp_add]
      norm_num
    have k2 : x * exp 7 = exp 6 := by
      rw [hx, ← exp_add]
      norm_num
    have h7pos := exp_pos (7 : ℝ)
    have h613 := exp_seven_sub_exp_six
    rw [mul_div_assoc', div_le_one (by linarith)]
    nlinarith
  calc ∑ ω, μ ω * δ ω ≤ ∑ ω, μ ω * (G + Z ω) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hδZ ω) (hμ.1 ω)
    _ = G + ∑ ω, μ ω * Z ω := by
        rw [show (∑ ω, μ ω * (G + Z ω)) = G * ∑ ω, μ ω + ∑ ω, μ ω * Z ω by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          ring, hμ.2, mul_one]
    _ ≤ G + ∑ ω, μ ω * (8 * ∑ n ∈ range N, (if 8 * (n : ℝ) < Z ω then (1 : ℝ) else 0)) :=
        add_le_add le_rfl (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hμ.1 ω))
    _ = G + 8 * ∑ n ∈ range N, ∑ ω, μ ω * (if 8 * (n : ℝ) < Z ω then (1 : ℝ) else 0) := by
        congr 1
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        ring
    _ = G + 8 * ∑ n ∈ range N, ∑ ω ∈ univ.filter (fun ω => 8 * (n : ℝ) < Z ω), μ ω := by
        simp only [e]
    _ ≤ G + 8 * ∑ n ∈ range N, (if n < 7 then (1 : ℝ) else 613 * x ^ n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum hP) (by norm_num))
    _ ≤ G + 8 * (7 + 613 * (x ^ 7 / (1 - x))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsumP (by norm_num))
    _ ≤ G + 64 := by linarith

variable {L R S T S' : Type} [Fintype L] [Fintype R]

omit [Fintype L] [Fintype R] in
theorem ingletonDeficit_comm {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → L) (Y : Ω → R)
    (A : Ω → S) (B : Ω → T) : ingletonDeficit μ X Y B A = ingletonDeficit μ X Y A B := by
  unfold ingletonDeficit
  rw [mutualInfo_comm hμ B A]
  ring

omit [Fintype L] [Fintype R] in
theorem ingletonDeficit_relabel {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω) (X : Ω → L) (Y : Ω → R)
    (A : Ω → S) (A' : Ω → S') (B : Ω → T) (hA : ∀ ω ω', A' ω = A' ω' ↔ A ω = A ω') :
    ingletonDeficit μ X Y A B = ingletonDeficit μ X Y A' B := by
  unfold ingletonDeficit mutualInfo condMutualInfo
  have cX : entropy μ (fun ω => (X ω, A ω)) = entropy μ (fun ω => (X ω, A' ω)) :=
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, hA]
  have cY : entropy μ (fun ω => (Y ω, A ω)) = entropy μ (fun ω => (Y ω, A' ω)) :=
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, hA]
  have c3 : entropy μ (fun ω => (X ω, Y ω, A ω)) = entropy μ (fun ω => (X ω, Y ω, A' ω)) :=
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, hA]
  have c1 : entropy μ A = entropy μ A' := entropy_congr hμ fun ω ω' _ _ => (hA ω ω').symm
  have cAB : entropy μ (fun ω => (A ω, B ω)) = entropy μ (fun ω => (A' ω, B ω)) :=
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq, hA]
  rw [cX, cY, c3, c1, cAB]

theorem ingletonDeficit_le_of_bound [Fintype S] [Fintype T] {E : L → R → Prop} {d₁ d₂ : ℕ}
    (hb : IsBiregular E d₁ d₂) {μ : Ω → ℝ} {X : Ω → L} {Y : Ω → R} (A : Ω → S) (B : Ω → T)
    (hμ : IsLaw μ) (hE : IsUniformEdge E μ X Y) {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ (f : L → ℝ) (g : R → ℝ),
      |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤ lam * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2)) :
    ingletonDeficit μ X Y A B ≤ max 0 (2 * log lam - log √((d₁ : ℝ) * d₂)) + 64 := by
  rw [ingletonDeficit_eq_sum hμ.1]
  exact sum_mul_le_of_tail hμ _ _ fun n hn =>
    sum_tail_le hb hμ hE hlam hS (by exact_mod_cast hn)

theorem max_zero_log_le {x : ℝ} (hx : 0 ≤ x) : max 0 (log x) ≤ log (max 1 x) := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, log_one]
    exact max_le le_rfl (log_nonpos hx h)
  · rw [max_eq_right h]
    exact max_le (log_nonneg h) le_rfl

theorem spectral_ingleton_constant_error : SpectralIngletonConstantError := by
  intro L R _ _ E d₁ d₂ hb Ω S T _ μ X Y A B hμ hE
  suffices h : ingletonDeficit μ X Y A B ≤
      max 0 (log (singularValue E 1 ^ 2 / singularValue E 0)) + 64 by
    have := max_zero_log_le (x := singularValue E 1 ^ 2 / singularValue E 0)
      (div_nonneg (sq_nonneg _) ((gramMap E).singularValues_nonneg 0))
    linarith
  obtain ⟨A', hA'⟩ : ∃ A' : Ω → Finset Ω, ∀ ω, A' ω = univ.filter (fun ω' => A ω' = A ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Ω → Finset Ω, ∀ ω, B' ω = univ.filter (fun ω' => B ω' = B ω) :=
    ⟨_, fun _ => rfl⟩
  have hA : ∀ ω ω', A' ω = A' ω' ↔ A ω = A ω' := by
    intro ω ω'
    constructor
    · intro h
      have h1 : ω ∈ A' ω := by rw [hA']; simp
      rw [h, hA'] at h1
      simpa using h1
    · intro h
      rw [hA', hA', h]
  have hB : ∀ ω ω', B' ω = B' ω' ↔ B ω = B ω' := by
    intro ω ω'
    constructor
    · intro h
      have h1 : ω ∈ B' ω := by rw [hB']; simp
      rw [h, hB'] at h1
      simpa using h1
    · intro h
      rw [hB', hB', h]
  rw [ingletonDeficit_relabel hμ.1 X Y A A' B hA, ingletonDeficit_comm hμ.1 X Y B A',
    ingletonDeficit_relabel hμ.1 X Y B B' A' hB, ingletonDeficit_comm hμ.1 X Y A' B']
  obtain ⟨ω₀, -⟩ := exists_pos_of_isLaw hμ
  have : Nonempty L := ⟨X ω₀⟩
  obtain ⟨-, -, hd₁, hd₂, -⟩ := hE.pos_facts hb hμ
  have hs0 : 0 ≤ singularValue E 0 := by
    rw [singularValue_eq]
    exact (gramMap E).singularValues_nonneg 0
  have hs1 : 0 ≤ singularValue E 1 := by
    rw [singularValue_eq]
    exact (gramMap E).singularValues_nonneg 1
  have hσ0 : singularValue E 0 = √((d₁ : ℝ) * d₂) := by
    rw [← Real.sqrt_sq hs0, singularValue_zero_sq hb]
  have hl1 : 0 < √((d₁ : ℝ) * d₂) := Real.sqrt_pos.2 (by positivity)
  rcases hs1.eq_or_lt with h0 | hpos
  · have hl : 0 < √(√((d₁ : ℝ) * d₂)) := Real.sqrt_pos.2 hl1
    have hS : ∀ (f : L → ℝ) (g : R → ℝ), |∑ x, ∑ y, centered E d₂ x y * f x * g y| ≤
        √(√((d₁ : ℝ) * d₂)) * √(∑ x, f x ^ 2) * √(∑ y, g y ^ 2) := by
      intro f g
      refine (abs_sum_centered_le hb f g).trans ?_
      rw [← h0, zero_mul, zero_mul]
      positivity
    have h := ingletonDeficit_le_of_bound hb A' B' hμ hE hl hS
    rw [Real.log_sqrt hl1.le, show 2 * (log √((d₁ : ℝ) * d₂) / 2) - log √((d₁ : ℝ) * d₂) = 0 by
      ring] at h
    rw [← h0]
    simpa using h
  · have h := ingletonDeficit_le_of_bound hb A' B' hμ hE hpos (abs_sum_centered_le hb)
    rw [hσ0, Real.log_div (pow_ne_zero 2 hpos.ne') hl1.ne', Real.log_pow]
    push_cast
    exact h

end

end B0165
