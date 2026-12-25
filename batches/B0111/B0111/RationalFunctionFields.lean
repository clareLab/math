module

public import B0111.Construction
public import B0111.MonicIrreducible

@[expose] public section

noncomputable section

namespace B0111

open Complex Finset Polynomial
open scoped ComplexConjugate

theorem powerSum_one_neg_one (n : ℕ) : powerSum (1, -1) n = if 4 ∣ n then 4 else 0 := by
  have hI : I ^ n = I ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have hm : (-1 : ℂ) ^ n = (-1) ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
    norm_num
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [powerSum_eq, hI]
  simp only [one_pow, hm]
  interval_cases h : n % 4 <;> simp [Nat.dvd_iff_mod_eq_zero, h] <;> norm_num

theorem norm_powerSum_one_neg_one_le (n : ℕ) :
    ‖powerSum (1, -1) n‖ ≤ if 4 ∣ n then 4 else 0 := by
  rw [powerSum_one_neg_one]
  split_ifs <;> simp

variable (K : Type) [Field K] [Fintype K]

theorem card_placesOfDegree_le (d : ℕ) :
    ((placesOfDegree K d).card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ d := by
  rw [card_placesOfDegree]
  have : ((monicIrreducibleOfDegree K d).card : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by
    exact_mod_cast card_monicIrreducibleOfDegree_le K d
  have : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ d := by positivity
  linarith

theorem card_allPlacesOfDegree_le (d : ℕ) :
    ((allPlacesOfDegree K d).card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ d := by
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  unfold allPlacesOfDegree
  split_ifs with h
  · subst h
    rw [Finset.card_insertNone, card_placesOfDegree]
    have := card_monicIrreducibleOfDegree_le K 1
    have h' : ((monicIrreducibleOfDegree K 1).card : ℝ) + 1 ≤ 2 * (Fintype.card K : ℝ) := by
      have : ((monicIrreducibleOfDegree K 1).card : ℝ) ≤ Fintype.card K := by
        exact_mod_cast (pow_one (Fintype.card K)) ▸ this
      have : (2 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq
      linarith
    push_cast
    simpa using h'
  · rw [Finset.card_map]
    exact card_placesOfDegree_le K d

theorem deep_riemann_hypothesis_fails_at_finite_places :
    ∀ (K : Type) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
    ∃ (M : {P : K[X] // P.Monic ∧ Irreducible P} → Matrix (Fin 4) (Fin 4) ℂ) (L : ℂ → ℂ),
      (∀ P, M P ∈ Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ s, L s = (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun P => localFactor (M P) (q ^ P.1.natDegree) s) (L s)) ∧
      Differentiable ℂ L ∧
      (∀ s, (q : ℂ) ^ s * L s = (q : ℂ) ^ (1 - s) * L (1 - s)) ∧
      (∀ s, L (conj s) = conj (L s)) ∧
      (∀ s, L s = 0 ↔ ∃ k : ℤ, s = 3 / 4 + 2 * Real.pi * Complex.I * k / Real.log q ∨
        s = 1 / 4 + 2 * Real.pi * Complex.I * k / Real.log q) ∧
      (∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
        HasProd (fun P => localFactor (M P ^ 2) (q ^ P.1.natDegree) s) (L₂ s) ∧ L₂ s ≠ 0) ∧
      (∀ x : ℝ, (q : ℝ) ≤ x →
        ‖partialEulerProduct q (fun P => P.1.natDegree) M (1 / 2) x‖ ≤
          Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
            ⌊Real.log x / Real.log q⌋₊)) ∧
      ∀ r : ℂ, Filter.Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun P => P.1.natDegree) M (1 / 2) x) Filter.atTop (nhds 0) ∧
        ∀ C : ℂ, C ≠ 0 → ¬ Filter.Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun P => P.1.natDegree) M (1 / 2) x) Filter.atTop (nhds C) := by
  intro K _ _ q hqK
  subst hqK
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ d, F d = (monicIrreducibleOfDegree K d).card :=
    ⟨_, fun _ => rfl⟩
  have hFsum : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = Fintype.card K ^ n := fun n hn => by
    simp only [hF]
    exact sum_divisors_mul_card_monicIrreducibleOfDegree K hn
  have hc : ∀ n, 0 < n → ∑ d ∈ n.divisors, ∑ v ∈ placesOfDegree K d, (d : ℂ) *
      powerSum (pairSequence (Fintype.card K) F (fun _ => 0) v.1.natDegree) (n / d) =
        -inverseRootPowerSum (Fintype.card K) n := by
    intro n hn
    have hin : ∀ d, ∑ v ∈ placesOfDegree K d, (d : ℂ) *
        powerSum (pairSequence (Fintype.card K) F (fun _ => 0) v.1.natDegree) (n / d) =
          (d : ℂ) * F d * powerSum (pairSequence (Fintype.card K) F (fun _ => 0) d) (n / d) := by
      intro d
      rw [sum_congr rfl fun v hv => by rw [(mem_placesOfDegree K v d).1 hv], sum_const,
        nsmul_eq_mul, card_placesOfDegree, ← hF]
      ring
    rw [sum_congr rfl fun d _ => hin d]
    have := pairSequence_powerSum hq hFsum (e := fun _ => 0)
      (fun n => by simp only [norm_zero]; split_ifs <;> norm_num) hn
    rw [add_zero] at this
    exact this
  have h := deep_riemann_hypothesis_fails_of_sum_powerSum (deg := fun P => P.1.natDegree)
    (places := placesOfDegree K) (q := Fintype.card K)
    (pair := fun P => pairSequence (Fintype.card K) F (fun _ => 0) P.1.natDegree)
    (mem_placesOfDegree K) (fun P => Irreducible.natDegree_pos P.2.2) hq
    (card_placesOfDegree_le K) (fun _ => norm_pairSequence_fst _ _ _ _)
    (fun _ => norm_pairSequence_snd _ _ _ _) hc
  exact h

theorem deep_riemann_hypothesis_fails_at_all_places :
    ∀ (K : Type) [Field K] [Fintype K] (q : ℕ), Fintype.card K = q →
    ∃ (M : Option {P : K[X] // P.Monic ∧ Irreducible P} → Matrix (Fin 4) (Fin 4) ℂ)
      (L : ℂ → ℂ),
      (∀ v, M v ∈ Matrix.unitaryGroup (Fin 4) ℂ) ∧
      (∀ s, L s = (1 - (q : ℂ) ^ (3 / 4 - s)) * (1 - (q : ℂ) ^ (1 / 4 - s))) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v => localFactor (M v) (q ^ v.elim 1 fun P => P.1.natDegree) s) (L s)) ∧
      Differentiable ℂ L ∧
      (∀ s, (q : ℂ) ^ s * L s = (q : ℂ) ^ (1 - s) * L (1 - s)) ∧
      (∀ s, L (conj s) = conj (L s)) ∧
      (∀ s, L s = 0 ↔ ∃ k : ℤ, s = 3 / 4 + 2 * Real.pi * Complex.I * k / Real.log q ∨
        s = 1 / 4 + 2 * Real.pi * Complex.I * k / Real.log q) ∧
      (∃ L₂ : ℂ → ℂ, DifferentiableOn ℂ L₂ {s | 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 / 2 < s.re →
        HasProd (fun v => localFactor (M v ^ 2) (q ^ v.elim 1 fun P => P.1.natDegree) s)
          (L₂ s) ∧ L₂ s ≠ 0) ∧
      (∀ x : ℝ, (q : ℝ) ≤ x →
        ‖partialEulerProduct q (fun v => v.elim 1 fun P => P.1.natDegree) M (1 / 2) x‖ ≤
          Real.exp (61 - (q : ℝ) ^ ((⌊Real.log x / Real.log q⌋₊ : ℝ) / 4) /
            ⌊Real.log x / Real.log q⌋₊)) ∧
      ∀ r : ℂ, Filter.Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun v => v.elim 1 fun P => P.1.natDegree) M (1 / 2) x)
          Filter.atTop (nhds 0) ∧
        ∀ C : ℂ, C ≠ 0 → ¬ Filter.Tendsto (fun x : ℝ => (Real.log x : ℂ) ^ r *
          partialEulerProduct q (fun v => v.elim 1 fun P => P.1.natDegree) M (1 / 2) x)
          Filter.atTop (nhds C) := by
  intro K _ _ q hqK
  subst hqK
  classical
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ d, F d = (monicIrreducibleOfDegree K d).card :=
    ⟨_, fun _ => rfl⟩
  have hFsum : ∀ n, 0 < n → ∑ d ∈ n.divisors, d * F d = Fintype.card K ^ n := fun n hn => by
    simp only [hF]
    exact sum_divisors_mul_card_monicIrreducibleOfDegree K hn
  have h1 : ∀ v : Option {P : K[X] // P.Monic ∧ Irreducible P}, ‖(v.elim ((1 : ℂ), (-1 : ℂ))
      fun P => pairSequence (Fintype.card K) F (fun n => powerSum (1, -1) n)
        P.1.natDegree).1‖ = 1 := by
    rintro (_ | P)
    · show ‖(1 : ℂ)‖ = 1
      exact norm_one
    · exact norm_pairSequence_fst _ _ _ _
  have h2 : ∀ v : Option {P : K[X] // P.Monic ∧ Irreducible P}, ‖(v.elim ((1 : ℂ), (-1 : ℂ))
      fun P => pairSequence (Fintype.card K) F (fun n => powerSum (1, -1) n)
        P.1.natDegree).2‖ = 1 := by
    rintro (_ | P)
    · show ‖(-1 : ℂ)‖ = 1
      rw [norm_neg, norm_one]
    · exact norm_pairSequence_snd _ _ _ _
  have hpos : ∀ v : Option {P : K[X] // P.Monic ∧ Irreducible P},
      0 < v.elim 1 fun P => P.1.natDegree := by
    rintro (_ | P)
    · exact Nat.one_pos
    · exact Irreducible.natDegree_pos P.2.2
  have hc : ∀ n, 0 < n → ∑ d ∈ n.divisors, ∑ v ∈ allPlacesOfDegree K d, (d : ℂ) *
      powerSum (v.elim ((1 : ℂ), (-1 : ℂ)) fun P => pairSequence (Fintype.card K) F
        (fun n => powerSum (1, -1) n) P.1.natDegree) (n / d) =
          -inverseRootPowerSum (Fintype.card K) n := by
    intro n hn
    have hin : ∀ d, ∑ v ∈ allPlacesOfDegree K d, (d : ℂ) *
        powerSum (v.elim ((1 : ℂ), (-1 : ℂ)) fun P => pairSequence (Fintype.card K) F
          (fun n => powerSum (1, -1) n) P.1.natDegree) (n / d) =
        (if d = 1 then powerSum (1, -1) n else 0) + (d : ℂ) * F d *
          powerSum (pairSequence (Fintype.card K) F (fun n => powerSum (1, -1) n) d) (n / d) := by
      intro d
      have hs : ∑ P ∈ placesOfDegree K d, (d : ℂ) * powerSum (pairSequence (Fintype.card K) F
          (fun n => powerSum (1, -1) n) P.1.natDegree) (n / d) = (d : ℂ) * F d *
            powerSum (pairSequence (Fintype.card K) F (fun n => powerSum (1, -1) n) d) (n / d) := by
        rw [sum_congr rfl fun P hP => by rw [(mem_placesOfDegree K P d).1 hP], sum_const,
          nsmul_eq_mul, card_placesOfDegree, ← hF]
        ring
      unfold allPlacesOfDegree
      split_ifs with h
      · subst h
        rw [Finset.sum_insertNone]
        simp only [Option.elim_none, Option.elim_some]
        rw [hs]
        simp
      · rw [Finset.sum_map]
        simpa using hs
    rw [sum_congr rfl fun d _ => hin d, sum_add_distrib, Finset.sum_ite_eq']
    simp only [Nat.one_mem_divisors.2 hn.ne', ↓reduceIte]
    rw [add_comm]
    exact pairSequence_powerSum hq hFsum (fun n => norm_powerSum_one_neg_one_le n) hn
  have h := deep_riemann_hypothesis_fails_of_sum_powerSum
    (deg := fun v => v.elim 1 fun P => P.1.natDegree)
    (places := allPlacesOfDegree K) (q := Fintype.card K)
    (pair := fun v => v.elim ((1 : ℂ), (-1 : ℂ)) fun P => pairSequence (Fintype.card K) F
      (fun n => powerSum (1, -1) n) P.1.natDegree)
    (mem_allPlacesOfDegree K) hpos hq (card_allPlacesOfDegree_le K) h1 h2 hc
  exact h

theorem deep_riemann_hypothesis_fails_over_rational_function_fields :
    Statements.DeepRiemannHypothesisFailsOverRationalFunctionFields := by
  intro K _ _ q hq
  obtain ⟨M, L, hM, hL, hprod, -, hfe, -, -, hsq, hbound, hlim⟩ :=
    deep_riemann_hypothesis_fails_at_all_places K q hq
  obtain ⟨M', L', hM', hL', hprod', -, hfe', -, -, hsq', hbound', hlim'⟩ :=
    deep_riemann_hypothesis_fails_at_finite_places K q hq
  exact ⟨⟨M, L, hM, hL, hprod, hfe, hsq, hbound, fun r => (hlim r).1⟩,
    M', L', hM', hL', hprod', hfe', hsq', hbound', fun r => (hlim' r).1⟩

end B0111
