module

public import B0101.Statements.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace B0101

open Finset ArithmeticFunction

noncomputable def summatoryMoebiusConvolution (B : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 B, ∑ d ∈ n.divisorsAntidiagonal, (moebius d.1 : ℝ) * φ d.2

theorem summatoryMoebiusConvolution_gcd {B m : ℕ} (hm : m ∈ Icc 1 B) (g : ℕ → ℝ) :
    summatoryMoebiusConvolution B (fun q => g (Nat.gcd m q)) = g m := by
  obtain ⟨hm1, hmB⟩ := mem_Icc.1 hm
  let h : ℕ → ℝ := fun n => ∑ d ∈ n.divisorsAntidiagonal, (moebius d.1 : ℝ) * g d.2
  have hg : ∀ n > 0, ∑ i ∈ n.divisors, h i = g n :=
    (sum_eq_iff_sum_mul_moebius_eq (f := h) (g := g)).2 (fun n _ => rfl)
  let H : ℕ → ℝ := fun e => if e ∣ m then h e else 0
  have hGH : ∀ n > 0, ∑ i ∈ n.divisors, H i = g (Nat.gcd m n) := by
    intro n hn
    rw [← sum_filter]
    have e : {i ∈ n.divisors | i ∣ m} = (Nat.gcd m n).divisors := by
      ext i
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h3, h1⟩, (Nat.gcd_pos_of_pos_left n hm1).ne'⟩
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨⟨h2, hn.ne'⟩, h1⟩
    rw [e, hg _ (Nat.gcd_pos_of_pos_left n hm1)]
  have hinv := (sum_eq_iff_sum_mul_moebius_eq (f := H) (g := fun n => g (Nat.gcd m n))).1 hGH
  rw [summatoryMoebiusConvolution]
  rw [sum_congr rfl fun n hn => hinv n (mem_Icc.1 hn).1]
  rw [← hg m hm1, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext n
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd hm1 h
    have := Nat.pos_of_dvd_of_pos h hm1
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem abs_summatoryMoebiusConvolution_le {B : ℕ} {φ : ℕ → ℝ} {M : ℝ}
    (hφ : ∀ q ∈ Icc 1 B, |φ q| ≤ M) : |summatoryMoebiusConvolution B φ| ≤ (B : ℝ) ^ 2 * M := by
  have hM : ∀ n ∈ Icc 1 B, |∑ d ∈ n.divisorsAntidiagonal, (moebius d.1 : ℝ) * φ d.2| ≤ B * M := by
    intro n hn
    obtain ⟨hn1, hnB⟩ := mem_Icc.1 hn
    have hterm : ∀ d ∈ n.divisorsAntidiagonal, |(moebius d.1 : ℝ) * φ d.2| ≤ M := by
      intro d hd
      rw [Nat.mem_divisorsAntidiagonal] at hd
      have h2 : d.2 ∈ Icc 1 B := by
        have hd2 : d.2 ∣ n := ⟨d.1, by rw [← hd.1]; ring⟩
        have := Nat.le_of_dvd (by omega) hd2
        have := Nat.pos_of_dvd_of_pos hd2 (by omega)
        exact mem_Icc.2 ⟨by omega, by omega⟩
      rw [abs_mul]
      have hμ : |(moebius d.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      calc |(moebius d.1 : ℝ)| * |φ d.2| ≤ 1 * M :=
            mul_le_mul hμ (hφ _ h2) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφ n hn)
    have hcard : (#n.divisorsAntidiagonal : ℝ) ≤ B := by
      rw [← Nat.map_div_right_divisors, card_map]
      exact_mod_cast (Nat.card_divisors_le_self n).trans hnB
    calc |∑ d ∈ n.divisorsAntidiagonal, (moebius d.1 : ℝ) * φ d.2|
        ≤ ∑ d ∈ n.divisorsAntidiagonal, |(moebius d.1 : ℝ) * φ d.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ n.divisorsAntidiagonal, M := sum_le_sum hterm
      _ = #n.divisorsAntidiagonal * M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ B * M := mul_le_mul_of_nonneg_right hcard hM0
  calc |summatoryMoebiusConvolution B φ|
      ≤ ∑ n ∈ Icc 1 B, |∑ d ∈ n.divisorsAntidiagonal, (moebius d.1 : ℝ) * φ d.2| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 B, (B : ℝ) * M := sum_le_sum hM
    _ = (B : ℝ) ^ 2 * M := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring

theorem summatoryMoebiusConvolution_sub (B : ℕ) (φ ψ : ℕ → ℝ) :
    summatoryMoebiusConvolution B (fun q => φ q - ψ q) =
      summatoryMoebiusConvolution B φ - summatoryMoebiusConvolution B ψ := by
  simp only [summatoryMoebiusConvolution, mul_sub, sum_sub_distrib]

theorem summatoryMoebiusConvolution_add (B : ℕ) (φ ψ : ℕ → ℝ) :
    summatoryMoebiusConvolution B (fun q => φ q + ψ q) =
      summatoryMoebiusConvolution B φ + summatoryMoebiusConvolution B ψ := by
  simp only [summatoryMoebiusConvolution, mul_add, sum_add_distrib]

theorem summatoryMoebiusConvolution_mul (B : ℕ) (c : ℝ) (φ : ℕ → ℝ) :
    summatoryMoebiusConvolution B (fun q => c * φ q) = c * summatoryMoebiusConvolution B φ := by
  simp only [summatoryMoebiusConvolution, mul_sum]
  exact sum_congr rfl fun n _ => sum_congr rfl fun d _ => by ring

theorem summatoryMoebiusConvolution_sum {ι : Type*} (B : ℕ) (s : Finset ι) (φ : ι → ℕ → ℝ) :
    summatoryMoebiusConvolution B (fun q => ∑ j ∈ s, φ j q) =
      ∑ j ∈ s, summatoryMoebiusConvolution B (φ j) := by
  simp only [summatoryMoebiusConvolution, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_comm

noncomputable def normalizedClassSum {ι : Type*} [Fintype ι] (x : ι → ℕ) (J : ℕ → ℝ)
    (v : ι → ℝ) (m : ℕ) (i : ι) : ℝ :=
  J m * ∑ k with x k ≡ x i [MOD m], v k

theorem sum_mul_eq_sum_mul_div {ι : Type*} [Fintype ι] (x : ι → ℕ) (q : ℕ) (v w F : ι → ℝ)
    (hF : ∀ a b, x a ≡ x b [MOD q] → F a = F b)
    (hW : ∀ a, ∑ c with x c ≡ x a [MOD q], w c ≠ 0) :
    ∑ a, v a * F a = ∑ a, F a * w a *
      ((∑ c with x c ≡ x a [MOD q], v c) / ∑ c with x c ≡ x a [MOD q], w c) := by
  have hWeq : ∀ a b, x a ≡ x b [MOD q] →
      ∑ c with x c ≡ x a [MOD q], w c = ∑ c with x c ≡ x b [MOD q], w c := by
    intro a b h
    refine sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hc => hc.trans h, fun hc => hc.trans h.symm⟩
  symm
  calc ∑ a, F a * w a * ((∑ c with x c ≡ x a [MOD q], v c) / ∑ c with x c ≡ x a [MOD q], w c)
      = ∑ a, ∑ b with x b ≡ x a [MOD q],
          F a * w a / (∑ c with x c ≡ x a [MOD q], w c) * v b := by
        refine sum_congr rfl fun a _ => ?_
        rw [div_eq_mul_inv, sum_mul, mul_sum]
        exact sum_congr rfl fun b _ => by ring
    _ = ∑ b, ∑ a with x a ≡ x b [MOD q],
          F a * w a / (∑ c with x c ≡ x a [MOD q], w c) * v b := by
        refine sum_comm' fun a b => ?_
        simp only [mem_filter, mem_univ, true_and, and_true]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
    _ = ∑ b, v b * F b := by
        refine sum_congr rfl fun b _ => ?_
        have e : ∀ a ∈ ({a | x a ≡ x b [MOD q]} : Finset ι),
            F a * w a / (∑ c with x c ≡ x a [MOD q], w c) * v b =
              F b * v b / (∑ c with x c ≡ x b [MOD q], w c) * w a := by
          intro a ha
          have hab := (mem_filter.1 ha).2
          rw [hF a b hab, hWeq a b hab]
          ring
        rw [sum_congr rfl e, ← mul_sum, div_mul_cancel₀ _ (hW b)]
        ring

theorem exists_weight_perturbation :
    ∀ (ι : Type) [Fintype ι] (x : ι → ℕ) (J : ℕ → ℝ) (B : ℕ) (w u : ι → ℝ) (e : ℝ),
      (∀ i, 0 ≤ w i) → (∀ m ∈ Icc 1 B, 0 < J m) → 0 ≤ e → e ≤ 1 / 2 →
      6 * (B : ℝ) ^ 2 * e ≤ 1 →
      (∀ m ∈ Icc 1 B, ∀ i, |J m * ∑ k with x k ≡ x i [MOD m], w k - 1| ≤ e) →
      (∀ m ∈ Icc 1 B, ∀ q ∈ Icc 1 B, ∀ i j,
        |J m * J q * ∑ k with x k ≡ x i [MOD m] ∧ x k ≡ x j [MOD q], w k -
            (if x i ≡ x j [MOD Nat.gcd m q] then J (Nat.gcd m q) else 0)| ≤
          e * (if x i ≡ x j [MOD Nat.gcd m q] then J (Nat.gcd m q) else 0)) →
      (∀ m ∈ Icc 1 B, ∀ i, |J m * ∑ k with x k ≡ x i [MOD m], u k - 1| ≤ e) →
      ∃ f : ι → ℝ, (∀ i, |f i| ≤ 4 * (B : ℝ) ^ 2 * e) ∧
        ∀ m ∈ Icc 1 B, ∀ i,
          ∑ k with x k ≡ x i [MOD m], w k * (1 + f k) = ∑ k with x k ≡ x i [MOD m], u k := by
  intro ι _ x J B w u e hw hJ he0 he1 hsmall hone htwo hu
  set C : (ι → ℝ) → ℕ → ι → ℝ := fun v m i => normalizedClassSum x J v m i with hCdef
  set A : (ι → ℝ) → ι → ℝ := fun v k => w k * summatoryMoebiusConvolution B (fun q => C v q k)
    with hAdef
  have hC_add : ∀ v v' m i, C (v + v') m i = C v m i + C v' m i := by
    intro v v' m i
    simp only [hCdef, normalizedClassSum, Pi.add_apply, sum_add_distrib, mul_add]
  have hC_smul : ∀ (c : ℝ) v m i, C (c • v) m i = c * C v m i := by
    intro c v m i
    simp only [hCdef, normalizedClassSum, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring
  have hC_sub : ∀ v v' m i, C (v - v') m i = C v m i - C v' m i := by
    intro v v' m i
    simp only [hCdef, normalizedClassSum, Pi.sub_apply, sum_sub_distrib, mul_sub]
  have hB2e : 3 * (B : ℝ) ^ 2 * e ≤ 1 / 2 := by linarith
  have hR3 : ∀ (v : ι → ℝ) (K : ℝ), (∀ m ∈ Icc 1 B, ∀ i, |C v m i| ≤ K) →
      ∀ m ∈ Icc 1 B, ∀ i, |C v m i - C (A v) m i| ≤ K / 2 := by
    intro v K hK m hm i
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK m hm i)
    obtain ⟨hm1, hmB⟩ := mem_Icc.1 hm
    let φ : ℕ → ℝ := fun q => C v (Nat.gcd m q) i -
      J m * ∑ j with x j ≡ x i [MOD m], w j * C v q j
    have hsplit : C v m i - C (A v) m i = summatoryMoebiusConvolution B φ := by
      have h1 : C v m i = summatoryMoebiusConvolution B (fun q => C v (Nat.gcd m q) i) :=
        (summatoryMoebiusConvolution_gcd hm (fun k => C v k i)).symm
      have h2 : C (A v) m i = summatoryMoebiusConvolution B
          (fun q => J m * ∑ j with x j ≡ x i [MOD m], w j * C v q j) := by
        rw [summatoryMoebiusConvolution_mul, summatoryMoebiusConvolution_sum]
        simp only [hCdef, hAdef, normalizedClassSum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [summatoryMoebiusConvolution_mul]
      rw [h1, h2, ← summatoryMoebiusConvolution_sub]
    have hφ : ∀ q ∈ Icc 1 B, |φ q| ≤ 3 * e * K := by
      intro q hq
      obtain ⟨hq1, hqB⟩ := mem_Icc.1 hq
      set g := Nat.gcd m q with hg
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left q hm1
      have hgB : g ≤ B := (Nat.le_of_dvd hm1 (Nat.gcd_dvd_left m q)).trans hmB
      have hgI : g ∈ Icc 1 B := mem_Icc.2 ⟨hg1, hgB⟩
      let κ : ι → ℝ := fun a => if x i ≡ x a [MOD g] then J g else 0
      let X : ι → ℝ := fun a =>
        J m * J q * ∑ k with x k ≡ x i [MOD m] ∧ x k ≡ x a [MOD q], w k
      have e1 : J m * ∑ j with x j ≡ x i [MOD m], w j * C v q j = ∑ a, v a * X a := by
        calc J m * ∑ j with x j ≡ x i [MOD m], w j * C v q j
            = ∑ j with x j ≡ x i [MOD m], ∑ a with x a ≡ x j [MOD q],
                J m * J q * w j * v a := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ => ?_
              simp only [hCdef, normalizedClassSum, mul_sum]
              exact sum_congr rfl fun a _ => by ring
          _ = ∑ a, ∑ j with x j ≡ x i [MOD m] ∧ x j ≡ x a [MOD q],
                J m * J q * w j * v a := by
              refine sum_comm' fun j a => ?_
              simp only [mem_filter, mem_univ, true_and, and_true]
              exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
          _ = ∑ a, v a * X a := by
              refine sum_congr rfl fun a _ => ?_
              simp only [X, mul_sum]
              exact sum_congr rfl fun j _ => by ring
      have e2 : C v g i = ∑ a, v a * κ a := by
        simp only [hCdef, normalizedClassSum, κ, mul_sum, sum_filter]
        refine sum_congr rfl fun a _ => ?_
        by_cases h : x a ≡ x i [MOD g]
        · rw [ite_eq_left h, ite_eq_left h.symm]
          ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
          ring
      have hφq : φ q = ∑ a, v a * (κ a - X a) := by
        simp only [φ]
        rw [e1, ← hg, e2, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by ring
      have hFconst : ∀ a b, x a ≡ x b [MOD q] → κ a - X a = κ b - X b := by
        intro a b hab
        have hκ : κ a = κ b := by
          have habg : x a ≡ x b [MOD g] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right m q) hab
          simp only [κ]
          by_cases h : x i ≡ x a [MOD g]
          · rw [ite_eq_left h, ite_eq_left (h.trans habg)]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h (h'.trans habg.symm))]
        have hX : X a = X b := by
          simp only [X]
          congr 1
          refine sum_congr ?_ fun _ _ => rfl
          ext k
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨h.1, h.2.trans hab⟩, fun h => ⟨h.1, h.2.trans hab.symm⟩⟩
        rw [hκ, hX]
      have hJq := hJ q hq
      have hWpos : ∀ a, 1 / (2 * J q) ≤ ∑ c with x c ≡ x a [MOD q], w c := by
        intro a
        have h := hone q hq a
        rw [abs_le] at h
        rw [div_le_iff₀ (by linarith)]
        linarith [h.1]
      have hhalf : 0 < 1 / (2 * J q) := div_pos one_pos (by linarith)
      have hW : ∀ a, ∑ c with x c ≡ x a [MOD q], w c ≠ 0 := fun a =>
        (lt_of_lt_of_le hhalf (hWpos a)).ne'
      have hratio : ∀ a, |(∑ c with x c ≡ x a [MOD q], v c) / ∑ c with x c ≡ x a [MOD q], w c|
          ≤ 2 * K := by
        intro a
        have hWa := hWpos a
        have hV := hK q hq a
        simp only [hCdef, normalizedClassSum, abs_mul, abs_of_pos hJq] at hV
        set V := ∑ c with x c ≡ x a [MOD q], v c
        set W := ∑ c with x c ≡ x a [MOD q], w c
        have hWa0 : 0 < W := lt_of_lt_of_le hhalf hWa
        rw [abs_div, abs_of_pos hWa0, div_le_iff₀ hWa0]
        have h1 : 1 ≤ 2 * J q * W := by
          rw [div_le_iff₀ (by linarith)] at hWa
          linarith
        have h2 : |V| ≤ |V| * (2 * J q * W) := le_mul_of_one_le_right (abs_nonneg V) h1
        have h3 : J q * |V| * (2 * W) ≤ K * (2 * W) :=
          mul_le_mul_of_nonneg_right hV (by linarith)
        linarith
      have hFbound : ∀ a, |κ a - X a| ≤ e * κ a := by
        intro a
        rw [abs_sub_comm]
        exact htwo m hm q hq i a
      have hκsum : ∑ a, κ a * w a ≤ 1 + e := by
        have h := hone g hgI i
        rw [abs_le] at h
        have e3 : ∑ a, κ a * w a = J g * ∑ c with x c ≡ x i [MOD g], w c := by
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun a _ => ?_
          simp only [κ]
          by_cases h : x a ≡ x i [MOD g]
          · rw [ite_eq_left h, ite_eq_left h.symm]
          · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
            ring
        rw [e3]
        linarith [h.2]
      rw [hφq, sum_mul_eq_sum_mul_div x q v w _ hFconst hW]
      calc |∑ a, (κ a - X a) * w a *
            ((∑ c with x c ≡ x a [MOD q], v c) / ∑ c with x c ≡ x a [MOD q], w c)|
          ≤ ∑ a, |(κ a - X a) * w a *
            ((∑ c with x c ≡ x a [MOD q], v c) / ∑ c with x c ≡ x a [MOD q], w c)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, (e * κ a * w a) * (2 * K) := by
            refine sum_le_sum fun a _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hw a)]
            have hκ0 : 0 ≤ κ a := by
              simp only [κ]
              split_ifs
              · exact (hJ g hgI).le
              · exact le_rfl
            exact mul_le_mul (mul_le_mul_of_nonneg_right (hFbound a) (hw a)) (hratio a)
              (abs_nonneg _) (mul_nonneg (mul_nonneg he0 hκ0) (hw a))
        _ = 2 * e * K * ∑ a, κ a * w a := by
            rw [mul_sum]
            exact sum_congr rfl fun a _ => by ring
        _ ≤ 2 * e * K * (1 + e) := by
            have : 0 ≤ 2 * e * K := by
              have := mul_nonneg he0 hK0
              linarith
            exact mul_le_mul_of_nonneg_left hκsum this
        _ ≤ 3 * e * K := by
            nlinarith [mul_nonneg (mul_nonneg he0 hK0) (by linarith : (0 : ℝ) ≤ 1 / 2 - e)]
    rw [hsplit]
    refine (abs_summatoryMoebiusConvolution_le hφ).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hB2e hK0]
  have hR4 : ∀ (v : ι → ℝ) (M : ℝ), (∀ m ∈ Icc 1 B, ∀ i, |C (A v) m i| ≤ M) →
      ∀ m ∈ Icc 1 B, ∀ i, |C v m i| ≤ 2 * M := by
    intro v M hM m hm i
    obtain ⟨⟨m0, i0⟩, hmem, hmax⟩ := exists_max_image (Icc 1 B ×ˢ (univ : Finset ι))
      (fun p => |C v p.1 p.2|) ⟨(m, i), mem_product.2 ⟨hm, mem_univ i⟩⟩
    have hK : ∀ m' ∈ Icc 1 B, ∀ i', |C v m' i'| ≤ |C v m0 i0| := fun m' hm' i' =>
      hmax (m', i') (mem_product.2 ⟨hm', mem_univ i'⟩)
    have hm0 : m0 ∈ Icc 1 B := (mem_product.1 hmem).1
    have h3 := hR3 v _ hK m0 hm0 i0
    have h4 := hM m0 hm0 i0
    have h5 : |C v m0 i0| ≤ |C v m0 i0 - C (A v) m0 i0| + |C (A v) m0 i0| := by
      have := abs_add_le (C v m0 i0 - C (A v) m0 i0) (C (A v) m0 i0)
      rwa [sub_add_cancel] at this
    have h6 := hK m hm i
    linarith
  let Cmap : (ι → ℝ) →ₗ[ℝ] (ℕ → ι → ℝ) :=
    { toFun := fun v m i => if m ∈ Icc 1 B then C v m i else 0
      map_add' := fun v v' => by
        funext m i
        simp only [Pi.add_apply, hC_add]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext m i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hC_smul]
        split_ifs <;> simp }
  let Amap : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := A
      map_add' := fun v v' => by
        funext k
        simp only [hAdef, Pi.add_apply, hC_add, summatoryMoebiusConvolution_add]
        ring
      map_smul' := fun c v => by
        funext k
        simp only [hAdef, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hC_smul,
          summatoryMoebiusConvolution_mul]
        ring }
  have hker : LinearMap.ker (Cmap ∘ₗ Amap) ≤ LinearMap.ker Cmap := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 : ∀ m ∈ Icc 1 B, ∀ i, |C (A v) m i| ≤ 0 := by
      intro m hm i
      have := congrFun (congrFun hv m) i
      simp only [LinearMap.comp_apply, Cmap, Amap, LinearMap.coe_mk, AddHom.coe_mk,
        ite_eq_left hm, Pi.zero_apply] at this
      rw [this, abs_zero]
    funext m i
    simp only [Cmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with hm
    · have := hR4 v 0 h0 m hm i
      rw [mul_zero] at this
      exact abs_nonpos_iff.1 this
    · rfl
  have hrange : LinearMap.range (Cmap ∘ₗ Amap) = LinearMap.range Cmap := by
    refine Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker (Cmap ∘ₗ Amap)
    have h2 := LinearMap.finrank_range_add_finrank_ker Cmap
    have h3 := Submodule.finrank_mono hker
    omega
  have hmem : Cmap (u - w) ∈ LinearMap.range (Cmap ∘ₗ Amap) := by
    rw [hrange]
    exact LinearMap.mem_range_self _ _
  obtain ⟨v, hv⟩ := hmem
  have hAv : ∀ m ∈ Icc 1 B, ∀ i, C (A v) m i = C u m i - C w m i := by
    intro m hm i
    have := congrFun (congrFun hv m) i
    simp only [LinearMap.comp_apply, Cmap, Amap, LinearMap.coe_mk, AddHom.coe_mk,
      ite_eq_left hm] at this
    rw [this, hC_sub]
  have hAv2 : ∀ m ∈ Icc 1 B, ∀ i, |C (A v) m i| ≤ 2 * e := by
    intro m hm i
    rw [hAv m hm i]
    have h1 := hu m hm i
    have h2 := hone m hm i
    simp only [hCdef, normalizedClassSum]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hv4 : ∀ m ∈ Icc 1 B, ∀ i, |C v m i| ≤ 4 * e := by
    intro m hm i
    have := hR4 v _ hAv2 m hm i
    linarith
  refine ⟨fun k => summatoryMoebiusConvolution B (fun q => C v q k), fun k => ?_,
    fun m hm i => ?_⟩
  · have := abs_summatoryMoebiusConvolution_le (B := B) (φ := fun q => C v q k)
      (M := 4 * e) fun q hq => hv4 q hq k
    linarith
  · have hJm := hJ m hm
    have h1 := hAv m hm i
    simp only [hCdef, normalizedClassSum] at h1
    simp only [hAdef] at h1
    apply mul_left_cancel₀ hJm.ne'
    have e1 : ∑ k with x k ≡ x i [MOD m],
          w k * (1 + summatoryMoebiusConvolution B (fun q => C v q k)) =
        ∑ k with x k ≡ x i [MOD m], w k +
          ∑ k with x k ≡ x i [MOD m],
            w k * summatoryMoebiusConvolution B (fun q => C v q k) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e1, mul_add, h1]
    ring

end B0101
