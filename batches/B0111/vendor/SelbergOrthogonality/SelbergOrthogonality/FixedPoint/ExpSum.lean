module

public import Mathlib

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

def ex (x : ℝ) : ℂ := Complex.exp (2 * π * x * Complex.I)

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ex_eq (x : ℝ) : ex x = Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by
  unfold ex
  push_cast
  ring_nf

theorem norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  rw [ex_eq, Complex.norm_exp_ofReal_mul_I]

theorem ex_intCast (n : ℤ) : ex n = 1 := by
  unfold ex
  have : (2 * π * ((n : ℝ) : ℂ) * Complex.I : ℂ) = (n : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem ex_zero : ex 0 = 1 := by simpa using ex_intCast 0

theorem ex_neg (x : ℝ) : ex (-x) = (starRingEnd ℂ) (ex x) := by
  rw [ex_eq, ex_eq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_ex_sub_one_le (x : ℝ) : ‖ex x - 1‖ ≤ 2 * π * |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * x)
  rw [ex_eq, mul_comm]
  calc ‖Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) - 1‖ ≤ ‖(2 * π * x : ℝ)‖ := h
    _ = 2 * π * |x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

def cc (d : ℝ) : ℂ := -1 / 2 - Complex.I * ((cos (π * d) / sin (π * d) / 2 : ℝ) : ℂ)

theorem ex_sub_one_mul_cc {d : ℝ} (hs : sin (π * d) ≠ 0) : (ex d - 1) * cc d = 1 := by
  have hex : ex d = ((cos (2 * (π * d)) : ℝ) : ℂ) + ((sin (2 * (π * d)) : ℝ) : ℂ) * Complex.I := by
    rw [ex_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring_nf
  rw [hex, Real.cos_two_mul, Real.sin_two_mul, cc]
  have h1 := Real.sin_sq_add_cos_sq (π * d)
  generalize Real.cos (π * d) = co at *
  generalize Real.sin (π * d) = si at *
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im]
    field_simp
    ring
  · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.neg_re, Complex.neg_im]
    field_simp
    linear_combination (-2 * co) * h1

theorem norm_cc {d : ℝ} (hs : sin (π * d) ≠ 0) : ‖cc d‖ = 1 / (2 * |sin (π * d)|) := by
  have h := ex_sub_one_mul_cc hs
  have hn : ‖ex d - 1‖ = 2 * |sin (π * d)| := by
    rw [ex_eq, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
    rw [show (2 * π * d) / 2 = π * d by ring]
    norm_num
  have hne : ex d - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  have := congrArg norm h
  rw [norm_mul, hn, norm_one] at this
  have hpos : 0 < 2 * |sin (π * d)| := by positivity
  field_simp
  linarith

theorem cc_sub (d d' : ℝ) :
    cc d - cc d' = Complex.I * (((cos (π * d') / sin (π * d') - cos (π * d) / sin (π * d)) / 2 : ℝ) : ℂ) := by
  unfold cc
  push_cast
  ring

theorem sin_pi_mul_ge {δ d : ℝ} (hδ : 0 ≤ δ) (hd1 : δ ≤ d) (hd2 : d ≤ 1 - δ) :
    sin (π * δ) ≤ sin (π * d) := by
  rcases le_total d (1 / 2) with h | h
  · apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  · rw [show π * d = π - π * (1 - d) by ring, Real.sin_pi_sub]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]

theorem two_mul_le_sin_pi_mul {δ : ℝ} (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) : 2 * δ ≤ sin (π * δ) := by
  have := Real.mul_le_sin (x := π * δ) (by positivity) (by nlinarith [Real.pi_pos])
  have hπ := Real.pi_pos
  calc 2 * δ = 2 / π * (π * δ) := by field_simp
    _ ≤ sin (π * δ) := this

theorem cot_antitone {d d' : ℝ} (h0 : 0 < d) (h : d ≤ d') (h1 : d' < 1) :
    cos (π * d') / sin (π * d') ≤ cos (π * d) / sin (π * d) := by
  have hs : 0 < sin (π * d) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs' : 0 < sin (π * d') :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hs' hs]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * d' - π * d) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub] at this
  linarith

theorem abs_cot_le {δ d : ℝ} (hδ : 0 < δ) (hd1 : δ ≤ d) (hd2 : d ≤ 1 - δ) :
    |cos (π * d) / sin (π * d)| ≤ 1 / sin (π * δ) := by
  have hsδ : 0 < sin (π * δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hle := sin_pi_mul_ge hδ.le hd1 hd2
  have hs : 0 < sin (π * d) := lt_of_lt_of_le hsδ hle
  rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs hsδ, one_mul]
  calc |cos (π * d)| * sin (π * δ) ≤ 1 * sin (π * d) := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = sin (π * d) := one_mul _

theorem abel_identity {u c : ℕ → ℂ} :
    ∀ L : ℕ, (∀ j ≤ L, u j = (u (j + 1) - u j) * c j) →
      ∑ j ∈ range (L + 1), u j =
        u (L + 1) * c L - u 0 * c 0 + ∑ j ∈ range L, u (j + 1) * (c j - c (j + 1)) := by
  intro L
  induction L with
  | zero =>
    intro h
    have := h 0 le_rfl
    simp only [zero_add, range_one, sum_singleton, range_zero, sum_empty, add_zero]
    linear_combination this
  | succ L ih =>
    intro h
    rw [sum_range_succ, ih (fun j hj => h j (by omega)), sum_range_succ]
    have := h (L + 1) le_rfl
    linear_combination this

theorem kusmin_landau {φ : ℕ → ℝ} {k : ℤ} {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (L : ℕ)
    (hd : ∀ j ≤ L, δ ≤ φ (j + 1) - φ j - k ∧ φ (j + 1) - φ j - k ≤ 1 - δ)
    (hmono : ∀ j < L, φ (j + 1) - φ j ≤ φ (j + 2) - φ (j + 1)) :
    ‖∑ j ∈ range (L + 1), ex (φ j)‖ ≤ 1 / δ := by
  set d : ℕ → ℝ := fun j => φ (j + 1) - φ j - k with hdd
  set u : ℕ → ℂ := fun j => ex (φ j) with hu
  set c : ℕ → ℂ := fun j => cc (d j) with hc
  have hsδ : 0 < sin (π * δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have h2δ := two_mul_le_sin_pi_mul hδ.le hδ2
  have hsd : ∀ j ≤ L, sin (π * δ) ≤ sin (π * d j) := fun j hj => sin_pi_mul_ge hδ.le (hd j hj).1 (hd j hj).2
  have hrel : ∀ j ≤ L, u j = (u (j + 1) - u j) * c j := by
    intro j hj
    have hs : sin (π * d j) ≠ 0 := (lt_of_lt_of_le hsδ (hsd j hj)).ne'
    have h1 : u (j + 1) = u j * ex (d j) := by
      simp only [hu, hdd]
      have : ex (φ (j + 1)) = ex (φ j + (φ (j + 1) - φ j - k)) * ex (k : ℝ) := by
        rw [← ex_add]
        congr 1
        ring
      rw [this, ex_intCast, mul_one, ex_add]
    rw [h1, show u j * ex (d j) - u j = u j * (ex (d j) - 1) by ring, mul_assoc,
      ex_sub_one_mul_cc hs, mul_one]
  rw [show (∑ j ∈ range (L + 1), ex (φ j)) = ∑ j ∈ range (L + 1), u j from rfl,
    abel_identity L hrel]
  have hcn : ∀ j ≤ L, ‖c j‖ ≤ 1 / (4 * δ) := by
    intro j hj
    have hs := lt_of_lt_of_le hsδ (hsd j hj)
    rw [hc, norm_cc hs.ne', abs_of_pos hs]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hsd j hj
    linarith
  set t : ℕ → ℝ := fun j => cos (π * d j) / sin (π * d j) with ht
  have hdiff : ∀ j < L, ‖c j - c (j + 1)‖ = (t j - t (j + 1)) / 2 := by
    intro j hj
    have hmon : t (j + 1) ≤ t j := by
      apply cot_antitone (lt_of_lt_of_le hδ (hd j hj.le).1)
      · have := hmono j hj
        simp only [hdd]
        linarith
      · linarith [(hd (j + 1) hj).2]
    simp only [ht] at hmon
    rw [hc, cc_sub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    simp only [ht]
    ring
  have htb : ∀ j ≤ L, |t j| ≤ 1 / sin (π * δ) := fun j hj => abs_cot_le hδ (hd j hj).1 (hd j hj).2
  have hu1 : ∀ j, ‖u j‖ = 1 := fun j => norm_ex _
  calc ‖u (L + 1) * c L - u 0 * c 0 + ∑ j ∈ range L, u (j + 1) * (c j - c (j + 1))‖
      ≤ ‖u (L + 1) * c L‖ + ‖u 0 * c 0‖ + ∑ j ∈ range L, ‖u (j + 1) * (c j - c (j + 1))‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        · exact norm_sub_le _ _
        · exact norm_sum_le _ _
    _ = ‖c L‖ + ‖c 0‖ + ∑ j ∈ range L, (t j - t (j + 1)) / 2 := by
        rw [norm_mul, norm_mul, hu1, hu1, one_mul, one_mul]
        congr 1
        refine sum_congr rfl (fun j hj => ?_)
        rw [norm_mul, hu1, one_mul, hdiff j (mem_range.mp hj)]
    _ = ‖c L‖ + ‖c 0‖ + (t 0 - t L) / 2 := by
        rw [← sum_div, sum_range_sub']
    _ ≤ 1 / (4 * δ) + 1 / (4 * δ) + (1 / sin (π * δ) + 1 / sin (π * δ)) / 2 := by
        gcongr
        · exact hcn L le_rfl
        · exact hcn 0 (Nat.zero_le _)
        · have h1 := htb 0 (Nat.zero_le _)
          have h2 := htb L le_rfl
          rw [abs_le] at h1 h2
          linarith [h1.2, h2.1]
    _ ≤ 1 / (4 * δ) + 1 / (4 * δ) + (1 / (2 * δ) + 1 / (2 * δ)) / 2 := by
        gcongr
    _ = 1 / δ := by
        field_simp
        ring

theorem card_le_of_diam {S : Finset ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → (b : ℝ) - a < D) : (#S : ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS]
    simp
    linarith
  set a := S.min' hS
  have hsub : S ⊆ Ico a (a + ⌈D⌉₊) := by
    intro n hn
    rw [mem_Ico]
    refine ⟨S.min'_le n hn, ?_⟩
    have := h a (S.min'_mem hS) n hn (S.min'_le n hn)
    have hc := Nat.le_ceil D
    have : (n : ℝ) < a + ⌈D⌉₊ := by linarith
    exact_mod_cast this
  have hc : (#S : ℝ) ≤ #(Ico a (a + ⌈D⌉₊)) := by exact_mod_cast card_le_card hsub
  rw [Nat.card_Ico, Nat.add_sub_cancel_left] at hc
  have := Nat.ceil_lt_add_one hD
  linarith

theorem second_difference_test {φ : ℕ → ℝ} {N : ℕ} {lam μ : ℝ} (hl : 0 < lam)
    (hl4 : lam ≤ 1 / 4)
    (h : ∀ n < N, lam ≤ (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n) ∧
      (φ (n + 2) - φ (n + 1)) - (φ (n + 1) - φ n) ≤ μ) :
    ‖∑ n ∈ range N, ex (φ n)‖ ≤ 4 * (μ * N + 2) / lam ^ (1 / 2 : ℝ) := by
  classical
  set D : ℕ → ℝ := fun n => φ (n + 1) - φ n with hDdef
  have hstep : ∀ n < N, lam ≤ D (n + 1) - D n ∧ D (n + 1) - D n ≤ μ := fun n hn => h n hn
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    simp only [range_zero, sum_empty, norm_zero, Nat.cast_zero, mul_zero, zero_add]
    positivity
  have hlμ : lam ≤ μ := (hstep 0 hN0).1.trans (hstep 0 hN0).2
  have hmono : ∀ n1 n2, n1 ≤ n2 → n2 ≤ N →
      lam * ((n2 : ℝ) - n1) ≤ D n2 - D n1 ∧ D n2 - D n1 ≤ μ * ((n2 : ℝ) - n1) := by
    intro n1 n2 h12 h2N
    induction n2, h12 using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨s1, s2⟩ := hstep n (by omega)
      push_cast
      constructor <;> nlinarith
  have hDmono : ∀ n1 n2, n1 ≤ n2 → n2 ≤ N → D n1 ≤ D n2 := by
    intro n1 n2 h12 h2N
    have := (hmono n1 n2 h12 h2N).1
    have : (0 : ℝ) ≤ (n2 : ℝ) - n1 := by
      have : (n1 : ℝ) ≤ n2 := by exact_mod_cast h12
      linarith
    nlinarith
  have hrange : D N - D 0 ≤ μ * N := by
    have := (hmono 0 N (Nat.zero_le _) le_rfl).2
    simpa using this
  set δ := lam ^ (1 / 2 : ℝ) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδsq : δ * δ = lam := by
    rw [hδ, ← Real.rpow_add hl]
    norm_num
  have hδ2 : δ ≤ 1 / 2 := by nlinarith
  set bad : ℕ → Prop := fun n => ∃ r : ℤ, |D n - r| < δ with hbad
  set S : Finset ℕ := Finset.range N with hS
  rw [← sum_filter_add_sum_filter_not S bad]
  have hbadcard : (#(S.filter bad) : ℝ) ≤ (μ * N + 2) * (2 / δ + 1) := by
    set t := Icc ⌈D 0 - 1 / 2⌉ ⌊D N + 1 / 2⌋
    have hmaps : ∀ n ∈ S.filter bad, round (D n) ∈ t := by
      intro n hn
      have hnN : n ≤ N := (mem_range.mp (mem_filter.mp hn).1).le
      have h1 := abs_sub_round (D n)
      rw [abs_le] at h1
      have h0 := hDmono 0 n (Nat.zero_le _) hnN
      have hN' := hDmono n N hnN le_rfl
      rw [mem_Icc]
      constructor
      · apply Int.ceil_le.mpr
        linarith
      · apply Int.le_floor.mpr
        linarith
    have hcard := card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ r ∈ t, (#((S.filter bad).filter (fun n => round (D n) = r)) : ℝ) ≤ 2 / δ + 1 := by
      intro r _
      apply card_le_of_diam (by positivity)
      intro a ha b hb hab
      rw [mem_filter, mem_filter, hS, Finset.mem_range] at ha hb
      have hra : |D a - r| < δ := by
        obtain ⟨r', hr'⟩ := ha.1.2
        have := round_le (D a) r'
        rw [ha.2] at this
        linarith
      have hrb : |D b - r| < δ := by
        obtain ⟨r', hr'⟩ := hb.1.2
        have := round_le (D b) r'
        rw [hb.2] at this
        linarith
      have hm := (hmono a b hab hb.1.1.le).1
      rw [abs_lt] at hra hrb
      have hlt : lam * ((b : ℝ) - a) < 2 * δ := by linarith
      rw [← hδsq] at hlt
      have : δ * ((b : ℝ) - a) < 2 := by nlinarith
      rw [lt_div_iff₀ hδ0]
      linarith
    have ht : (#t : ℝ) ≤ μ * N + 2 := by
      have hle : ⌈D 0 - 1 / 2⌉ ≤ ⌊D N + 1 / 2⌋ + 1 := by
        have h1 := Int.ceil_lt_add_one (D 0 - 1 / 2)
        have h2 := Int.sub_one_lt_floor (D N + 1 / 2)
        have h3 := hDmono 0 N (Nat.zero_le _) le_rfl
        have : (⌈D 0 - 1 / 2⌉ : ℝ) < ⌊D N + 1 / 2⌋ + 2 := by linarith
        have : ⌈D 0 - 1 / 2⌉ < ⌊D N + 1 / 2⌋ + 2 := by exact_mod_cast this
        omega
      have := Int.card_Icc_of_le _ _ hle
      have h1 := Int.le_ceil (D 0 - 1 / 2)
      have h2 := Int.floor_le (D N + 1 / 2)
      have hc : ((#t : ℤ) : ℝ) = (⌊D N + 1 / 2⌋ : ℝ) + 1 - ⌈D 0 - 1 / 2⌉ := by
        rw [this]
        push_cast
        ring
      push_cast at hc
      linarith
    calc (#(S.filter bad) : ℝ) = ∑ r ∈ t, (#((S.filter bad).filter (fun n => round (D n) = r)) : ℝ) := by
          rw [hcard]
          push_cast
          rfl
      _ ≤ ∑ r ∈ t, (2 / δ + 1) := sum_le_sum hfib
      _ = #t * (2 / δ + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (μ * N + 2) * (2 / δ + 1) := by gcongr
  have hbadsum : ‖∑ n ∈ S.filter bad, ex (φ n)‖ ≤ (μ * N + 2) * (2 / δ + 1) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_ex, sum_const, nsmul_eq_mul, mul_one]
    exact hbadcard
  have hgood : ‖∑ n ∈ S.filter (fun n => ¬ bad n), ex (φ n)‖ ≤ (μ * N + 2) * (1 / δ) := by
    set G := S.filter (fun n => ¬ bad n)
    set t := Icc ⌊D 0⌋ ⌊D N⌋
    have hmaps : ∀ n ∈ G, ⌊D n⌋ ∈ t := by
      intro n hn
      have hnN : n ≤ N := (mem_range.mp (mem_filter.mp hn).1).le
      rw [mem_Icc]
      exact ⟨Int.floor_le_floor (hDmono 0 n (Nat.zero_le _) hnN),
        Int.floor_le_floor (hDmono n N hnN le_rfl)⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hgoodD : ∀ n ∈ G, δ ≤ D n - ⌊D n⌋ ∧ D n - ⌊D n⌋ ≤ 1 - δ := by
      intro n hn
      have hnb := (mem_filter.mp hn).2
      simp only [hbad, not_exists, not_lt] at hnb
      have h1 := hnb ⌊D n⌋
      have h2 := hnb (⌊D n⌋ + 1)
      have h3 := Int.floor_le (D n)
      have h4 := Int.lt_floor_add_one (D n)
      rw [abs_of_nonneg (by linarith)] at h1
      push_cast at h2
      rw [abs_of_neg (by linarith)] at h2
      constructor <;> linarith
    have hfib : ∀ k ∈ t, ‖∑ n ∈ G.filter (fun n => ⌊D n⌋ = k), ex (φ n)‖ ≤ 1 / δ := by
      intro k _
      set F := G.filter (fun n => ⌊D n⌋ = k)
      rcases F.eq_empty_or_nonempty with hF | hF
      · rw [hF, sum_empty, norm_zero]
        positivity
      set a := F.min' hF
      set b := F.max' hF
      have haF := F.min'_mem hF
      have hbF := F.max'_mem hF
      have hab : a ≤ b := F.min'_le b hbF
      have hbN : b < N := mem_range.mp (mem_filter.mp (mem_filter.mp hbF).1).1
      have hDa : (k : ℝ) + δ ≤ D a := by
        have := (hgoodD a (mem_filter.mp haF).1).1
        rw [(mem_filter.mp haF).2] at this
        linarith
      have hDb : D b ≤ (k : ℝ) + 1 - δ := by
        have := (hgoodD b (mem_filter.mp hbF).1).2
        rw [(mem_filter.mp hbF).2] at this
        linarith
      have hFeq : F = Icc a b := by
        ext n
        constructor
        · intro hn
          exact mem_Icc.mpr ⟨F.min'_le n hn, F.le_max' n hn⟩
        · intro hn
          rw [mem_Icc] at hn
          have hnN : n < N := lt_of_le_of_lt hn.2 hbN
          have h1 := hDmono a n hn.1 hnN.le
          have h2 := hDmono n b hn.2 hbN.le
          have hfl : ⌊D n⌋ = k := by
            rw [Int.floor_eq_iff]
            constructor <;> linarith
          have hnb : ¬ bad n := by
            simp only [hbad, not_exists, not_lt]
            intro r
            rcases le_or_gt r k with hr | hr
            · have : (r : ℝ) ≤ k := by exact_mod_cast hr
              rw [abs_of_nonneg (by linarith)]
              linarith
            · have : (k : ℝ) + 1 ≤ r := by exact_mod_cast hr
              rw [abs_of_neg (by linarith)]
              linarith
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hnN, hnb⟩, hfl⟩
      rw [hFeq, show Icc a b = Ico a (b + 1) from rfl, sum_Ico_eq_sum_range,
        show b + 1 - a = (b - a) + 1 by omega]
      apply kusmin_landau (φ := fun j => φ (a + j)) (k := k) hδ0 hδ2 (b - a)
      · intro j hj
        have hn : a + j ∈ F := by
          rw [hFeq, mem_Icc]
          omega
        have hg := hgoodD (a + j) (mem_filter.mp hn).1
        rw [(mem_filter.mp hn).2] at hg
        simp only [hDdef] at hg
        rw [show a + (j + 1) = a + j + 1 by ring]
        exact hg
      · intro j hj
        have := (hstep (a + j) (by omega)).1
        simp only [hDdef] at this
        rw [show a + (j + 1) = a + j + 1 by ring, show a + (j + 2) = a + j + 2 by ring]
        linarith
    have ht : (#t : ℝ) ≤ μ * N + 2 := by
      have hle : ⌊D 0⌋ ≤ ⌊D N⌋ + 1 := by
        have := Int.floor_le_floor (hDmono 0 N (Nat.zero_le _) le_rfl)
        omega
      have := Int.card_Icc_of_le _ _ hle
      have h1 := Int.floor_le (D N)
      have h2 := Int.lt_floor_add_one (D 0)
      have hc : ((#t : ℤ) : ℝ) = (⌊D N⌋ : ℝ) + 1 - ⌊D 0⌋ := by
        rw [this]
        push_cast
        ring
      push_cast at hc
      linarith
    calc ‖∑ k ∈ t, ∑ n ∈ G with ⌊D n⌋ = k, ex (φ n)‖ ≤ ∑ k ∈ t, ‖∑ n ∈ G with ⌊D n⌋ = k, ex (φ n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ t, 1 / δ := sum_le_sum hfib
      _ = #t * (1 / δ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (μ * N + 2) * (1 / δ) := by gcongr
  have hδinv : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  calc ‖∑ n ∈ S with bad n, ex (φ n) + ∑ n ∈ S with ¬bad n, ex (φ n)‖
      ≤ ‖∑ n ∈ S with bad n, ex (φ n)‖ + ‖∑ n ∈ S with ¬bad n, ex (φ n)‖ := norm_add_le _ _
    _ ≤ (μ * N + 2) * (2 / δ + 1) + (μ * N + 2) * (1 / δ) := add_le_add hbadsum hgood
    _ ≤ 4 * (μ * N + 2) / δ := by
        have hμN : 0 ≤ μ * N + 2 := by
          have : 0 ≤ μ := hl.le.trans hlμ
          positivity
        rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring,
          show 4 * (μ * N + 2) / δ = 4 * (μ * N + 2) * (1 / δ) by ring]
        nlinarith

end Selberg.FixedPoint
