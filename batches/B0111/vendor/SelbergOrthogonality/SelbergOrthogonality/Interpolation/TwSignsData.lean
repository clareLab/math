module

public import SelbergOrthogonality.Interpolation.ManyErrorMain

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

def flatPa (L a : ℕ) : ℝ := 2 ^ a * L

def flatC (L a : ℕ) : ℕ := mainLevels.count (flatPa L a) 7

def flatCnt (L a : ℕ) : ℕ := 8 * flatC L a

def flatX (L a j : ℕ) : ℝ :=
  if j % flatC L a < mainLevels.count (flatPa L a) (j / flatC L a) then
    mainLevels.left (flatPa L a) (j / flatC L a) (j % flatC L a) else flatPa L a

def flatH (L a j : ℕ) : ℝ :=
  if j % flatC L a < mainLevels.count (flatPa L a) (j / flatC L a) then
    mainLevels.len (flatPa L a) (j / flatC L a) else 1

theorem flatPa_ge {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : (2 : ℝ) ^ a ≤ flatPa L a := by
  unfold flatPa
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : (0 : ℝ) ≤ 2 ^ a := by positivity
  nlinarith

theorem flatPa_one {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : 1 ≤ flatPa L a :=
  le_trans (one_le_pow₀ (by norm_num)) (flatPa_ge hL a)

theorem flatCnt_le {L : ℕ} (hL : 1 ≤ L) (a : ℕ) : (flatCnt L a : ℝ) ≤ 8 * flatPa L a := by
  have hP := flatPa_one hL a
  have h1 := mainLevels.rpow_expo_le hP 7
  have h2 : flatPa L a ^ mainLevels.u 7 ≤ flatPa L a := by
    calc flatPa L a ^ mainLevels.u 7 ≤ flatPa L a ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le hP (by have := u_le 7 le_rfl; linarith)
      _ = flatPa L a := rpow_one _
  unfold flatCnt flatC Levels.count
  push_cast
  linarith

theorem flat_hyp {L : ℕ} (hL : 1 ≤ L) (a j : ℕ) (hj : j < flatCnt L a) :
    flatPa L a ≤ flatX L a j ∧ 1 ≤ flatH L a j ∧ flatH L a j ≤ flatX L a j := by
  have hP := flatPa_one hL a
  have hP0 : 0 < flatPa L a := by linarith
  have hc0 : 0 < flatC L a := by unfold flatC Levels.count; positivity
  have hi7 : j / flatC L a ≤ 7 := by
    unfold flatCnt at hj
    have : j / flatC L a < 8 := by
      rw [Nat.div_lt_iff_lt_mul hc0]; linarith
    omega
  unfold flatX flatH
  split_ifs with h
  · set i := j / flatC L a
    have hX := mainLevels.left_ge hP0 i (j % flatC L a)
    refine ⟨hX, ?_, (len_le_P hP0 i).trans hX⟩
    have h1 := len_ge_rpow hP i
    have hu := u_le i hi7
    exact le_trans (one_le_rpow hP (by linarith)) h1
  · exact ⟨le_rfl, le_rfl, hP⟩

theorem flat_index {L : ℕ} (hL : 1 ≤ L) {a i j : ℕ} (hi : i ≤ 7)
    (hj : j < mainLevels.count (flatPa L a) i) :
    i * flatC L a + j < flatCnt L a ∧ flatX L a (i * flatC L a + j) = mainLevels.left (flatPa L a) i j ∧
      flatH L a (i * flatC L a + j) = mainLevels.len (flatPa L a) i := by
  have hP := flatPa_one hL a
  have hc : j < flatC L a := hj.trans_le (count_le7 hP hi)
  have hc0 : 0 < flatC L a := by omega
  have hdiv : (i * flatC L a + j) / flatC L a = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc0, Nat.div_eq_of_lt hc, zero_add]
  have hmod : (i * flatC L a + j) % flatC L a = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  refine ⟨?_, ?_, ?_⟩
  · unfold flatCnt
    nlinarith
  · unfold flatX; rw [hdiv, hmod, ite_eq_left hj]
  · unfold flatH; rw [hdiv, hmod, ite_eq_left hj]

theorem twsigns_data {d : ℕ} (hd : 5 ≤ d) {ι : Type} [Fintype ι] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (ψ : ℝ → ℝ) {Bψ Lψ : ℝ} (hLψ : 0 ≤ Lψ) (hψ : ∀ x, |ψ x| ≤ Bψ)
    (hψL : ∀ x y, |ψ x - ψ y| ≤ Lψ * |x - y|) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ b₀ : ι → ℕ → ℂ,
      (∀ i n, 0 < n → ‖A₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      (∀ i n, 0 < n → ‖b₀ i n‖ ≤ C₀ * (n : ℝ) ^ (3 * constructionEps d / 8)) →
      ∀ L e : ℕ, 1 ≤ L → e ≤ 1 → ∃ ε : ℕ → Bool,
        (∀ (i : ι) (D : Data), D.d = d → D.L = L → D.e = e → ‖D.w‖ = 1 →
          (∀ n, 0 < n → D.A n = signedKernel ε n • A₀ i n) → ErrHyp D (constructionEps d) C C C) ∧
        (∀ i l (s h : ℕ), 2 ^ l ≤ s → s + h ≤ 2 * 2 ^ l →
          ‖∑ n ∈ Ico s (s + h), signedKernel ε n • b₀ i n‖ ≤ C * (((2 : ℝ) ^ l) ^ constructionEps d * √(h : ℝ))) ∧
        (∀ i l (σ : Bool) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
          ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l),
            signedKernel ε n • phaseCoeff (A₀ i) ψ d ((2 : ℝ) ^ l) r v (if σ then 1 else -1) n‖ ≤
          C * ((2 : ℝ) ^ l) ^ (1 / 2 + constructionEps d)) := by
  obtain ⟨C, hC, hT⟩ := twsigns hd (ι := ι) hC₀ ψ hLψ hψ hψL (Cp := 8) (by norm_num)
  refine ⟨2 * C, by positivity, fun A₀ b₀ hA₀ hb₀ L e hL he => ?_⟩
  obtain ⟨ε, h1, h2, h3, h4⟩ := hT A₀ b₀ hA₀ hb₀ L e hL he (flatPa L) (flatCnt L) (flatX L) (flatH L)
    (flatPa_ge hL) (flatCnt_le hL) (fun a j hj => flat_hyp hL a j hj)
  have hC2 : C ≤ 2 * C := by linarith
  refine ⟨ε, fun i D hdD hLD heD hw hA => ?_, ?_, ?_⟩
  rotate_left
  · exact fun i l s h hs hsh => (h1 i l s h hs hsh).2.trans
      (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · exact fun i l σ r v hr₁ hr₂ hv₀ hv₁ => (h4 i l σ r v hr₁ hr₂ hv₀ hv₁).trans
      (mul_le_mul_of_nonneg_right hC2 (by positivity))
  subst hdD hLD heD
  have hsum : ∀ (s t : ℕ), 0 < s → ∀ F : ℕ → ℂ,
      ∑ n ∈ Ico s t, D.A n * F n = ∑ n ∈ Ico s t, (signedKernel ε n • A₀ i n) * F n := by
    intro s t hs F
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hA n (hs.trans_le (mem_Ico.mp hn).1)]
  have hTaylor (I : Idx) (hI : D.Retained I) (μ : ℕ) (y x : ℝ) (hy : 0 < y)
      (hx : x ∈ Set.Icc (D.X I) (D.X I + D.H I)) :
      ‖∑ m ∈ Ico (2 ^ μ : ℕ) (2 * 2 ^ μ), D.A m *
          taylorK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) (D.X I) y x m‖ ≤
        C * ((2 : ℝ) ^ μ * D.X I) ^ constructionEps D.d * √((2 : ℝ) ^ μ) *
          ((2 : ℝ) ^ μ * D.X I * y) ^ (-constructionVarpi) * (D.H I / D.X I) ^ (199 / 100 : ℝ) := by
    have hi : I.2.1 ≤ 7 := hI.1
    have hj := reached_lt hI.2.1
    obtain ⟨hlt, hX, hH⟩ := flat_index hL hi hj
    have hh := h2 i μ I.1 _ hlt y x hy (by rw [hX, hH]; exact hx)
    rw [hX, hH] at hh
    rw [hsum _ _ (by positivity)]
    refine hh.trans (le_of_eq ?_)
    unfold Data.X Data.H Data.bigP flatPa
    ring
  have hPos (I : Idx) : 0 < D.X I ∧ 0 < D.H I := by
    have hP : 0 < D.bigP I.1 := by
      unfold Data.bigP
      have hL' : (0 : ℝ) < D.L := by exact_mod_cast (show 0 < D.L by omega)
      positivity
    exact ⟨hP.trans_le (mainLevels.left_ge hP _ _), mainLevels.len_pos hP _⟩
  refine ⟨hw, fun l s h hs hsh => ?_, fun I hI μ y x hy hx => ?_,
    fun I hI μ y x hy hx => ?_, fun μ y hy => ?_⟩
  · have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    have e : ∑ n ∈ Ico s (s + h), D.A n = ∑ n ∈ Ico s (s + h), signedKernel ε n • A₀ i n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hA n (hs0.trans_le (mem_Ico.mp hn).1)]
    rw [e]
    exact (h1 i l s h hs hsh).1.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))
  · let g : ℝ → ℂ := fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)
    let X := D.X I
    let H := D.H I
    let J := Ico (2 ^ μ : ℕ) (2 * 2 ^ μ)
    let T := fun v : ℝ => ∑ m ∈ J, D.A m * taylorK g X y v m
    have hH : 0 < H := (hPos I).2
    have hθ : 0 ≤ (x - X) / H := div_nonneg (sub_nonneg.mpr hx.1) hH.le
    have hθ' : (x - X) / H ≤ 1 := (div_le_one hH).mpr (by
      have hh : x ≤ X + H := hx.2
      linarith)
    have heq : ∑ m ∈ J, D.A m * secK g X H y x m =
        T x - ((x - X) / H) • T (X + H) := by
      unfold T
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [secK, taylorK, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_add]
      have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      field_simp
      ring
    change ‖∑ m ∈ J, D.A m * secK g X H y x m‖ ≤ _
    rw [heq]
    let B := ((2 : ℝ) ^ μ * X) ^ constructionEps D.d * √((2 : ℝ) ^ μ) *
        ((2 : ℝ) ^ μ * X * y) ^ (-constructionVarpi) * (H / X) ^ (199 / 100 : ℝ)
    have hBx : ‖T x‖ ≤ C * B := by
      simpa only [T, B, mul_assoc] using hTaylor I hI μ y x hy hx
    have hBe : ‖T (X + H)‖ ≤ C * B := by
      simpa only [T, B, mul_assoc] using hTaylor I hI μ y (X + H) hy ⟨le_add_of_nonneg_right hH.le, le_rfl⟩
    have hB0 : 0 ≤ C * B := (norm_nonneg _).trans hBx
    rw [show 2 * C * ((2 : ℝ) ^ μ * D.X I) ^ constructionEps D.d * √((2 : ℝ) ^ μ) *
        ((2 : ℝ) ^ μ * D.X I * y) ^ (-constructionVarpi) *
        (D.H I / D.X I) ^ (199 / 100 : ℝ) = 2 * C * B by dsimp [B, X, H]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ]
    calc _ ≤ C * B + ((x - X) / H) * (C * B) :=
          add_le_add hBx (mul_le_mul_of_nonneg_left hBe hθ)
      _ ≤ C * B + 1 * (C * B) := by gcongr
      _ = _ := by ring
  · refine (hTaylor I hI μ y x hy hx).trans ?_
    have hX : 0 < D.X I := (hPos I).1
    have hH : 0 < D.H I := (hPos I).2
    gcongr
  · rw [hsum _ _ (by positivity)]
    refine (h3 i μ y hy).trans ?_
    have hB := (blockB_bounds (2 ^ μ) Nat.one_le_two_pow).1
    have hM : (0 : ℝ) < 2 ^ μ := by positivity
    let B := ((2 : ℝ) ^ μ) ^ (1 / 2 + constructionEps D.d) *
      ((2 : ℝ) ^ μ * y) ^ (-constructionVarpi) * (blockB (2 ^ μ) / 2 ^ μ) ^ (199 / 100 : ℝ)
    have hn : 0 ≤ B := by dsimp [B]; positivity
    calc C * B ≤ (2 * C) * B := mul_le_mul_of_nonneg_right hC2 hn
      _ = _ := by dsimp [B]; ring

end Selberg.Interpolation
