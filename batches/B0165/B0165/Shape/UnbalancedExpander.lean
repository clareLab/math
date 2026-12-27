module

public import B0165.Geometry.LineIncidence
public import B0165.Spectral.Biadjacency
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0165

open Finset Real

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

theorem edgeCount_lineIncidence :
    (edgeCount (lineIncidence (K := K)) : ℝ) =
      (Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) ^ 2 - 1) := by
  rw [edgeCount_of_isBiregular isBiregular_lineIncidence, card_points]
  have h1 : 1 ≤ Fintype.card K ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  push_cast [Nat.cast_sub h1]
  ring

theorem singularValue_lineIncidence (hQ : 4 ≤ Fintype.card K) :
    singularValue (lineIncidence (K := K)) 1 ^ 2 =
      (Fintype.card K : ℝ) ^ 2 - (Fintype.card K : ℝ) / 2 := by
  have hd : 0 < Fintype.card K / 2 := by omega
  have hL : 1 < Fintype.card (K × K) := by
    rw [card_points]
    nlinarith
  rw [singularValue_one_sq_of_codegree isBiregular_lineIncidence hd hL _
    (fun x x' h => by convert codegree_points h)]
  obtain ⟨m, hm⟩ := two_dvd_card (K := K)
  rw [hm]
  have h1 : 1 ≤ (2 * m) ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * m / 2 := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.mul_div_cancel_left _ two_pos]
  push_cast
  ring

theorem max_three_le {a b c d e f : ℝ} (ha : a + d - f ≤ e) (hb : b + d - f ≤ e)
    (hc : c + d - f ≤ e) : max a (max b c) + d - f ≤ e := by
  have := max_le (show a ≤ e - d + f by linarith)
    (max_le (show b ≤ e - d + f by linarith) (show c ≤ e - d + f by linarith))
  linarith

section Law

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {X : Ω → K × K} {Y : Ω → LineHyperplane K}

theorem lineIncidence_entropies (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    entropy μ X = 2 * log (Fintype.card K : ℝ) ∧
    entropy μ Y = log ((Fintype.card K : ℝ) + 1) + log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) - 1) + log 2 ∧
    entropy μ (fun ω => (X ω, Y ω)) = 2 * log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1) ∧
    entropy μ (fun ω => (Y ω).1) = log (Fintype.card K : ℝ) + log ((Fintype.card K : ℝ) + 1) ∧
    entropy μ (fun ω => (X ω, (Y ω).1)) = 2 * log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) + 1) ∧
    entropy μ (fun ω => (Y ω, (Y ω).1)) = log 2 + log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1) ∧
    entropy μ (fun ω => (X ω, Y ω, (Y ω).1)) = 2 * log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1) ∧
    entropy μ (fun ω => (Y ω, X ω)) = 2 * log (Fintype.card K : ℝ) +
      log ((Fintype.card K : ℝ) + 1) + log ((Fintype.card K : ℝ) - 1) := by
  have hQ1 : 1 ≤ Fintype.card K := by omega
  have hb := isBiregular_lineIncidence (K := K)
  have hpair := hE.entropy_pair hμ
  have hX := hE.entropy_fst hμ hb
  have hY := hE.entropy_snd hμ hb
  rw [card_points] at hX
  rw [card_lineHyperplane] at hY
  have hW := hE.entropy_comp hμ (fun p => p.2.1) ((Fintype.card K - 1) * Fintype.card K)
    (fun x y _ => by
      refine Eq.trans ?_ (card_edges_on_line (K := K) y.1)
      congr 1
      ext p
      simp)
  have hXW := hE.entropy_comp hμ (fun p => (p.1, p.2.1)) (Fintype.card K - 1)
    (fun x y hxy => by
      refine Eq.trans ?_ (card_edges_point_line (K := K) ((lineIncidence_iff x y).1 hxy).1)
      congr 1
      ext p
      simp)
  have hYW := hE.entropy_comp hμ (fun p => (p.2, p.2.1)) (Fintype.card K / 2)
    (fun x y _ => by
      refine Eq.trans ?_ ((card_filter_snd (E := lineIncidence) y).trans (hb.2 y))
      congr 1
      ext p
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, by rw [h2]⟩)
  have hXYW := hE.entropy_comp hμ (fun p => (p.1, p.2, p.2.1)) 1
    (fun x y hxy => by
      refine Eq.trans ?_ (card_filter_id x y hxy)
      congr 1
      ext p
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        exact ⟨h1, Prod.ext h2 h3⟩
      · rintro ⟨h1, h2⟩
        subst h2
        exact ⟨h1, rfl, rfl, rfl⟩)
  have hYX := hE.entropy_comp hμ (fun p => (p.2, p.1)) 1
    (fun x y hxy => by
      refine Eq.trans ?_ (card_filter_id x y hxy)
      congr 1
      ext p
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, Prod.ext h3 h2⟩
      · rintro ⟨h1, h2⟩
        subst h2
        exact ⟨h1, rfl, rfl⟩)
  obtain ⟨m, hm⟩ := two_dvd_card (K := K)
  have hm' : ((Fintype.card K / 2 : ℕ) : ℝ) = (Fintype.card K : ℝ) / 2 := by
    rw [hm, Nat.mul_div_cancel_left _ two_pos]
    push_cast
    ring
  have hEc := edgeCount_lineIncidence (K := K)
  push_cast [Nat.cast_sub hQ1, Nat.cast_one] at hX hY hW hXW hYW hXYW hYX hpair
  rw [hm'] at hYW
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq4 : (4 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hQ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 1 := by linarith
  have hEc' : q ^ 2 * (q ^ 2 - 1) = q ^ 2 * ((q + 1) * (q - 1)) := by ring
  rw [hEc, hEc'] at hpair hW hXW hYW hXYW hYX
  have hlogE : log (q ^ 2 * ((q + 1) * (q - 1))) = 2 * log q + log (q + 1) + log (q - 1) := by
    rw [log_mul (by positivity) (by positivity), log_mul hq2.ne' hq1.ne', log_pow]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX, log_pow]
    push_cast
    ring
  · rw [hY, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul hq1.ne' two_ne_zero]
    ring
  · rw [hpair, hlogE]
  · have e : entropy μ (fun ω => (Y ω).1) = log (q ^ 2 * ((q + 1) * (q - 1)) / ((q - 1) * q)) :=
      hW
    rw [e, show q ^ 2 * ((q + 1) * (q - 1)) / ((q - 1) * q) = q * (q + 1) by
      field_simp, log_mul hq0.ne' hq2.ne']
  · have e : entropy μ (fun ω => (X ω, (Y ω).1)) =
        log (q ^ 2 * ((q + 1) * (q - 1)) / (q - 1)) := hXW
    rw [e, show q ^ 2 * ((q + 1) * (q - 1)) / (q - 1) = q ^ 2 * (q + 1) by
      field_simp, log_mul (by positivity) hq2.ne', log_pow]
    push_cast
    ring
  · have e : entropy μ (fun ω => (Y ω, (Y ω).1)) =
        log (q ^ 2 * ((q + 1) * (q - 1)) / (q / 2)) := hYW
    rw [e, show q ^ 2 * ((q + 1) * (q - 1)) / (q / 2) = 2 * q * ((q + 1) * (q - 1)) by
      field_simp, log_mul (by positivity) (by positivity), log_mul two_ne_zero hq0.ne',
      log_mul hq2.ne' hq1.ne']
    ring
  · have e : entropy μ (fun ω => (X ω, Y ω, (Y ω).1)) =
        log (q ^ 2 * ((q + 1) * (q - 1)) / 1) := hXYW
    rw [e, div_one, hlogE]
  · have e : entropy μ (fun ω => (Y ω, X ω)) = log (q ^ 2 * ((q + 1) * (q - 1)) / 1) := hYX
    rw [e, div_one, hlogE]

theorem lineIncidence_shape (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    mutualInfo μ X Y = log (2 * (Fintype.card K : ℝ)) ∧
    entropy μ (fun ω => (X ω, Y ω)) =
      log ((Fintype.card K : ℝ) ^ 2 * ((Fintype.card K : ℝ) ^ 2 - 1)) ∧
    minimalShape μ X Y (2 / 5) (1 / 5) + log (Fintype.card K : ℝ) / 5 - log 2 ≤
      shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) := by
  obtain ⟨eX, eY, eXY, eW, eXW, eYW, eXYW, eYX⟩ := lineIncidence_entropies hQ hμ hE
  have hpair := hE.entropy_pair hμ
  rw [edgeCount_lineIncidence] at hpair
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq4 : (4 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hQ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have ha1 : log (q + 1) ≤ log q + log 2 := by
    rw [← log_mul hq0.ne' two_ne_zero]
    exact log_le_log (by linarith) (by linarith)
  have ha2 : log q ≤ log 2 + log (q - 1) := by
    rw [← log_mul two_ne_zero hq1.ne']
    exact log_le_log hq0 (by linarith)
  have hc : 0 ≤ log 2 := log_nonneg one_le_two
  refine ⟨?_, hpair, ?_⟩
  · rw [mutualInfo, eX, eY, eXY, log_mul two_ne_zero hq0.ne']
    ring
  · simp only [shapeValue, minimalShape, condEntropy, condMutualInfo, mutualInfo, eX, eY, eXY,
      eW, eXW, eYW, eXYW, eYX]
    apply max_three_le <;> linarith

theorem max_three_eq {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : max a (max b c) = c := by
  rw [max_eq_right hb, max_eq_right ha]

theorem lineIncidence_shape_eq (hQ : 4 ≤ Fintype.card K) (hμ : IsLaw μ)
    (hE : IsUniformEdge lineIncidence μ X Y) :
    shapeValue μ X Y (fun ω => (Y ω).1) (2 / 5) (1 / 5) =
      minimalShape μ X Y (2 / 5) (1 / 5) +
        log ((Fintype.card K : ℝ) ^ 2 / (16 * ((Fintype.card K : ℝ) + 1))) / 5 := by
  obtain ⟨eX, eY, eXY, eW, eXW, eYW, eXYW, eYX⟩ := lineIncidence_entropies hQ hμ hE
  set q : ℝ := (Fintype.card K : ℝ) with hq
  have hq4 : (4 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hQ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q + 1 := by linarith
  have hb1 : log q ≤ log (q + 1) := log_le_log hq0 (by linarith)
  have ha2 : log q ≤ log 2 + log (q - 1) := by
    rw [← log_mul two_ne_zero hq1.ne']
    exact log_le_log hq0 (by linarith)
  have hc : 0 ≤ log 2 := log_nonneg one_le_two
  have hd : log (q ^ 2 / (16 * (q + 1))) = 2 * log q - 4 * log 2 - log (q + 1) := by
    rw [log_div (pow_pos hq0 2).ne' (mul_pos (by norm_num) hq2).ne',
      log_mul (by norm_num) hq2.ne', log_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    ring
  simp only [shapeValue, minimalShape, condEntropy, condMutualInfo, mutualInfo, eX, eY, eXY,
    eW, eXW, eYW, eXYW, eYX, hd]
  rw [max_three_eq] <;> linarith

end Law

theorem two_mul_log_le (x : ℝ) (hx : 0 ≤ x) : log (4 * x) ≤ 4 * √x := by
  have h := log_le_rpow_div (x := 4 * x) (by positivity) (ε := 1 / 2) (by norm_num)
  rw [← sqrt_eq_rpow, sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h
  linarith

theorem exists_galoisField_gap (C D : ℝ) :
    ∃ s : ℕ, 2 ≤ s ∧ |C| * log (4 * (s * log 2)) + D < s * log 2 / 5 - log 2 := by
  set T : ℝ := 40 * |C| + 10 * |D| + 10 with hT
  have hT1 : 1 ≤ T := by
    have := abs_nonneg C
    have := abs_nonneg D
    linarith
  obtain ⟨s, hs⟩ := exists_nat_gt (2 * T ^ 2 + 2)
  have hl2 : (1 / 2 : ℝ) < log 2 := by linarith [log_two_gt_d9]
  have hl2' : log 2 < 1 := by linarith [log_two_lt_d9]
  refine ⟨s, ?_, ?_⟩
  · have : (2 : ℝ) < s := by nlinarith
    exact_mod_cast this.le
  · set l : ℝ := s * log 2 with hl
    have hlT : T ^ 2 ≤ l := by
      rw [hl]
      nlinarith
    have hsq : T ≤ √l := by
      rw [show T = √(T ^ 2) by rw [sqrt_sq (by linarith)]]
      exact sqrt_le_sqrt hlT
    have hl0 : 0 ≤ l := by nlinarith
    have hlog4 : 0 ≤ log (4 * l) := log_nonneg (by nlinarith)
    have h1 : |C| * log (4 * l) ≤ |C| * (4 * √l) :=
      mul_le_mul_of_nonneg_left (two_mul_log_le l hl0) (abs_nonneg C)
    have hsl : √l * √l = l := mul_self_sqrt hl0
    have h2 : D ≤ |D| := le_abs_self D
    have h3 : 0 ≤ |C| := abs_nonneg C
    have h4 : 0 ≤ |D| := abs_nonneg D
    have h5 : 1 ≤ √l := le_trans hT1 hsq
    nlinarith

theorem unbalanced_expander_shape_gap : UnbalancedExpanderShapeGap := by
  refine ⟨fun K _ _ _ _ hQ => ?_, fun C D => ?_⟩
  · refine ⟨isBiregular_lineIncidence, singularValue_lineIncidence hQ, ?_,
      fun μ X Y hμ hE => ⟨(lineIncidence_shape hQ hμ hE).1, (lineIncidence_shape hQ hμ hE).2.1,
        lineIncidence_shape_eq hQ hμ hE⟩⟩
    rw [singularValue_lineIncidence hQ]
    have : (4 : ℝ) ≤ Fintype.card K := by exact_mod_cast hQ
    linarith
  · obtain ⟨s, hs2, hgap⟩ := exists_galoisField_gap C D
    let _ : Fintype (GaloisField 2 s) := Fintype.ofFinite _
    classical
    have hcard : Fintype.card (GaloisField 2 s) = 2 ^ s := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 s (by omega)]
    have hQ : 4 ≤ Fintype.card (GaloisField 2 s) := by
      rw [hcard]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hs2
    have hpos : 0 < edgeCount (lineIncidence (K := GaloisField 2 s)) := by
      have := edgeCount_lineIncidence (K := GaloisField 2 s)
      have h4 : (4 : ℝ) ≤ Fintype.card (GaloisField 2 s) := by exact_mod_cast hQ
      have : (0 : ℝ) < edgeCount (lineIncidence (K := GaloisField 2 s)) := by
        rw [this]
        have h16 : (16 : ℝ) ≤ (Fintype.card (GaloisField 2 s) : ℝ) ^ 2 := by nlinarith
        exact mul_pos (by positivity) (by linarith)
      exact_mod_cast this
    obtain ⟨Ω, _, μ, X, Y, hμ, hE⟩ := exists_isUniformEdge _ hpos
    refine ⟨GaloisField 2 s, inferInstance, inferInstance, inferInstance, inferInstance, hQ, Ω,
      inferInstance, μ, X, Y, hμ, hE, ?_⟩
    obtain ⟨-, hH, hgap'⟩ := lineIncidence_shape hQ hμ hE
    set q : ℝ := (Fintype.card (GaloisField 2 s) : ℝ) with hq
    have hq4 : (4 : ℝ) ≤ q := by rw [hq]; exact_mod_cast hQ
    have h16 : (16 : ℝ) ≤ q ^ 2 := by nlinarith
    have hEpos : 0 < q ^ 2 * (q ^ 2 - 1) := mul_pos (by positivity) (by linarith)
    have hlq : log q = s * log 2 := by
      rw [hq, hcard]
      push_cast
      rw [log_pow]
    have hH1 : 1 ≤ log (q ^ 2 * (q ^ 2 - 1)) := by
      rw [le_log_iff_exp_le hEpos]
      have := exp_one_lt_d9
      nlinarith
    have hH2 : log (q ^ 2 * (q ^ 2 - 1)) ≤ 4 * log q := by
      rw [show 4 * log q = log (q ^ 4) by rw [log_pow]; push_cast; ring]
      exact log_le_log hEpos (by nlinarith)
    have hCH : C * log (entropy μ (fun ω => (X ω, Y ω))) ≤ |C| * log (4 * log q) := by
      rw [hH]
      calc C * log (log (q ^ 2 * (q ^ 2 - 1))) ≤ |C| * log (log (q ^ 2 * (q ^ 2 - 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (log_nonneg hH1)
        _ ≤ |C| * log (4 * log q) :=
            mul_le_mul_of_nonneg_left (log_le_log (by linarith) hH2) (abs_nonneg C)
    rw [hlq] at hCH hgap'
    linarith

end

end B0165
