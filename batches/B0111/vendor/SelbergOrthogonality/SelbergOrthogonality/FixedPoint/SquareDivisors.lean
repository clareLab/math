module

public import SelbergOrthogonality.FixedPoint.ExpSum
public import SelbergOrthogonality.FixedPoint.Squarefree

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

theorem inv_sq_second_diff {s : ℝ} (hs : 2 ≤ s) :
    4 / s ^ 4 ≤ 1 / (s - 1) ^ 2 - 2 / s ^ 2 + 1 / (s + 1) ^ 2 ∧
      1 / (s - 1) ^ 2 - 2 / s ^ 2 + 1 / (s + 1) ^ 2 ≤ 24 / s ^ 4 := by
  have h1 : s - 1 ≠ 0 := by linarith
  have h2 : s ≠ 0 := by linarith
  have h3 : s + 1 ≠ 0 := by linarith
  have h4 : s ^ 2 - 1 ≠ 0 := by nlinarith
  have e : 1 / (s - 1) ^ 2 - 2 / s ^ 2 + 1 / (s + 1) ^ 2 = (6 * s ^ 2 - 2) / (s ^ 2 * (s ^ 2 - 1) ^ 2) := by
    field_simp
    ring
  have hp : 0 < s ^ 2 * (s ^ 2 - 1) ^ 2 := by positivity
  have hs4 : 0 < s ^ 4 := by positivity
  rw [e]
  constructor
  · rw [div_le_div_iff₀ hs4 hp]
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), mul_pos hs4 hs4]
  · rw [div_le_div_iff₀ hp hs4]
    have hs2 : 4 ≤ s ^ 2 := by nlinarith
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2), mul_pos hs4 hs4]

theorem inv_sq_exp_sum {h x : ℝ} (hh : 1 ≤ h) (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M)
    (hsmall : 4 * (h * x) / (2 * M + 1 : ℝ) ^ 4 ≤ 1 / 4) :
    ‖∑ j ∈ range M, ex (h * x / ((M + j : ℕ) : ℝ) ^ 2)‖ ≤
      192 * √(h * x) / M + 36 * (M : ℝ) ^ 2 / √(h * x) := by
  have hhx : 0 < h * x := by positivity
  set q := √(h * x) with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hhx
  have hq2 : q ^ 2 = h * x := Real.sq_sqrt hhx.le
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set lam := 4 * (h * x) / (2 * M + 1 : ℝ) ^ 4 with hlam
  set μ := 24 * (h * x) / ((M : ℝ) + 1) ^ 4 with hμ
  have hl0 : 0 < lam := by positivity
  have htest := second_difference_test (φ := fun j => h * x / ((M + j : ℕ) : ℝ) ^ 2) (N := M)
    (μ := μ) hl0 hsmall (by
      intro n hn
      have hn' : (n : ℝ) + 1 ≤ M := by exact_mod_cast hn
      have hs : (2 : ℝ) ≤ (M : ℝ) + n + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      obtain ⟨b1, b2⟩ := inv_sq_second_diff hs
      have e : (h * x / ((M + (n + 2) : ℕ) : ℝ) ^ 2 - h * x / ((M + (n + 1) : ℕ) : ℝ) ^ 2) -
          (h * x / ((M + (n + 1) : ℕ) : ℝ) ^ 2 - h * x / ((M + n : ℕ) : ℝ) ^ 2) =
          h * x * (1 / ((M : ℝ) + n + 1 - 1) ^ 2 - 2 / ((M : ℝ) + n + 1) ^ 2 +
            1 / ((M : ℝ) + n + 1 + 1) ^ 2) := by
        push_cast
        ring_nf
      rw [e]
      have hsM : (M : ℝ) + 1 ≤ (M : ℝ) + n + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hs2M : (M : ℝ) + n + 1 ≤ 2 * M + 1 := by linarith
      constructor
      · calc lam = h * x * (4 / (2 * M + 1 : ℝ) ^ 4) := by rw [hlam]; ring
          _ ≤ h * x * (4 / ((M : ℝ) + n + 1) ^ 4) := by
            gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_left b1 hhx.le
      · calc _ ≤ h * x * (24 / ((M : ℝ) + n + 1) ^ 4) := mul_le_mul_of_nonneg_left b2 hhx.le
          _ ≤ h * x * (24 / ((M : ℝ) + 1) ^ 4) := by gcongr
          _ = μ := by rw [hμ]; ring)
  refine htest.trans ?_
  have hsq : lam ^ (1 / 2 : ℝ) = 2 * q / (2 * M + 1 : ℝ) ^ 2 := by
    rw [← Real.sqrt_eq_rpow, hlam, ← hq2]
    rw [show 4 * q ^ 2 / (2 * (M : ℝ) + 1) ^ 4 = (2 * q / (2 * M + 1 : ℝ) ^ 2) ^ 2 by
      field_simp
      ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq, hμ, ← hq2]
  have hM0 : (0 : ℝ) < M := by linarith
  rw [div_le_iff₀ (by positivity)]
  have key1 : 2 * (24 * q ^ 2 / ((M : ℝ) + 1) ^ 4 * M) * (2 * M + 1) ^ 2 ≤ 192 * q ^ 2 / M := by
    rw [div_mul_eq_mul_div, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hM0]
    have : (M : ℝ) * (2 * M + 1) ≤ 2 * ((M : ℝ) + 1) ^ 2 := by nlinarith
    have h2 : ((M : ℝ) * (2 * M + 1)) ^ 2 ≤ (2 * ((M : ℝ) + 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    nlinarith [sq_nonneg q, mul_nonneg (sq_nonneg q) (sub_nonneg.mpr h2)]
  have key2 : 2 * 2 * (2 * (M : ℝ) + 1) ^ 2 ≤ 36 * (M : ℝ) ^ 2 := by nlinarith
  have e1 : (192 * q / M + 36 * (M : ℝ) ^ 2 / q) * (2 * q / (2 * M + 1) ^ 2) * ((2 * M + 1) ^ 2 / 2) =
      192 * q ^ 2 / M + 36 * (M : ℝ) ^ 2 := by
    field_simp
  have hpos : (0 : ℝ) < (2 * M + 1) ^ 2 / 2 := by positivity
  rw [← mul_le_mul_iff_of_pos_right hpos, e1]
  have e2 : 4 * (24 * q ^ 2 / ((M : ℝ) + 1) ^ 4 * M + 2) * ((2 * M + 1) ^ 2 / 2) =
      2 * (24 * q ^ 2 / ((M : ℝ) + 1) ^ 4 * M) * (2 * M + 1) ^ 2 + 2 * 2 * (2 * (M : ℝ) + 1) ^ 2 := by
    ring
  rw [e2]
  linarith

theorem norm_sum_ex_conj (f : ℕ → ℝ) (s : Finset ℕ) :
    ‖∑ m ∈ s, ex (-f m)‖ = ‖∑ m ∈ s, ex (f m)‖ := by
  simp_rw [ex_neg]
  rw [← map_sum, Complex.norm_conj]

theorem norm_sq_sum_ex (θ : ℝ) (R : ℕ) :
    (((‖∑ a ∈ range R, ex (a * θ)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ a ∈ range R, ∑ b ∈ range R, ex (((a : ℝ) - b) * θ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [← ex_neg, ← ex_add]
  congr 1
  ring

theorem count_good {x Y B : ℝ} (hY : 0 ≤ Y) (hB : 0 ≤ B) {M R : ℕ} (hR : 1 ≤ R)
    (hM : 1 ≤ M)
    (hexp : ∀ h : ℕ, 1 ≤ h → h < R → ‖∑ j ∈ range M, ex (h * x / ((M + j : ℕ) : ℝ) ^ 2)‖ ≤ B)
    (hθ : 4 * π * R * Y ≤ (M : ℝ) ^ 2) (G : Finset ℕ) (hG : G ⊆ Ico M (2 * M))
    (hgood : ∀ m ∈ G, ∃ r : ℕ, x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y) :
    (#G : ℝ) ≤ 4 * M / R + 4 * B := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set z : ℕ → ℂ := fun m => ∑ a ∈ range R, ex (a * (x / (m : ℝ) ^ 2)) with hz
  have hlow : ∀ m ∈ G, (R : ℝ) / 2 ≤ ‖z m‖ := by
    intro m hm
    obtain ⟨r, hr1, hr2⟩ := hgood m hm
    have hmM : M ≤ m := (mem_Ico.mp (hG hm)).1
    have hmM' : (M : ℝ) ≤ m := by exact_mod_cast hmM
    have hm0 : (0 : ℝ) < m := by linarith
    set θ := (r : ℝ) - x / (m : ℝ) ^ 2 with hθdef
    have hθ0 : 0 ≤ θ := by
      rw [hθdef, sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    have hθ1 : θ ≤ Y / (M : ℝ) ^ 2 := by
      have h1 : θ < Y / (m : ℝ) ^ 2 := by
        rw [hθdef, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ (by positivity)]
        linarith
      have h2 : Y / (m : ℝ) ^ 2 ≤ Y / (M : ℝ) ^ 2 := by gcongr
      linarith
    have hterm : ∀ a ∈ range R, ‖ex (a * (x / (m : ℝ) ^ 2)) - 1‖ ≤ 1 / 2 := by
      intro a ha
      have haR : (a : ℝ) ≤ R := by exact_mod_cast (mem_range.mp ha).le
      have e : (a : ℝ) * (x / (m : ℝ) ^ 2) = -(a * θ) + (((a * r : ℕ) : ℤ) : ℝ) := by
        rw [hθdef]
        push_cast
        ring
      rw [e, ex_add, ex_intCast, mul_one]
      refine (norm_ex_sub_one_le _).trans ?_
      rw [abs_neg, abs_of_nonneg (by positivity)]
      calc 2 * π * (a * θ) ≤ 2 * π * (R * (Y / (M : ℝ) ^ 2)) := by gcongr
        _ = (4 * π * R * Y) / (M : ℝ) ^ 2 / 2 := by ring
        _ ≤ (M : ℝ) ^ 2 / (M : ℝ) ^ 2 / 2 := by gcongr
        _ = 1 / 2 := by field_simp
    have hdiff : ‖z m - R‖ ≤ R / 2 := by
      have : z m - R = ∑ a ∈ range R, (ex (a * (x / (m : ℝ) ^ 2)) - 1) := by
        show (∑ a ∈ range R, ex (a * (x / (m : ℝ) ^ 2))) - (R : ℂ) = _
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
      rw [this]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ a ∈ range R, ‖ex (a * (x / (m : ℝ) ^ 2)) - 1‖ ≤ ∑ a ∈ range R, (1 / 2 : ℝ) :=
            sum_le_sum hterm
        _ = R / 2 := by simp; ring
    have := norm_sub_norm_le (R : ℂ) (z m)
    rw [Complex.norm_natCast, norm_sub_rev] at this
    linarith
  have hsecond : ∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2 ≤ R * M + R ^ 2 * B := by
    have hc : ((∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ range R, ∑ b ∈ range R, ∑ m ∈ Ico M (2 * M), ex (((a : ℝ) - b) * (x / (m : ℝ) ^ 2)) := by
      rw [Complex.ofReal_sum]
      refine (sum_congr rfl (fun (m : ℕ) _ => norm_sq_sum_ex (x / (m : ℝ) ^ 2) R)).trans ?_
      rw [sum_comm]
      refine sum_congr rfl (fun a _ => ?_)
      rw [sum_comm]
    have hnn : 0 ≤ ∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
    have hbound : ∀ a ∈ range R, ∀ b ∈ range R,
        ‖∑ m ∈ Ico M (2 * M), ex (((a : ℝ) - b) * (x / (m : ℝ) ^ 2))‖ ≤
          (if a = b then (M : ℝ) else 0) + B := by
      intro a ha b hb
      have hshift : ∀ f : ℕ → ℂ, ∑ m ∈ Ico M (2 * M), f m = ∑ j ∈ range M, f (M + j) := by
        intro f
        rw [sum_Ico_eq_sum_range, show 2 * M - M = M by omega]
      rcases lt_trichotomy a b with hab | hab | hab
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hab.ne)]
        have e : ∀ m : ℕ, ((a : ℝ) - b) * (x / (m : ℝ) ^ 2) = -(((b - a : ℕ) : ℝ) * x / (m : ℝ) ^ 2) := by
          intro m
          rw [Nat.cast_sub hab.le]
          ring
        simp_rw [e]
        rw [norm_sum_ex_conj (fun m : ℕ => ((b - a : ℕ) : ℝ) * x / (m : ℝ) ^ 2), hshift
          (fun m => ex (((b - a : ℕ) : ℝ) * x / (m : ℝ) ^ 2))]
        have := hexp (b - a) (by omega) (by have := mem_range.mp hb; omega)
        simp only [Nat.cast_add] at this ⊢
        linarith
      · subst hab
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        simp only [sub_self, zero_mul, ex_zero, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [show 2 * M - M = M by omega, Complex.norm_natCast]
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hab.ne')]
        have e : ∀ m : ℕ, ((a : ℝ) - b) * (x / (m : ℝ) ^ 2) = ((a - b : ℕ) : ℝ) * x / (m : ℝ) ^ 2 := by
          intro m
          rw [Nat.cast_sub hab.le]
          ring
        simp_rw [e]
        rw [hshift (fun m => ex (((a - b : ℕ) : ℝ) * x / (m : ℝ) ^ 2))]
        have := hexp (a - b) (by omega) (by have := mem_range.mp ha; omega)
        simp only [Nat.cast_add] at this ⊢
        linarith
    calc ∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2 = ‖((∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ ≤ ∑ a ∈ range R, ∑ b ∈ range R, ((if a = b then (M : ℝ) else 0) + B) := by
          rw [hc]
          refine (norm_sum_le _ _).trans (sum_le_sum (fun a ha => ?_))
          exact (norm_sum_le _ _).trans (sum_le_sum (fun b hb => hbound a ha b hb))
      _ = R * M + R ^ 2 * B := by
          simp only [sum_add_distrib, sum_ite_eq, mem_range, sum_const, card_range, nsmul_eq_mul]
          rw [sum_congr rfl (fun a ha => ite_eq_left_iff.mpr (fun h => absurd (mem_range.mp ha) h))]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
  have hcount : (#G : ℝ) ≤ ∑ m ∈ G, 4 * ‖z m‖ ^ 2 / (R : ℝ) ^ 2 := by
    have : ∀ m ∈ G, (1 : ℝ) ≤ 4 * ‖z m‖ ^ 2 / (R : ℝ) ^ 2 := by
      intro m hm
      rw [le_div_iff₀ (by positivity)]
      have := hlow m hm
      nlinarith
    have := sum_le_sum this
    simpa using this
  have hsub : ∑ m ∈ G, 4 * ‖z m‖ ^ 2 / (R : ℝ) ^ 2 ≤ ∑ m ∈ Ico M (2 * M), 4 * ‖z m‖ ^ 2 / (R : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => by positivity)
  calc (#G : ℝ) ≤ ∑ m ∈ Ico M (2 * M), 4 * ‖z m‖ ^ 2 / (R : ℝ) ^ 2 := hcount.trans hsub
    _ = 4 * (∑ m ∈ Ico M (2 * M), ‖z m‖ ^ 2) / (R : ℝ) ^ 2 := by rw [← sum_div, ← mul_sum]
    _ ≤ 4 * (R * M + R ^ 2 * B) / (R : ℝ) ^ 2 := by gcongr
    _ = 4 * M / R + 4 * B := by field_simp

theorem card_mult_le {S : Finset ℕ} {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (hS : ∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y) {m : ℕ} (hm : 1 ≤ m) :
    (#(S.filter (fun n => m ^ 2 ∣ n)) : ℝ) ≤ Y / (m : ℝ) ^ 2 + 1 := by
  classical
  set F := S.filter (fun n => m ^ 2 ∣ n)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hinj : Set.InjOn (fun n => n / m ^ 2) F := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    simp only at hab
    rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab]
  rw [← card_image_of_injOn hinj]
  apply card_le_of_mem (x := x / (m : ℝ) ^ 2) (by positivity) (by positivity)
  intro q hq
  obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
  have hdvd := (mem_filter.mp hn).2
  have hnS := hS n (mem_filter.mp hn).1
  have e : ((n / m ^ 2 : ℕ) : ℝ) = (n : ℝ) / (m : ℝ) ^ 2 := by
    rw [Nat.cast_div hdvd (by rw [Nat.cast_pow]; exact hm2.ne')]
    push_cast
    ring
  rw [e, ← add_div]
  constructor
  · gcongr
    exact hnS.1
  · gcongr
    exact hnS.2

theorem card_block_large {x Y : ℝ} (hx : 0 < x) (hY : 0 ≤ Y) {M : ℕ} (hM : 1 ≤ M)
    (G : Finset ℕ) (hG : G ⊆ Ico M (2 * M))
    (hgood : ∀ m ∈ G, ∃ r : ℕ, x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y) :
    (#G : ℝ) ≤ (x + Y) / (M : ℝ) ^ 2 * (Y / (2 * M) + 1) := by
  classical
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set R0 := ⌊(x + Y) / (M : ℝ) ^ 2⌋₊
  set P : ℕ → ℕ → Prop := fun r m => x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y with hP
  have hsub : G ⊆ (Icc 1 R0).biUnion (fun r => G.filter (P r)) := by
    intro m hm
    obtain ⟨r, hr1, hr2⟩ := hgood m hm
    have hmM : (M : ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp (hG hm)).1
    rw [mem_biUnion]
    refine ⟨r, mem_Icc.mpr ⟨?_, ?_⟩, mem_filter.mpr ⟨hm, hr1, hr2⟩⟩
    · rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        simp at hr1
        linarith
      · exact h
    · apply Nat.le_floor
      rw [le_div_iff₀ (by positivity)]
      have : (r : ℝ) * (M : ℝ) ^ 2 ≤ r * (m : ℝ) ^ 2 := by gcongr
      linarith
  have hfib : ∀ r ∈ Icc 1 R0, (#(G.filter (P r)) : ℝ) ≤ Y / (2 * M) + 1 := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp hr).1
    apply card_le_of_diam (by positivity)
    intro a ha b hb hab
    rw [mem_filter] at ha hb
    have haM : (M : ℝ) ≤ a := by exact_mod_cast (mem_Ico.mp (hG ha.1)).1
    have hbM : (M : ℝ) ≤ b := by exact_mod_cast (mem_Ico.mp (hG hb.1)).1
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hP1 := ha.2.1
    have hP2 := hb.2.2
    have e : (r : ℝ) * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) = r * (b : ℝ) ^ 2 - r * (a : ℝ) ^ 2 := by ring
    have h1 : (r : ℝ) * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) < Y := by linarith
    have hba : 0 ≤ (b : ℝ) - a := by linarith
    have h2 : ((b : ℝ) - a) * (2 * M) ≤ (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (show 2 * (M : ℝ) ≤ b + a by linarith) hba
      nlinarith
    have hsq : 0 ≤ (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := le_trans (by positivity) h2
    have h3 : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≤ r * ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  calc (#G : ℝ) ≤ #((Icc 1 R0).biUnion (fun r => G.filter (P r))) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ r ∈ Icc 1 R0, (#(G.filter (P r)) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ r ∈ Icc 1 R0, (Y / (2 * M) + 1) := sum_le_sum hfib
    _ = R0 * (Y / (2 * M) + 1) := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ (x + Y) / (M : ℝ) ^ 2 * (Y / (2 * M) + 1) := by
        gcongr
        exact Nat.floor_le (by positivity)

theorem rpow_mul_rpow' {X : ℝ} (hX : 0 < X) (a b c : ℝ) (h : a + b = c) :
    X ^ a * X ^ b = X ^ c := by
  rw [← Real.rpow_add hX, h]

theorem card_block_mid {c X x Y : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X)
    (hx1 : X / c ≤ x) (hx2 : x ≤ c * X) (hY : 0 ≤ Y) (hY2 : Y ≤ c * X ^ (0.3 : ℝ))
    (hX1 : 4 * π * c ≤ X ^ (0.18 : ℝ)) (hX2 : c ≤ X ^ (0.06 : ℝ))
    {M : ℕ} (hM1 : X ^ (0.29 : ℝ) < M) (hM2 : (M : ℝ) < X ^ (0.355 : ℝ))
    (G : Finset ℕ) (hG : G ⊆ Ico M (2 * M))
    (hgood : ∀ m ∈ G, ∃ r : ℕ, x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y) :
    (#G : ℝ) ≤ (8 + 912 * c) * X ^ (0.29 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hc0 : 0 < c := by linarith
  have hx : 0 < x := lt_of_lt_of_le (div_pos hX0 hc0) hx1
  have hp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hX0 a
  have hmono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hX h
  have hM0 : (0 : ℝ) < M := lt_trans (hp _) hM1
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      simp at hM0
    · exact h
  set y := X ^ (0.1 : ℝ) with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow hX (by norm_num)
  set R := ⌊y⌋₊ with hRdef
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hy1)
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hRle : (R : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hRge : y ≤ 2 * R := by
    have := Nat.lt_floor_add_one y
    linarith
  have hMsq : X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ) ≤ (M : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hM1.le hM1.le (hp _).le hM0.le
  have hθ : 4 * π * R * Y ≤ (M : ℝ) ^ 2 := by
    calc 4 * π * R * Y ≤ 4 * π * y * (c * X ^ (0.3 : ℝ)) := by gcongr
      _ = (4 * π * c) * (y * X ^ (0.3 : ℝ)) := by ring
      _ = (4 * π * c) * X ^ (0.4 : ℝ) := by
          rw [hydef, rpow_mul_rpow' hX0 (0.1 : ℝ) (0.3 : ℝ) (0.4 : ℝ) (by norm_num)]
      _ ≤ X ^ (0.18 : ℝ) * X ^ (0.4 : ℝ) := by gcongr
      _ = X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ) := by
          rw [rpow_mul_rpow' hX0 (0.18 : ℝ) (0.4 : ℝ) (0.58 : ℝ) (by norm_num),
            rpow_mul_rpow' hX0 (0.29 : ℝ) (0.29 : ℝ) (0.58 : ℝ) (by norm_num)]
      _ ≤ (M : ℝ) ^ 2 := hMsq
  have hM4 : X ^ (1.16 : ℝ) ≤ (M : ℝ) ^ 4 := by
    have : X ^ (1.16 : ℝ) = (X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ)) * (X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ)) := by
      rw [rpow_mul_rpow' hX0 (0.29 : ℝ) (0.29 : ℝ) (0.58 : ℝ) (by norm_num),
        rpow_mul_rpow' hX0 (0.58 : ℝ) (0.58 : ℝ) (1.16 : ℝ) (by norm_num)]
    rw [this, show (M : ℝ) ^ 4 = (M : ℝ) ^ 2 * (M : ℝ) ^ 2 by ring]
    exact mul_le_mul hMsq hMsq (by positivity) (by positivity)
  have hsmall : ∀ h : ℕ, 1 ≤ h → h < R → 4 * ((h : ℝ) * x) / (2 * M + 1 : ℝ) ^ 4 ≤ 1 / 4 := by
    intro h _ hhR
    have hhR' : (h : ℝ) ≤ R := by exact_mod_cast hhR.le
    rw [div_le_iff₀ (by positivity)]
    have h1 : (h : ℝ) * x ≤ y * (c * X) := by
      calc (h : ℝ) * x ≤ R * x := by gcongr
        _ ≤ y * (c * X) := by gcongr
    have h2 : y * (c * X) ≤ X ^ (1.16 : ℝ) := by
      calc y * (c * X) = c * (y * X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = c * X ^ (1.1 : ℝ) := by
            rw [hydef, rpow_mul_rpow' hX0 (0.1 : ℝ) (1 : ℝ) (1.1 : ℝ) (by norm_num)]
        _ ≤ X ^ (0.06 : ℝ) * X ^ (1.1 : ℝ) := by gcongr
        _ = X ^ (1.16 : ℝ) := rpow_mul_rpow' hX0 (0.06 : ℝ) (1.1 : ℝ) (1.16 : ℝ) (by norm_num)
    have h3 : 16 * (M : ℝ) ^ 4 ≤ (2 * M + 1 : ℝ) ^ 4 := by
      have : 2 * (M : ℝ) ≤ 2 * M + 1 := by linarith
      have h4 := pow_le_pow_left₀ (by positivity) this 4
      have e : (2 * (M : ℝ)) ^ 4 = 16 * (M : ℝ) ^ 4 := by ring
      linarith
    linarith
  set B := 192 * √(R * x) / M + 36 * (M : ℝ) ^ 2 / √x with hB
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have hexp : ∀ h : ℕ, 1 ≤ h → h < R →
      ‖∑ j ∈ range M, ex (h * x / ((M + j : ℕ) : ℝ) ^ 2)‖ ≤ B := by
    intro h hh hhR
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hhR' : (h : ℝ) ≤ R := by exact_mod_cast hhR.le
    refine (inv_sq_exp_sum hh' hx hM (hsmall h hh hhR)).trans ?_
    have s1 : √((h : ℝ) * x) ≤ √(R * x) := Real.sqrt_le_sqrt (by gcongr)
    have s2 : √x ≤ √((h : ℝ) * x) := Real.sqrt_le_sqrt (le_mul_of_one_le_left hx.le hh')
    have t1 : 192 * √((h : ℝ) * x) / M ≤ 192 * √(R * x) / M := by gcongr
    have t2 : 36 * (M : ℝ) ^ 2 / √((h : ℝ) * x) ≤ 36 * (M : ℝ) ^ 2 / √x := by gcongr
    rw [hB]
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hcount := count_good hY hB0 hR1 hM hexp hθ G hG hgood
  have b1 : 4 * (M : ℝ) / R ≤ 8 * X ^ (0.29 : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have : X ^ (0.355 : ℝ) ≤ X ^ (0.29 : ℝ) * y := by
      rw [hydef, rpow_mul_rpow' hX0 (0.29 : ℝ) (0.1 : ℝ) (0.39 : ℝ) (by norm_num)]
      exact hmono _ _ (by norm_num)
    have h2 : X ^ (0.29 : ℝ) * y ≤ X ^ (0.29 : ℝ) * (2 * R) :=
      mul_le_mul_of_nonneg_left hRge (hp _).le
    linarith
  have b2 : √(R * x) / M ≤ c * X ^ (0.29 : ℝ) := by
    rw [div_le_iff₀ hM0]
    have hRx : (R : ℝ) * x ≤ (c * X ^ (0.55 : ℝ)) ^ 2 := by
      calc (R : ℝ) * x ≤ y * (c * X) := by gcongr
        _ = c * (y * X ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = c * (X ^ (0.55 : ℝ) * X ^ (0.55 : ℝ)) := by
            rw [hydef, rpow_mul_rpow' hX0 (0.1 : ℝ) (1 : ℝ) (1.1 : ℝ) (by norm_num),
              rpow_mul_rpow' hX0 (0.55 : ℝ) (0.55 : ℝ) (1.1 : ℝ) (by norm_num)]
        _ ≤ c * c * (X ^ (0.55 : ℝ) * X ^ (0.55 : ℝ)) := by
            have : 0 ≤ X ^ (0.55 : ℝ) * X ^ (0.55 : ℝ) := by positivity
            have hcc : c ≤ c * c := by nlinarith
            exact mul_le_mul_of_nonneg_right hcc this
        _ = (c * X ^ (0.55 : ℝ)) ^ 2 := by ring
    have hs : √(R * x) ≤ c * X ^ (0.55 : ℝ) := by
      calc √(R * x) ≤ √((c * X ^ (0.55 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hRx
        _ = c * X ^ (0.55 : ℝ) := Real.sqrt_sq (by positivity)
    have h55 : X ^ (0.55 : ℝ) ≤ X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ) := by
      rw [rpow_mul_rpow' hX0 (0.29 : ℝ) (0.29 : ℝ) (0.58 : ℝ) (by norm_num)]
      exact hmono _ _ (by norm_num)
    have : X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ) ≤ X ^ (0.29 : ℝ) * M :=
      mul_le_mul_of_nonneg_left hM1.le (hp _).le
    calc √(R * x) ≤ c * X ^ (0.55 : ℝ) := hs
      _ ≤ c * (X ^ (0.29 : ℝ) * X ^ (0.29 : ℝ)) := mul_le_mul_of_nonneg_left h55 hc0.le
      _ ≤ c * (X ^ (0.29 : ℝ) * M) := mul_le_mul_of_nonneg_left this hc0.le
      _ = c * X ^ (0.29 : ℝ) * M := by ring
  have b3 : (M : ℝ) ^ 2 / √x ≤ c * X ^ (0.29 : ℝ) := by
    rw [div_le_iff₀ hsx]
    have hsX : X ^ (0.5 : ℝ) ≤ c * √x := by
      rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      calc √X ≤ √((c * √x) ^ 2) := by
            apply Real.sqrt_le_sqrt
            rw [mul_pow, Real.sq_sqrt hx.le]
            have h1 : X ≤ x * c := (div_le_iff₀ hc0).mp hx1
            have h2 : x * c ≤ x * (c * c) := mul_le_mul_of_nonneg_left (by nlinarith) hx.le
            linarith
        _ = c * √x := Real.sqrt_sq (by positivity)
    have hM2' : (M : ℝ) ^ 2 ≤ X ^ (0.29 : ℝ) * X ^ (0.5 : ℝ) := by
      have : (M : ℝ) ^ 2 ≤ X ^ (0.355 : ℝ) * X ^ (0.355 : ℝ) := by
        rw [sq]
        exact mul_le_mul hM2.le hM2.le hM0.le (hp _).le
      rw [rpow_mul_rpow' hX0 (0.355 : ℝ) (0.355 : ℝ) (0.71 : ℝ) (by norm_num)] at this
      rw [rpow_mul_rpow' hX0 (0.29 : ℝ) (0.5 : ℝ) (0.79 : ℝ) (by norm_num)]
      exact this.trans (hmono _ _ (by norm_num))
    have : X ^ (0.29 : ℝ) * X ^ (0.5 : ℝ) ≤ X ^ (0.29 : ℝ) * (c * √x) :=
      mul_le_mul_of_nonneg_left hsX (hp _).le
    calc (M : ℝ) ^ 2 ≤ X ^ (0.29 : ℝ) * (c * √x) := hM2'.trans this
      _ = c * X ^ (0.29 : ℝ) * √x := by ring
  have e2 : B = 192 * (√(R * x) / M) + 36 * ((M : ℝ) ^ 2 / √x) := by
    rw [hB]
    ring
  rw [e2] at hcount
  rw [show (8 + 912 * c) * X ^ (0.29 : ℝ) = 8 * X ^ (0.29 : ℝ) + 768 * (c * X ^ (0.29 : ℝ)) +
    144 * (c * X ^ (0.29 : ℝ)) by ring]
  linarith

theorem nat_log_two_le {N : ℕ} {Z : ℝ} (hZ : 1 ≤ Z) (hN : (N : ℝ) ≤ Z) :
    (Nat.log 2 N : ℝ) ≤ Real.log Z / Real.log 2 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    simp only [Nat.log_zero_right, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg hZ) (Real.log_nonneg (by norm_num))
  · have h1 : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have h2 : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log Z := by
      apply Real.log_le_log (by positivity)
      push_cast at h1
      linarith
    rwa [Real.log_pow] at h2

theorem card_block {c X x Y : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X)
    (hx1 : X / c ≤ x) (hx2 : x ≤ c * X) (hY : 0 ≤ Y) (hY2 : Y ≤ c * X ^ (0.3 : ℝ))
    (hX1 : 4 * π * c ≤ X ^ (0.18 : ℝ)) (hX2 : c ≤ X ^ (0.06 : ℝ))
    {M : ℕ} (hM : 1 ≤ M) (G : Finset ℕ) (hG : G ⊆ Ico M (2 * M))
    (hgood : ∀ m ∈ G, ∃ r : ℕ, x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y) :
    (#G : ℝ) ≤ (8 + 912 * c + 2 * c * (c + 1)) * X ^ (0.29 : ℝ) := by
  have hX0 : 0 < X := by linarith
  have hc0 : 0 < c := by linarith
  have hx : 0 < x := lt_of_lt_of_le (div_pos hX0 hc0) hx1
  have hp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hX0 a
  have hmono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hX h
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : 0 ≤ X ^ (0.29 : ℝ) := (hp _).le
  rcases le_or_gt (M : ℝ) (X ^ (0.29 : ℝ)) with h1 | h1
  · have : (#G : ℝ) ≤ M := by
      have := card_le_card hG
      rw [Nat.card_Ico, show 2 * M - M = M by omega] at this
      exact_mod_cast this
    have : 0 ≤ (912 * c + 2 * c * (c + 1)) * X ^ (0.29 : ℝ) := by positivity
    nlinarith
  rcases lt_or_ge (M : ℝ) (X ^ (0.355 : ℝ)) with h2 | h2
  · have := card_block_mid hc hX hx1 hx2 hY hY2 hX1 hX2 h1 h2 G hG hgood
    have : 0 ≤ 2 * c * (c + 1) * X ^ (0.29 : ℝ) := by positivity
    nlinarith
  · have hb := card_block_large hx hY hM G hG hgood
    have hM2 : X ^ (0.29 : ℝ) * X ^ (0.71 : ℝ) ≤ X ^ (0.29 : ℝ) * (M : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hq
      calc X ^ (0.71 : ℝ) = X ^ (0.355 : ℝ) * X ^ (0.355 : ℝ) :=
            (rpow_mul_rpow' hX0 (0.355 : ℝ) (0.355 : ℝ) (0.71 : ℝ) (by norm_num)).symm
        _ ≤ (M : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul h2 h2 (hp _).le hM0.le
    have hX29 : X = X ^ (0.29 : ℝ) * X ^ (0.71 : ℝ) := by
      rw [rpow_mul_rpow' hX0 (0.29 : ℝ) (0.71 : ℝ) (1 : ℝ) (by norm_num), Real.rpow_one]
    have hX3 : X ^ (0.3 : ℝ) ≤ X := by
      have := hmono 0.3 1 (by norm_num)
      rwa [Real.rpow_one] at this
    have hxY : x + Y ≤ 2 * c * X := by nlinarith
    have hf1 : (x + Y) / (M : ℝ) ^ 2 ≤ 2 * c * X ^ (0.29 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc x + Y ≤ 2 * c * X := hxY
        _ = 2 * c * (X ^ (0.29 : ℝ) * X ^ (0.71 : ℝ)) := by rw [← hX29]
        _ ≤ 2 * c * (X ^ (0.29 : ℝ) * (M : ℝ) ^ 2) := by gcongr
        _ = 2 * c * X ^ (0.29 : ℝ) * (M : ℝ) ^ 2 := by ring
    have hf2 : Y / (2 * M) + 1 ≤ c + 1 := by
      have : Y / (2 * M) ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        have := hmono 0.3 0.355 (by norm_num)
        nlinarith
      linarith
    calc (#G : ℝ) ≤ (x + Y) / (M : ℝ) ^ 2 * (Y / (2 * M) + 1) := hb
      _ ≤ 2 * c * X ^ (0.29 : ℝ) * (c + 1) := by
          apply mul_le_mul hf1 hf2 (by positivity) (by positivity)
      _ ≤ (8 + 912 * c + 2 * c * (c + 1)) * X ^ (0.29 : ℝ) := by
          have : 0 ≤ (8 + 912 * c) * X ^ (0.29 : ℝ) := by positivity
          nlinarith

theorem square_divisors {c : ℝ} (hc : 1 ≤ c) : ∃ K : ℝ, 0 < K ∧ ∀ X x Y : ℝ, 1 ≤ X →
    X / c ≤ x → x ≤ c * X → X ^ (0.3 : ℝ) / c ≤ Y → Y ≤ c * X ^ (0.3 : ℝ) → ∀ S : Finset ℕ,
    (∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y ∧ ∃ m : ℕ, X ^ (1 / 1500 : ℝ) < m ∧ m ^ 2 ∣ n) →
    (#S : ℝ) ≤ K * Y * X ^ (-(1 / 1500 : ℝ)) := by
  classical
  have hc0 : 0 < c := by linarith
  have hev : ∀ᶠ X : ℝ in Filter.atTop, 4 * π * c ≤ X ^ (0.18 : ℝ) ∧ c ≤ X ^ (0.06 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hev
  set X1 := max X0 1 with hX1def
  have hX1 : 1 ≤ X1 := le_max_right _ _
  set K0 := 8 + 912 * c + 2 * c * (c + 1) with hK0
  have hK0pos : 0 < K0 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2c : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
  set C1 := Real.log (2 * c) / Real.log 2 + 1 + 1 / (0.009 * Real.log 2) with hC1
  have hC1a : 0 ≤ Real.log (2 * c) / Real.log 2 := div_nonneg hl2c hl2.le
  have hC1b : 0 < 1 / (0.009 * Real.log 2) := by positivity
  have hC1pos : 0 < C1 := by linarith
  have hX1p : 0 < X1 ^ (1 / 1500 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨(1 + c) * X1 ^ (1 / 1500 : ℝ) + 2 + C1 * K0 * c, by positivity, ?_⟩
  intro X x Y hX hx1 hx2 hY1 hY2 S hS
  have hX0' : 0 < X := by linarith
  have hx : 0 < x := lt_of_lt_of_le (div_pos hX0' hc0) hx1
  have hp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hX0' a
  have hmono : ∀ a b : ℝ, a ≤ b → X ^ a ≤ X ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hX h
  have hY0 : 0 < Y := lt_of_lt_of_le (div_pos (hp _) hc0) hY1
  have hneg : X ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ)) = 1 := by
    rw [← Real.rpow_add hX0']
    norm_num
  have hS' : ∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y := fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩
  have hcY : 1 ≤ c * Y := by
    have h1 : 1 ≤ X ^ (0.3 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have h2 := (div_le_iff₀ hc0).mp hY1
    linarith
  have hE : 0 < X ^ (-(1 / 1500 : ℝ)) := hp _
  have hrest : 0 ≤ (2 + C1 * K0 * c) * Y * X ^ (-(1 / 1500 : ℝ)) := by positivity
  have hsplitK : ((1 + c) * X1 ^ (1 / 1500 : ℝ) + 2 + C1 * K0 * c) * Y * X ^ (-(1 / 1500 : ℝ)) =
      (1 + c) * X1 ^ (1 / 1500 : ℝ) * Y * X ^ (-(1 / 1500 : ℝ)) +
        (2 + C1 * K0 * c) * Y * X ^ (-(1 / 1500 : ℝ)) := by ring
  rw [hsplitK]
  rcases lt_or_ge X X1 with hsmall | hlarge
  · have h1 : (#S : ℝ) ≤ Y + 1 := card_le_of_mem hx.le hY0.le hS'
    have h2 : 1 ≤ X1 ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ)) := by
      have h3 : X ^ (1 / 1500 : ℝ) ≤ X1 ^ (1 / 1500 : ℝ) :=
        Real.rpow_le_rpow hX0'.le hsmall.le (by norm_num)
      calc (1 : ℝ) = X ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ)) := hneg.symm
        _ ≤ X1 ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ)) := mul_le_mul_of_nonneg_right h3 hE.le
    have h4 : (#S : ℝ) ≤ (1 + c) * Y := by
      have : (1 + c) * Y = Y + c * Y := by ring
      linarith
    have h5 : (1 + c) * Y ≤ (1 + c) * Y * (X1 ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ))) :=
      le_mul_of_one_le_right (by positivity) h2
    have e : (1 + c) * Y * (X1 ^ (1 / 1500 : ℝ) * X ^ (-(1 / 1500 : ℝ))) =
        (1 + c) * X1 ^ (1 / 1500 : ℝ) * Y * X ^ (-(1 / 1500 : ℝ)) := by ring
    linarith
  have hXX0 : X0 ≤ X := le_trans (le_max_left _ _) hlarge
  obtain ⟨hT1, hT2⟩ := hX0 X hXX0
  set A := X ^ (1 / 1500 : ℝ) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow hX (by norm_num)
  have hX3 : X ^ (0.3 : ℝ) ≤ X := by
    have := hmono 0.3 1 (by norm_num)
    rwa [Real.rpow_one] at this
  have hxY : x + Y ≤ 2 * c * X := by
    have : c * X ^ (0.3 : ℝ) ≤ c * X := mul_le_mul_of_nonneg_left hX3 hc0.le
    linarith
  set N := ⌊2 * c * X⌋₊ with hN
  set good : ℕ → Prop := fun m => A < m ∧ ∃ r : ℕ, x ≤ r * (m : ℝ) ^ 2 ∧ r * (m : ℝ) ^ 2 < x + Y
    with hgood
  set T := (Icc 1 N).filter good with hT
  have hsub : S ⊆ T.biUnion (fun m => S.filter (fun n => m ^ 2 ∣ n)) := by
    intro n hn
    obtain ⟨hn1, hn2, m, hm1, hm2⟩ := hS n hn
    have hm0 : (1 : ℝ) ≤ m := le_trans hA1 hm1.le
    have hm : 1 ≤ m := by exact_mod_cast hm0
    have hnpos : 0 < n := by
      have : (0 : ℝ) < n := lt_of_lt_of_le hx hn1
      exact_mod_cast this
    have hmn' : (m : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.le_of_dvd hnpos hm2
    have e : ((n / m ^ 2 : ℕ) : ℝ) * (m : ℝ) ^ 2 = n := by
      have := Nat.div_mul_cancel hm2
      exact_mod_cast this
    rw [mem_biUnion]
    refine ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, ?_⟩, hm1, n / m ^ 2, ?_, ?_⟩,
      mem_filter.mpr ⟨hn, hm2⟩⟩
    · apply Nat.le_floor
      have : (m : ℝ) ≤ (m : ℝ) ^ 2 := le_self_pow₀ hm0 (by norm_num)
      linarith
    · rw [e]
      exact hn1
    · rw [e]
      exact hn2
  have hstep2 : (#S : ℝ) ≤ ∑ m ∈ T, (Y / (m : ℝ) ^ 2 + 1) := by
    calc (#S : ℝ) ≤ #(T.biUnion (fun m => S.filter (fun n => m ^ 2 ∣ n))) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ m ∈ T, (#(S.filter (fun n => m ^ 2 ∣ n)) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := sum_le_sum (fun m hm =>
          card_mult_le hx.le hY0.le hS' (mem_Icc.mp (mem_filter.mp hm).1).1)
  have hsplit : ∑ m ∈ T, (Y / (m : ℝ) ^ 2 + 1) = Y * ∑ m ∈ T, ((m : ℝ) ^ 2)⁻¹ + #T := by
    rw [sum_add_distrib, mul_sum]
    simp [div_eq_mul_inv]
  have hinv : ∑ m ∈ T, ((m : ℝ) ^ 2)⁻¹ ≤ 2 * X ^ (-(1 / 1500 : ℝ)) := by
    have hTsub : T ⊆ Ioo ⌊A⌋₊ (N + 1) := by
      intro m hm
      rw [mem_filter, mem_Icc] at hm
      rw [mem_Ioo]
      exact ⟨(Nat.floor_lt (by linarith)).mpr hm.2.1, by omega⟩
    calc ∑ m ∈ T, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ m ∈ Ioo ⌊A⌋₊ (N + 1), ((m : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => by positivity)
      _ ≤ 2 / ((⌊A⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ ≤ 2 / A := by
          apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
          exact (Nat.lt_floor_add_one A).le
      _ = 2 * X ^ (-(1 / 1500 : ℝ)) := by
          rw [hA, Real.rpow_neg hX0'.le, div_eq_mul_inv]
  have hmaps : ∀ m ∈ T, Nat.log 2 m ∈ range (Nat.log 2 N + 1) := by
    intro m hm
    rw [mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hm).1).2)
  have hblock : ∀ k : ℕ, (#(T.filter (fun m => Nat.log 2 m = k)) : ℝ) ≤ K0 * X ^ (0.29 : ℝ) := by
    intro k
    apply card_block hc hX hx1 hx2 hY0.le hY2 hT1 hT2 (M := 2 ^ k) Nat.one_le_two_pow
    · intro m hm
      rw [mem_filter, mem_filter, mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      rw [mem_Ico]
      constructor
      · have := Nat.pow_log_le_self 2 hm0
        rwa [hm.2] at this
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
        rw [hm.2, pow_succ] at this
        omega
    · intro m hm
      exact (mem_filter.mp (mem_filter.mp hm).1).2.2
  have hTcard : (#T : ℝ) ≤ (Nat.log 2 N + 1) * (K0 * X ^ (0.29 : ℝ)) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    push_cast
    calc ∑ k ∈ range (Nat.log 2 N + 1), (#(T.filter (fun m => Nat.log 2 m = k)) : ℝ)
        ≤ ∑ k ∈ range (Nat.log 2 N + 1), K0 * X ^ (0.29 : ℝ) := sum_le_sum (fun k _ => hblock k)
      _ = (Nat.log 2 N + 1) * (K0 * X ^ (0.29 : ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have hlog : (Nat.log 2 N + 1 : ℝ) ≤ C1 * X ^ (0.009 : ℝ) := by
    have h2cX : 1 ≤ 2 * c * X := by
      have := mul_le_mul (show (1 : ℝ) ≤ 2 * c by linarith) hX zero_le_one (by linarith)
      linarith
    have h1 := nat_log_two_le h2cX (Nat.floor_le (by linarith))
    rw [Real.log_mul (mul_pos two_pos hc0).ne' hX0'.ne'] at h1
    have h2 : Real.log X ≤ X ^ (0.009 : ℝ) / 0.009 := Real.log_le_rpow_div hX0'.le (by norm_num)
    have h3 : 1 ≤ X ^ (0.009 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have e : (Real.log (2 * c) + Real.log X) / Real.log 2 =
        Real.log (2 * c) / Real.log 2 + Real.log X / Real.log 2 := add_div _ _ _
    have h4 : Real.log X / Real.log 2 ≤ X ^ (0.009 : ℝ) / 0.009 / Real.log 2 :=
      div_le_div_of_nonneg_right h2 hl2.le
    have e2 : X ^ (0.009 : ℝ) / 0.009 / Real.log 2 = 1 / (0.009 * Real.log 2) * X ^ (0.009 : ℝ) := by
      field_simp
    have h5 : Real.log (2 * c) / Real.log 2 + 1 ≤ (Real.log (2 * c) / Real.log 2 + 1) * X ^ (0.009 : ℝ) :=
      le_mul_of_one_le_right (by linarith) h3
    have e3 : C1 * X ^ (0.009 : ℝ) = (Real.log (2 * c) / Real.log 2 + 1) * X ^ (0.009 : ℝ) +
        1 / (0.009 * Real.log 2) * X ^ (0.009 : ℝ) := by
      rw [hC1]
      ring
    linarith
  have hpow : X ^ (0.009 : ℝ) * X ^ (0.29 : ℝ) ≤ c * Y * X ^ (-(1 / 1500 : ℝ)) := by
    rw [rpow_mul_rpow' hX0' (0.009 : ℝ) (0.29 : ℝ) (0.299 : ℝ) (by norm_num)]
    have h1 : X ^ (0.299 : ℝ) ≤ X ^ (0.3 : ℝ) * X ^ (-(1 / 1500 : ℝ)) := by
      rw [rpow_mul_rpow' hX0' (0.3 : ℝ) (-(1 / 1500 : ℝ)) (0.3 - 1 / 1500 : ℝ) (by norm_num)]
      exact hmono _ _ (by norm_num)
    have h2 : X ^ (0.3 : ℝ) ≤ c * Y := by
      have := (div_le_iff₀ hc0).mp hY1
      linarith
    calc X ^ (0.299 : ℝ) ≤ X ^ (0.3 : ℝ) * X ^ (-(1 / 1500 : ℝ)) := h1
      _ ≤ c * Y * X ^ (-(1 / 1500 : ℝ)) := mul_le_mul_of_nonneg_right h2 hE.le
  have hT' : (#T : ℝ) ≤ C1 * K0 * c * Y * X ^ (-(1 / 1500 : ℝ)) := by
    calc (#T : ℝ) ≤ (Nat.log 2 N + 1) * (K0 * X ^ (0.29 : ℝ)) := hTcard
      _ ≤ (C1 * X ^ (0.009 : ℝ)) * (K0 * X ^ (0.29 : ℝ)) := by gcongr
      _ = C1 * K0 * (X ^ (0.009 : ℝ) * X ^ (0.29 : ℝ)) := by ring
      _ ≤ C1 * K0 * (c * Y * X ^ (-(1 / 1500 : ℝ))) := by gcongr
      _ = C1 * K0 * c * Y * X ^ (-(1 / 1500 : ℝ)) := by ring
  have hfirst : 0 ≤ (1 + c) * X1 ^ (1 / 1500 : ℝ) * Y * X ^ (-(1 / 1500 : ℝ)) := by positivity
  have hYinv : Y * ∑ m ∈ T, ((m : ℝ) ^ 2)⁻¹ ≤ Y * (2 * X ^ (-(1 / 1500 : ℝ))) :=
    mul_le_mul_of_nonneg_left hinv hY0.le
  have e : (2 + C1 * K0 * c) * Y * X ^ (-(1 / 1500 : ℝ)) =
      Y * (2 * X ^ (-(1 / 1500 : ℝ))) + C1 * K0 * c * Y * X ^ (-(1 / 1500 : ℝ)) := by ring
  rw [hsplit] at hstep2
  linarith

end Selberg.FixedPoint
