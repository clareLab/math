module

public import B0077.Statements.Main
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace B0077

open Real Set

noncomputable def truncatedQaryEntropy (d : ℕ) (x : ℝ) : ℝ :=
  qaryEntropy d (min (1 - 1 / (d : ℝ)) x)

theorem qaryEntropy_eq (q : ℕ) (p : ℝ) :
    qaryEntropy q p = p * log (q - 1 : ℤ) + binEntropy p := by
  unfold qaryEntropy
  rfl

variable {d : ℕ} (hd : 2 ≤ d)
include hd

theorem one_sub_inv_mem_Icc : 1 - 1 / (d : ℝ) ∈ Icc 0 1 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h2 : 0 ≤ 1 / (d : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

theorem min_mem_Icc {x : ℝ} (hx : 0 ≤ x) :
    min (1 - 1 / (d : ℝ)) x ∈ Icc 0 (1 - 1 / (d : ℝ)) :=
  ⟨le_min (one_sub_inv_mem_Icc hd).1 hx, min_le_left _ _⟩

theorem monotoneOn_truncatedQaryEntropy : MonotoneOn (truncatedQaryEntropy d) (Ici 0) :=
  fun _ hx _ hy hxy => (qaryEntropy_strictMonoOn hd).monotoneOn (min_mem_Icc hd hx)
    (min_mem_Icc hd hy) (min_le_min le_rfl hxy)

theorem truncatedQaryEntropy_zero : truncatedQaryEntropy d 0 = 0 := by
  rw [truncatedQaryEntropy, min_eq_right (one_sub_inv_mem_Icc hd).1, qaryEntropy_zero]

theorem concaveOn_truncatedQaryEntropy : ConcaveOn ℝ (Ici 0) (truncatedQaryEntropy d) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hc1 := one_sub_inv_mem_Icc hd
  have hmonoOn := (qaryEntropy_strictMonoOn hd).monotoneOn
  have hconcOn := (strictConcaveOn_qaryEntropy (q := d)).concaveOn
  unfold truncatedQaryEntropy
  simp only [smul_eq_mul]
  generalize 1 - 1 / (d : ℝ) = c at hmonoOn hc1 ⊢
  have hx' : min c x ∈ Icc 0 c := ⟨le_min hc1.1 hx0, min_le_left _ _⟩
  have hy' : min c y ∈ Icc 0 c := ⟨le_min hc1.1 hy0, min_le_left _ _⟩
  have hconc := hconcOn.2 (Icc_subset_Icc_right hc1.2 hx') (Icc_subset_Icc_right hc1.2 hy')
    ha hb hab
  have hac : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  have hmx := mul_le_mul_of_nonneg_left (min_le_left c x) ha
  have hmy := mul_le_mul_of_nonneg_left (min_le_left c y) hb
  have hrx := mul_le_mul_of_nonneg_left (min_le_right c x) ha
  have hry := mul_le_mul_of_nonneg_left (min_le_right c y) hb
  have hw : a * min c x + b * min c y ∈ Icc 0 c :=
    ⟨add_nonneg (mul_nonneg ha hx'.1) (mul_nonneg hb hy'.1), by linarith⟩
  have hxy : min c (a * x + b * y) ∈ Icc 0 c :=
    ⟨le_min hc1.1 (add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)), min_le_left _ _⟩
  have hle : a * min c x + b * min c y ≤ min c (a * x + b * y) :=
    le_min (by linarith) (by linarith)
  have hmono := hmonoOn hw hxy hle
  simp only [smul_eq_mul] at hconc
  linarith

theorem add_mul_truncatedQaryEntropy_le (m : ℕ) {t X : ℝ} (ht : 0 ≤ t) (hX : 0 ≤ X) :
    truncatedQaryEntropy d t + m * truncatedQaryEntropy d (X / m) ≤
      (m + 1) * truncatedQaryEntropy d ((t + X) / (m + 1)) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, div_one, one_mul]
    exact monotoneOn_truncatedQaryEntropy hd ht (add_nonneg ht hX) (le_add_of_nonneg_right hX)
  · have hm : (0 : ℝ) < m := by exact_mod_cast h
    have hm1 : (0 : ℝ) < m + 1 := by linarith
    have hm' := hm.ne'
    have hm1' := hm1.ne'
    have hconc := (concaveOn_truncatedQaryEntropy hd).2 (show t ∈ Ici 0 from ht)
      (show X / m ∈ Ici 0 from div_nonneg hX hm.le) (show (0 : ℝ) ≤ 1 / (m + 1) by positivity)
      (show (0 : ℝ) ≤ m / (m + 1) by positivity) (by field_simp; ring)
    have e : 1 / ((m : ℝ) + 1) * t + (m : ℝ) / ((m : ℝ) + 1) * (X / m) =
        (t + X) / ((m : ℝ) + 1) := by
      field_simp
    simp only [smul_eq_mul] at hconc
    rw [e] at hconc
    have := mul_le_mul_of_nonneg_left hconc hm1.le
    have e2 : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1) * truncatedQaryEntropy d t +
        (m : ℝ) / ((m : ℝ) + 1) * truncatedQaryEntropy d (X / m)) =
        truncatedQaryEntropy d t + m * truncatedQaryEntropy d (X / m) := by
      field_simp
    linarith

theorem sum_negMulLog_le_truncatedQaryEntropy {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ ≤ d) (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (z₁ : κ) :
    ∑ k, negMulLog (p k) ≤ truncatedQaryEntropy d (1 - p z₁) := by
  classical
  have : Nonempty κ := ⟨z₁⟩
  obtain ⟨z, hz⟩ := Finite.exists_max p
  have hpz1 : p z ≤ 1 := hsum ▸ Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ z)
  have hcard : 1 ≤ (Fintype.card κ : ℝ) * p z := by
    calc (1 : ℝ) = ∑ k, p k := hsum.symm
      _ ≤ ∑ _k : κ, p z := Finset.sum_le_sum fun k _ => hz k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk : (Fintype.card κ : ℝ) ≤ d := by exact_mod_cast hκ
  have hpzd : 1 / (d : ℝ) ≤ p z := by
    rw [div_le_iff₀ hdpos]
    nlinarith [mul_le_mul_of_nonneg_right hk (hp z)]
  have ht0 : 0 ≤ 1 - p z := by linarith
  have htc : 1 - p z ≤ 1 - 1 / (d : ℝ) := by linarith
  have hmono : truncatedQaryEntropy d (1 - p z) ≤ truncatedQaryEntropy d (1 - p z₁) :=
    monotoneOn_truncatedQaryEntropy hd ht0 (show (0 : ℝ) ≤ 1 - p z₁ by linarith [hz z₁])
      (by linarith [hz z₁])
  have heq : truncatedQaryEntropy d (1 - p z) = qaryEntropy d (1 - p z) := by
    rw [truncatedQaryEntropy, min_eq_right htc]
  refine le_trans ?_ (heq.symm.le.trans hmono)
  have hs : z ∈ Finset.univ := Finset.mem_univ z
  have hH := Finset.sum_erase_add Finset.univ (fun k => negMulLog (p k)) hs
  have hP := Finset.sum_erase_add Finset.univ p hs
  rw [hsum] at hP
  rw [← hH]
  have hN : (Finset.univ.erase z).card + 1 = Fintype.card κ := by
    rw [Finset.card_erase_add_one hs, Finset.card_univ]
  have hsp : ∑ k ∈ Finset.univ.erase z, p k = 1 - p z := by linarith
  rw [qaryEntropy_eq]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  push_cast
  rcases Nat.eq_zero_or_pos (Finset.univ.erase z).card with h0 | hpos
  · have hs0 : Finset.univ.erase z = ∅ := Finset.card_eq_zero.mp h0
    rw [hs0, Finset.sum_empty] at hsp ⊢
    have h1 : p z = 1 := by linarith
    rw [h1]
    simp
  · set N := (Finset.univ.erase z).card
    set t := 1 - p z with htdef
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
    have hJ := concaveOn_negMulLog.le_map_sum (t := Finset.univ.erase z)
      (w := fun _ => 1 / (N : ℝ)) (p := p) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_one_div_cancel hNpos.ne')
      (fun i _ => Set.mem_Ici.mpr (hp i))
    simp only [smul_eq_mul, ← Finset.mul_sum, hsp] at hJ
    have hJ' : ∑ k ∈ Finset.univ.erase z, negMulLog (p k) ≤ N * negMulLog (t / N) := by
      have h := mul_le_mul_of_nonneg_left hJ hNpos.le
      rwa [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul, one_div_mul_eq_div] at h
    have hform : (N : ℝ) * negMulLog (t / N) = negMulLog t + t * log N := by
      rcases ht0.eq_or_lt with h | h
      · rw [← h]
        simp
      · rw [negMulLog, negMulLog, log_div h.ne' hNpos.ne']
        have hN0 := hNpos.ne'
        have e : (N : ℝ) * (t / N) = t := by field_simp
        calc (N : ℝ) * (-(t / N) * (log t - log N)) = -((N : ℝ) * (t / N)) * (log t - log N) := by
              ring
          _ = _ := by rw [e]; ring
    have hN' : (N : ℝ) + 1 ≤ d := by
      have h1 : N + 1 ≤ d := by omega
      exact_mod_cast h1
    have hlog : log N ≤ log ((d : ℝ) - 1) := log_le_log hNpos (by linarith)
    have hpz' : p z = 1 - t := by rw [htdef]; ring
    rw [hpz']
    nlinarith [mul_le_mul_of_nonneg_left hlog ht0]

end B0077
