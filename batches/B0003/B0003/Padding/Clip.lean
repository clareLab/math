import B0003.Decoder.Fourier
import B0003.Statements.Padding

namespace B0003

open Statements

theorem sum_sgn_range (k : ℕ) (b : ℕ → Bool) :
    ∑ u ∈ Finset.range k, sgn (b u) =
      (k : ℤ) - 2 * (((Finset.range k).filter (fun u => b u = true)).card : ℤ) := by
  have h1 : ∀ u, sgn (b u) = 1 - 2 * (if b u = true then (1 : ℤ) else 0) := by
    intro u
    cases b u <;> simp [sgn]
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp

theorem split_range (f : ℕ → ℤ) (N M : ℕ) (hN1 : 1 ≤ N) (hNM : N ≤ M) :
    ∑ j ∈ Finset.range M, f j =
      ∑ j ∈ Finset.range (N - 1), f j + f (N - 1) + ∑ u ∈ Finset.range (M - N), f (N + u) := by
  rw [show Finset.range M = Finset.range ((N - 1) + (1 + (M - N))) from
      congrArg Finset.range (by omega),
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one, Nat.add_zero]
  have h : ∀ u ∈ Finset.range (M - N), f (N - 1 + (1 + u)) = f (N + u) := by
    intro u _
    congr 1
    omega
  rw [Finset.sum_congr rfl h]
  ring

theorem split_range2 (g : ℕ → ℤ) (N : ℕ) (hN1 : 1 ≤ N) :
    ∑ j ∈ Finset.range (2 * N - 1), g j =
      ∑ j ∈ Finset.range (N - 1), g j + ∑ i ∈ Finset.range N, g (N - 1 + i) := by
  rw [show 2 * N - 1 = (N - 1) + N by omega, Finset.sum_range_add]

def clipCompressNat (N M : ℕ) (y : Fin M → Bool) (k : ℕ) : Bool :=
  if k < N - 1 then ext y k
  else decide (((k - (N - 1) : ℕ) : ℤ) < ((N : ℤ) - clip N (linkSum N M y)) / 2)

theorem card_lt_filter (N : ℕ) (h : ℤ) (h0 : 0 ≤ h) (hN : h ≤ N) :
    ((Finset.range N).filter (fun i : ℕ => decide ((i : ℤ) < h) = true)).card = h.toNat := by
  have e : (Finset.range N).filter (fun i : ℕ => decide ((i : ℤ) < h) = true) =
      Finset.range h.toNat := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    omega
  rw [e, Finset.card_range]

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

theorem clip_odd (N : ℕ) (R : ℤ) (hN : N % 2 = 1) (hR : R % 2 = 1) :
    clip N R % 2 = 1 ∧ -(N : ℤ) ≤ clip N R ∧ clip N R ≤ N := by
  simp only [clip, max_def, min_def]
  split_ifs <;> omega

theorem clip_sign (N : ℕ) (A R s : ℤ) (hs : s = 1 ∨ s = -1) (hA : |A| ≤ (N : ℤ) - 1)
    (h : 1 ≤ A + s * R) : 1 ≤ A + s * clip N R := by
  have hA' := abs_le.mp hA
  simp only [clip, max_def, min_def]
  rcases hs with rfl | rfl <;> split_ifs <;> omega

theorem clipSurplus : ClipSurplus := by
  intro N M y z hN hM hNM hcopy hdist
  have hN1 : 1 ≤ N := by omega
  have h0 := one_le_sum_sgn_of_close y z hM hdist
  have e0 : ∑ j : Fin M, sgn (y j) * sgn (z j) =
      ∑ j ∈ Finset.range M, sgn (ext y j) * sgn (ext z j) := by
    rw [Finset.sum_range (fun j => sgn (ext y j) * sgn (ext z j))]
    simp only [ext_val]
  have hsplit : ∑ j : Fin M, sgn (y j) * sgn (z j) =
      ∑ j ∈ Finset.range (N - 1), sgn (ext y j) * sgn (ext z j) +
        sgn (ext z (N - 1)) * linkSum N M y := by
    rw [e0, split_range (fun j => sgn (ext y j) * sgn (ext z j)) N M hN1 hNM]
    have hc : ∀ u ∈ Finset.range (M - N), sgn (ext y (N + u)) * sgn (ext z (N + u)) =
        sgn (ext z (N - 1)) * sgn (ext y (N + u)) := by
      intro u hu
      rw [hcopy u (Finset.mem_range.mp hu), mul_comm]
    rw [Finset.sum_congr rfl hc, linkSum, mul_add, Finset.mul_sum]
    ring
  have hcomp : ∑ j : Fin (2 * N - 1), sgn (clipCompress N M y j) *
      sgn (ext z (if j.val < N - 1 then j.val else N - 1)) =
      ∑ j ∈ Finset.range (2 * N - 1),
        sgn (clipCompressNat N M y j) * sgn (ext z (if j < N - 1 then j else N - 1)) := by
    rw [Finset.sum_range
      (fun j => sgn (clipCompressNat N M y j) * sgn (ext z (if j < N - 1 then j else N - 1)))]
    rfl
  rw [hcomp, split_range2 _ N hN1]
  have hlow : ∑ j ∈ Finset.range (N - 1), sgn (clipCompressNat N M y j) *
      sgn (ext z (if j < N - 1 then j else N - 1)) =
      ∑ j ∈ Finset.range (N - 1), sgn (ext y j) * sgn (ext z j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [clipCompressNat, if_pos hj']
  have hRodd : linkSum N M y % 2 = 1 := by
    have e := sum_sgn_range (M - N) (fun u => ext y (N + u))
    have e2 : linkSum N M y =
        sgn (ext y (N - 1)) + ∑ u ∈ Finset.range (M - N), sgn (ext y (N + u)) := rfl
    rw [e2, e]
    rcases sgn_cases (ext y (N - 1)) with h | h <;> rw [h] <;> omega
  obtain ⟨hcodd, hclo, hchi⟩ := clip_odd N (linkSum N M y) hN hRodd
  have hhigh : ∑ i ∈ Finset.range N, sgn (clipCompressNat N M y (N - 1 + i)) *
      sgn (ext z (if N - 1 + i < N - 1 then N - 1 + i else N - 1)) =
      sgn (ext z (N - 1)) * clip N (linkSum N M y) := by
    have e1 : ∀ i ∈ Finset.range N, sgn (clipCompressNat N M y (N - 1 + i)) *
        sgn (ext z (if N - 1 + i < N - 1 then N - 1 + i else N - 1)) =
        sgn (ext z (N - 1)) *
          sgn (decide ((i : ℤ) < ((N : ℤ) - clip N (linkSum N M y)) / 2)) := by
      intro i _
      have hlt : ¬(N - 1 + i < N - 1) := by omega
      have hsub : N - 1 + i - (N - 1) = i := by omega
      simp only [clipCompressNat, if_neg hlt, hsub]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum,
      sum_sgn_range N (fun i => decide ((i : ℤ) < ((N : ℤ) - clip N (linkSum N M y)) / 2)),
      card_lt_filter N (((N : ℤ) - clip N (linkSum N M y)) / 2) (by omega) (by omega)]
    congr 1
    omega
  rw [hlow, hhigh]
  have hA : |∑ j ∈ Finset.range (N - 1), sgn (ext y j) * sgn (ext z j)| ≤ (N : ℤ) - 1 := by
    calc |∑ j ∈ Finset.range (N - 1), sgn (ext y j) * sgn (ext z j)|
        ≤ ∑ j ∈ Finset.range (N - 1), |sgn (ext y j) * sgn (ext z j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (N - 1), (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_sgn, abs_sgn, one_mul]
      _ = (N : ℤ) - 1 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          omega
  rw [hsplit] at h0
  exact clip_sign N _ (linkSum N M y) _ (sgn_cases _) hA h0

end B0003
