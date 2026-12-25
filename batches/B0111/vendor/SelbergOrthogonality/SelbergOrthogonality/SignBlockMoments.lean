module

public import SelbergOrthogonality.SignHypercontractivity
public import SelbergOrthogonality.SignKernelCounts
public import Mathlib.Data.Fin.Embedding

@[expose] public section

noncomputable section

open Finset

namespace Selberg

def primeMask (N s : ℕ) : SignCube N := fun i => decide (i.val ∈ s.primeFactors)

private theorem primeMask_finset {N s : ℕ} (hs : 0 < s) (hsN : s < N) :
    ((univ.filter fun i : Fin N => primeMask N s i).map Fin.valEmbedding) = s.primeFactors := by
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
    simpa [primeMask, Fin.valEmbedding] using (mem_filter.mp hi).2
  · intro hp
    have hp' : p < N := (Nat.le_of_dvd hs (Nat.dvd_of_mem_primeFactors hp)).trans_lt hsN
    refine mem_map.mpr ⟨⟨p,hp'⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simpa [primeMask] using hp

theorem cubeDegree_primeMask {N s : ℕ} (hs : 0 < s) (hsN : s < N) :
    cubeDegree (primeMask N s) = s.primeFactors.card := by
  rw [← primeMask_finset hs hsN, card_map]
  simp [cubeDegree]

private theorem primeMask_injective {N s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hsN : s < N) (htN : t < N) (hss : Squarefree s) (hst : Squarefree t)
    (h : primeMask N s = primeMask N t) : s = t := by
  have hh : s.primeFactors = t.primeFactors := by
    rw [← primeMask_finset hs hsN, ← primeMask_finset ht htN, h]
  rw [← Nat.prod_primeFactors_of_squarefree hss, hh, Nat.prod_primeFactors_of_squarefree hst]

def signedKernel (ε : ℕ → Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ (squarefreeKernel n).primeFactors, signValue (ε p)

theorem signedKernel_eq_prime_power_product (ε : ℕ → Bool) {n : ℕ} (hn : 0 < n) :
    signedKernel ε n = ∏ p ∈ n.primeFactors, signValue (ε p)^n.factorization p := by
  have hsub : (squarefreeKernel n).primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono ⟨squareRootPart n ^ 2, by
      rw [mul_comm, squareRootPart_mul_kernel]⟩ hn.ne'
  have hp (p : ℕ) : signValue (ε p)^n.factorization p =
      signValue (ε p)^((squarefreeKernel n).factorization p) := by
    rw [squarefreeKernel_factorization hn]
    nth_rewrite 1 [← Nat.mod_add_div (n.factorization p) 2]
    rw [pow_add, pow_mul, show signValue (ε p)^2 = 1 by cases ε p <;> norm_num [signValue],
      one_pow, mul_one]
  unfold signedKernel
  refine (prod_congr rfl (fun p hp' => ?_)).trans (prod_subset hsub fun p _ hp' => ?_)
  · rw [hp, Nat.factorization_eq_one_of_squarefree (squarefree_squarefreeKernel n)
      (Nat.prime_of_mem_primeFactors hp') (Nat.dvd_of_mem_primeFactors hp'), pow_one]
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp'
    rw [hp, hp', pow_zero]

theorem signedKernel_eq_cubeCharacter {N n : ℕ} (hn : 0 < n) (hN : n < N)
    (ε : ℕ → Bool) :
    signedKernel ε n = cubeCharacter (primeMask N (squarefreeKernel n)) (fun i => ε i.val) := by
  rw [signedKernel, ← primeMask_finset (squarefreeKernel_pos hn) ((squarefreeKernel_le hn).trans_lt hN),
    prod_map, prod_filter]
  rfl

theorem signedInterval_moment {k M X H N : ℕ} (hk : 0 < k) (hM : 0 < M) (hMX : M ≤ X)
    (hXH : X+H ≤ 2*M) (hN : 2*M < N) (a : ℕ → ℂ) {B D : ℝ} (hD : 0 ≤ D)
    (ha : ∀ n ∈ Ico X (X+H), ‖a n‖ ≤ B)
    (hweight : ∀ s ∈ Icc 1 (2*M), (2*(k:ℝ)-1)^s.primeFactors.card ≤ D) :
    (∑ ε : SignCube N,
      ‖∑ n ∈ Ico X (X+H), cubeCharacter (primeMask N (squarefreeKernel n)) ε • a n‖^(2*k)) /
      (2:ℝ)^N ≤
    (B^2 * D * (2*H + (H:ℝ)^2 / (2*M) * (1 + Real.log (2*M))))^k := by
  let I := Ico X (X+H)
  let S := I.image squarefreeKernel
  let g (n : ℕ) := primeMask N (squarefreeKernel n)
  let c (s : SignCube N) := ∑ n ∈ I.filter (fun n => g n = s), a n
  have hpos (s : ℕ) (hs : s ∈ S) : 0 < s := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    exact squarefreeKernel_pos (hM.trans_le (hMX.trans (mem_Ico.mp hn).1))
  have hle (s : ℕ) (hs : s ∈ S) : s ≤ 2*M := by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hs
    have hp := hM.trans_le (hMX.trans (mem_Ico.mp hn).1)
    exact (squarefreeKernel_le hp).trans ((mem_Ico.mp hn).2.le.trans hXH)
  have hsf (s : ℕ) (hs : s ∈ S) : Squarefree s := by
    obtain ⟨n, _, rfl⟩ := mem_image.mp hs
    exact squarefree_squarefreeKernel n
  have hinj : (S : Set ℕ).InjOn (primeMask N) := by
    intro s hs t ht he
    exact primeMask_injective (hpos s hs) (hpos t ht) ((hle s hs).trans_lt hN)
      ((hle t ht).trans_lt hN) (hsf s hs) (hsf t ht) he
  have hsum (ε : SignCube N) : cubePolynomial c ε =
      ∑ n ∈ I, cubeCharacter (g n) ε • a n := by
    unfold cubePolynomial c
    simp_rw [smul_sum]
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := g) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro n hn
    rw [(mem_filter.mp hn).2]
  change (∑ ε : SignCube N, ‖∑ n ∈ I, cubeCharacter (g n) ε • a n‖^(2*k)) /
    (2:ℝ)^N ≤ _
  simp_rw [← hsum]
  have hbound := cube_moment_complex hk c
  apply hbound.trans
  apply pow_le_pow_left₀ (by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact sum_nonneg fun s _ => mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _))
  have hzeros (s : SignCube N) (hs : s ∉ S.image (primeMask N)) : c s = 0 := by
    unfold c
    apply sum_eq_zero
    intro n hn
    exact (hs (mem_image.mpr ⟨_, mem_image_of_mem _ (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)).elim
  rw [← sum_subset (subset_univ (S.image (primeMask N)))
    (fun s _ hs => by rw [hzeros s hs, norm_zero, zero_pow (by decide), mul_zero]),
    sum_image hinj]
  have hsub : S ⊆ Icc 1 (2*M) := fun s hs => mem_Icc.mpr ⟨hpos s hs, hle s hs⟩
  calc
    _ ≤ ∑ s ∈ S, B^2 * D * (kernelCount I s : ℝ)^2 := by
      apply sum_le_sum
      intro s hs
      have hcs : c (primeMask N s) = ∑ n ∈ I.filter (fun n => squarefreeKernel n = s), a n := by
        unfold c
        congr 1
        ext n
        simp only [mem_filter]
        constructor
        · intro hn
          exact ⟨hn.1, hinj (mem_image_of_mem _ hn.1) hs hn.2⟩
        · intro hn
          exact ⟨hn.1, congrArg (primeMask N) hn.2⟩
      have hcoeff : ‖c (primeMask N s)‖ ≤ B * (kernelCount I s : ℝ) := by
        rw [hcs]
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _n ∈ I.filter (fun n => squarefreeKernel n = s), B :=
            sum_le_sum (fun n hn => ha n (mem_filter.mp hn).1)
          _ = _ := by simp [kernelCount, mul_comm]
      rw [cubeDegree_primeMask (hpos s hs) ((hle s hs).trans_lt hN)]
      have hp := pow_le_pow_left₀ (norm_nonneg _) hcoeff 2
      calc
        _ ≤ D * (B * (kernelCount I s : ℝ))^2 :=
          mul_le_mul (hweight s (hsub hs)) hp (sq_nonneg _) hD
        _ = _ := by ring
    _ ≤ ∑ s ∈ Icc 1 (2*M), B^2 * D * (kernelCount I s : ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = B^2 * D * ∑ s ∈ Icc 1 (2*M), (kernelCount I s : ℝ)^2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernelCount_collision_bound hM hMX hXH) (by positivity)

end Selberg
