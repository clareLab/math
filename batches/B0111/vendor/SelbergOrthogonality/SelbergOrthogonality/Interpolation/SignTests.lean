module

public import SelbergOrthogonality.SignChoice
public import SelbergOrthogonality.SignMomentGrowth

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.Interpolation

structure SignTest where
  scale : ℕ
  start : ℕ
  length : ℕ
  scale_pos : 0 < scale
  start_ge : scale ≤ start
  end_le : start + length ≤ 2 * scale
  coeff : ℕ → ℂ

def SignTest.eval (R : SignTest) (ε : ℕ → Bool) : ℂ :=
  ∑ n ∈ Ico R.start (R.start + R.length), signedKernel ε n • R.coeff n

theorem signedKernel_congr {ε ε' : ℕ → Bool} {n : ℕ} (hn : 0 < n)
    (h : ∀ p ≤ n, ε p = ε' p) : signedKernel ε n = signedKernel ε' n := by
  unfold signedKernel
  refine prod_congr rfl fun p hp => ?_
  have hp' : p ≤ squarefreeKernel n :=
    Nat.le_of_dvd (squarefreeKernel_pos hn) (Nat.dvd_of_mem_primeFactors hp)
  rw [h p (hp'.trans (squarefreeKernel_le hn))]

theorem SignTest.eval_congr (R : SignTest) {ε ε' : ℕ → Bool}
    (h : ∀ p < 2 * R.scale, ε p = ε' p) : R.eval ε = R.eval ε' := by
  unfold SignTest.eval
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_Ico.mp hn
  have hpos : 0 < n := R.scale_pos.trans_le (R.start_ge.trans hn'.1)
  rw [signedKernel_congr hpos fun p hp => h p (hp.trans_lt (hn'.2.trans_le R.end_le))]

theorem sign_problem_of_tests {k : ℕ} (hk : 0 < k) {η A : ℝ} (hη : 0 < η) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type} (R : ι → SignTest) (T : ι → ℝ),
      (∀ i n, n ∈ Ico (R i).start ((R i).start + (R i).length) →
        ‖(R i).coeff n‖ ≤ A * ((R i).scale : ℝ) ^ (η / 4)) →
      (∀ i, 0 < T i) →
      Summable (fun i => (K * ((R i).scale : ℝ) ^ η * (R i).length) ^ k / T i ^ (2 * k)) →
      ∃ P : SignCylinderProblem ι,
        (∀ i, P.bound i = (K * ((R i).scale : ℝ) ^ η * (R i).length) ^ k / T i ^ (2 * k)) ∧
        ∀ ε, P.Satisfied ε → ∀ i, ‖(R i).eval ε‖ ≤ T i := by
  obtain ⟨K, hK, hK'⟩ := signedInterval_moment_growth hk (show 0 < η / 2 by positivity) hA
  refine ⟨K, hK, ?_⟩
  intro ι R T hcoef hT hsum
  classical
  let size (i : ι) : ℕ := 2 * (R i).scale + 1
  let b (i : ι) : ℝ := (K * ((R i).scale : ℝ) ^ η * (R i).length) ^ k / T i ^ (2 * k)
  have hb (i : ι) : 0 ≤ b i := by
    have := hT i
    dsimp [b]
    positivity
  have hrestrict (i : ι) (ε : ℕ → Bool) :
      (R i).eval (extendSigns (fun p : Fin (size i) => ε p.val)) = (R i).eval ε := by
    apply SignTest.eval_congr
    intro p hp
    have hp' : p < size i := by dsimp [size]; omega
    simp [extendSigns, hp']
  let P : SignCylinderProblem ι :=
    { size := size
      good := fun i e => ‖(R i).eval (extendSigns e)‖ ≤ T i
      bound := b
      nonneg := hb
      summable := hsum
      failure := by
        intro i N hN
        classical
        let M := (R i).scale
        let X := (R i).start
        let H := (R i).length
        have hM : 0 < M := (R i).scale_pos
        have hMX : M ≤ X := (R i).start_ge
        have hXH : X + H ≤ 2 * M := (R i).end_le
        have hN' : 2 * M < N := by dsimp [size] at hN; omega
        let F (e : SignCube N) : ℂ := ∑ n ∈ Ico X (X + H),
          cubeCharacter (primeMask N (squarefreeKernel n)) e • (R i).coeff n
        have heval (e : SignCube N) : (R i).eval (extendSigns e) = F e := by
          unfold SignTest.eval F
          refine sum_congr rfl fun n hn => ?_
          have hn' := mem_Ico.mp hn
          have hn0 := hM.trans_le (hMX.trans hn'.1)
          have hlt := (hn'.2.trans_le hXH).trans hN'
          rw [signedKernel_eq_cubeCharacter hn0 hlt]
          simp only [extendSigns_fin]
        have hmean : (∑ e, ‖F e‖ ^ (2 * k)) / (2:ℝ) ^ N ≤
            (K * ((M:ℝ) ^ (η / 2)) ^ 2 * H) ^ k := by
          refine hK' M X H N hM hMX hXH hN' (R i).coeff fun n hn => ?_
          rw [show η / 2 / 2 = η / 4 by ring]
          exact hcoef i n hn
        have hMR : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
        have hsq : ((M:ℝ) ^ (η / 2)) ^ 2 = (M:ℝ) ^ η := by
          rw [← rpow_mul_natCast hMR.le]
          congr 1
          push_cast
          ring
        rw [hsq] at hmean
        have hmk := cube_markov F (hT i) hmean
        have hfilter : (univ.filter fun e : SignCube N =>
            ¬‖(R i).eval (extendSigns (fun p : Fin (size i) => extendSigns e p.val))‖ ≤ T i) =
            univ.filter fun e : SignCube N => T i < ‖F e‖ := by
          ext e
          simp only [mem_filter, mem_univ, true_and, not_le]
          rw [hrestrict i (extendSigns e), heval]
        rw [hfilter]
        exact hmk }
  refine ⟨P, fun i => rfl, fun ε hε i => ?_⟩
  have h := hε i
  change ‖(R i).eval (extendSigns (fun p : Fin (size i) => ε p.val))‖ ≤ T i at h
  rwa [hrestrict] at h

end Selberg.Interpolation
