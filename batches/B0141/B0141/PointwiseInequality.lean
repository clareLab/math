module

public import B0141.PrimeIntervalSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {K N X z i : ℕ} {L a b t u C α : ℝ}

def jointLargePrimeOffsets (N X : ℕ) :=
  (range N).filter fun i => HasPrimeAbove X (value 1 N i) ∧ HasPrimeAbove X (value 3 N i)

theorem pointwise_bound (pos : 0 ≤ L) (ha : a ≤ t) (hb : b ≤ u)
    (h : 2*L ≤ t ∨ 2*L ≤ u) :
    1556/417*L^2 ≤ L*(2*t+2*u-a-b) + 417/448*(a-b)^2 := by
  rcases h with h|h
  · have h1 := mul_nonneg pos (sub_nonneg.mpr h)
    have h2 := mul_nonneg pos (sub_nonneg.mpr hb)
    nlinarith [sq_nonneg (417/28*(a-b) - 8*L)]
  · have h1 := mul_nonneg pos (sub_nonneg.mpr h)
    have h2 := mul_nonneg pos (sub_nonneg.mpr ha)
    nlinarith [sq_nonneg (417/28*(b-a) - 8*L)]

theorem pointwise_bound_ite (pos : 0 ≤ L) (ha : a ≤ t) (hb : b ≤ u) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (G B : Prop) [Decidable G] [Decidable B]
    (hG : ¬G → 2*L ≤ t ∨ 2*L ≤ u) (hB : ¬B → L ≤ 80*(t+u)) :
    1556/417*L^2 - (if G then (1556/417-1/80)*L^2 else 0) - (if B then L^2/80 else 0) ≤
      L*(2*t+2*u-a-b) + 417/448*(a-b)^2 := by
  have base : L*(t+u) ≤ L*(2*t+2*u-a-b) := mul_le_mul_of_nonneg_left (by linarith) pos
  have tu : 0 ≤ L*(t+u) := mul_nonneg pos (by linarith)
  have sq := sq_nonneg (a-b)
  have L2 := sq_nonneg L
  by_cases g : G
  · rw [ite_eq_left g]
    by_cases bl : B
    · rw [ite_eq_left bl]
      nlinarith
    · rw [ite_eq_right bl]
      have := mul_le_mul_of_nonneg_left (hB bl) pos
      nlinarith
  · rw [ite_eq_right g]
    have p := pointwise_bound pos ha hb (hG g)
    split <;> nlinarith

theorem quadratic_moment_bound {m₁ m₃ : ℝ} (pos : 0 ≤ L) (h1 : 0 ≤ m₁) (h3 : 0 ≤ m₃) (u1 : m₁ ≤ α*L)
    (u3 : m₃ ≤ α*L) (small : 417/448*α ≤ 1) :
    L*(m₁+m₃) + 417/448*(m₁-m₃)^2 ≤ 2*α*L^2 := by
  have aL : 0 ≤ α*L := h1.trans u1
  rcases le_total m₁ m₃ with o|o
  · have d : m₃ - m₁ ≤ α*L := by linarith
    have e : 417/448*(m₃-m₁) ≤ L := by nlinarith
    have f := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr o)
    nlinarith
  · have d : m₁ - m₃ ≤ α*L := by linarith
    have e : 417/448*(m₁-m₃) ≤ L := by nlinarith
    have f := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr o)
    nlinarith

theorem primeSum_sub_le {u w : ℕ → ℝ} (le : ∀ p, p.Prime → u p ≤ w p) (h : z ≤ X) :
    primeSum u X - primeSum u z ≤ primeSum w X - primeSum w z := by
  unfold primeSum
  rw [← sum_sdiff_eq_sub (primesLE_mono h), ← sum_sdiff_eq_sub (primesLE_mono h)]
  exact sum_le_sum fun p hp => le p (prime_of_mem_primesLE (mem_sdiff.mp hp).1)

theorem smallSum_nonneg (c K N z i : ℕ) : 0 ≤ smallSum c K N z i :=
  sum_nonneg fun p _ => by unfold primeLogTerm; split <;> positivity

theorem smoothLog_nonneg (X v : ℕ) : 0 ≤ smoothLog X v :=
  sum_nonneg fun p _ => logPart_nonneg p v

theorem smallSum_le_smoothLog {c : ℕ} (hc : c = 1 ∨ c = 3) (K : ℕ) (fit : 2*N ≤ X) (h : z ≤ X)
    (hi : i < N) : smallSum c K N z i ≤ smoothLog X (value c N i) := by
  have e := log_split (z := z) c K N X i h
  have hLarge : 0 ≤ ∑ p ∈ primeDivisorsIoc c K N X z i, Real.log (p:ℝ) :=
    sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have res : 0 ≤ residual c K N X i :=
    sub_nonneg.mpr (primeLogSum_le c K X (value_log_bounds hc fit hi).1)
  linarith

theorem smoothLog_ge_of_not {c : ℕ} (hc : c = 1 ∨ c = 3) (fit : 2*N ≤ X) (hi : i < N)
    (no : ¬HasPrimeAbove X (value c N i)) : 2*Real.log N ≤ smoothLog X (value c N i) := by
  obtain ⟨pos, lo, _⟩ := value_log_bounds hc fit hi
  rw [smoothLog_eq pos no]
  exact lo

theorem logPart_le_smoothLog {p v : ℕ} (hp : p ∈ primesLE X) :
    logPart p v ≤ smoothLog X v :=
  single_le_sum (f := fun q => logPart q v) (fun q _ => logPart_nonneg q v) hp

theorem log_le_logPart {p v : ℕ} (pr : p.Prime) (pos : 0 < v) (dv : p ∣ v) :
    Real.log p ≤ logPart p v := by
  have low : 1 ≤ v.factorization p :=
    (pr.pow_dvd_iff_le_factorization pos.ne').mp (by rw [pow_one]; exact dv)
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) (by exact_mod_cast low)

theorem smoothLog_sum_ge_of_not_sifted (fit : 2*N ≤ X) (hi : i < N) (top : sieveLimit N ^ 5 ≤ X)
    (no : i ∉ siftedOffsets N) :
    Real.log N ≤ 80*(smoothLog X (value 1 N i) + smoothLog X (value 3 N i)) := by
  have hin : ¬∀ p ∈ sievePrimes N, ¬p ∣ value 1 N i * value 3 N i := fun h =>
    no (mem_filter.mpr ⟨mem_range.mpr hi, h⟩)
  push Not at hin
  obtain ⟨p, hp, dv⟩ := hin
  obtain ⟨pr, lo, hi5⟩ := mem_primesIoc.mp hp
  have px : p ∈ primesLE X := mem_primesLE.mpr ⟨hi5.trans top, pr⟩
  have t0 := smoothLog_nonneg X (value 1 N i)
  have u0 := smoothLog_nonneg X (value 3 N i)
  have big : Real.log N ≤ 80*Real.log p := by
    have n0 : 0 < N := by omega
    have bd := (sieveLimit_bounds N).2
    have le : N ≤ p^80 := bd.le.trans (Nat.pow_le_pow_left lo 80)
    have := Real.log_le_log (by exact_mod_cast n0 : (0:ℝ) < N)
      (by exact_mod_cast le : (N:ℝ) ≤ ((p^80 : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at this
    push_cast at this
    exact this
  rcases pr.dvd_mul.mp dv with d|d
  · have := (log_le_logPart pr (value_log_bounds (Or.inl rfl) fit hi).1 d).trans
      (logPart_le_smoothLog (v := value 1 N i) px)
    linarith
  · have := (log_le_logPart pr (value_log_bounds (Or.inr rfl) fit hi).1 d).trans
      (logPart_le_smoothLog (v := value 3 N i) px)
    linarith

theorem offset_weight_bound_ite (K : ℕ) (fit : 2*N ≤ X) (h : z ≤ X) (top : sieveLimit N ^ 5 ≤ X)
    (hi : i < N) :
    1556/417*Real.log N^2 -
        (if i ∈ jointLargePrimeOffsets N X then (1556/417-1/80)*Real.log N^2 else 0) -
        (if i ∈ siftedOffsets N then Real.log N^2/80 else 0) ≤
      Real.log N*(2*smoothLog X (value 1 N i)+2*smoothLog X (value 3 N i)-
        smallSum 1 K N z i-smallSum 3 K N z i) +
      417/448*(smallSum 1 K N z i-smallSum 3 K N z i)^2 := by
  refine pointwise_bound_ite (Real.log_natCast_nonneg N)
    (smallSum_le_smoothLog (Or.inl rfl) K fit h hi) (smallSum_le_smoothLog (Or.inr rfl) K fit h hi)
    (smallSum_nonneg 1 K N z i) (smallSum_nonneg 3 K N z i) _ _ ?_ ?_
  · intro g
    have g' : ¬(HasPrimeAbove X (value 1 N i) ∧ HasPrimeAbove X (value 3 N i)) := fun k =>
      g (mem_filter.mpr ⟨mem_range.mpr hi, k⟩)
    rcases not_and_or.mp g' with n|n
    · exact Or.inl (smoothLog_ge_of_not (Or.inl rfl) fit hi n)
    · exact Or.inr (smoothLog_ge_of_not (Or.inr rfl) fit hi n)
  · exact smoothLog_sum_ge_of_not_sifted fit hi top

theorem sum_offset_weight_bound_ite (K : ℕ) (fit : 2*N ≤ X) (h : z ≤ X)
    (top : sieveLimit N ^ 5 ≤ X) :
    N*(1556/417*Real.log N^2) - (jointLargePrimeOffsets N X).card*((1556/417-1/80)*Real.log N^2) -
        (siftedOffsets N).card*(Real.log N^2/80) ≤
      Real.log N*(2*smoothTotal 1 N X+2*smoothTotal 3 N X-
        ∑ i ∈ range N, smallSum 1 K N z i-∑ i ∈ range N, smallSum 3 K N z i) +
      417/448*(∑ i ∈ range N, smallSum 1 K N z i^2+∑ i ∈ range N, smallSum 3 K N z i^2-
        2*∑ i ∈ range N, smallSum 1 K N z i*smallSum 3 K N z i) := by
  have s := sum_le_sum (s := range N) fun i hi => offset_weight_bound_ite K fit h top
      (mem_range.mp hi)
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_indicator (S := jointLargePrimeOffsets N X) (filter_subset _ _),
    sum_indicator (S := siftedOffsets N) (filter_subset _ _)] at s
  refine s.trans_eq ?_
  have e (i : ℕ) : Real.log N*(2*smoothLog X (value 1 N i)+2*smoothLog X (value 3 N i)-
        smallSum 1 K N z i-smallSum 3 K N z i) +
      417/448*(smallSum 1 K N z i-smallSum 3 K N z i)^2 =
      (2*Real.log N)*smoothLog X (value 1 N i) + (2*Real.log N)*smoothLog X (value 3 N i) -
      Real.log N*smallSum 1 K N z i - Real.log N*smallSum 3 K N z i +
      (417/448)*smallSum 1 K N z i^2 + (417/448)*smallSum 3 K N z i^2 -
      (2*(417/448))*(smallSum 1 K N z i*smallSum 3 K N z i) := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  unfold smoothTotal
  ring

theorem combined_moment_le (K : ℕ) (big : 3 ≤ K)
    (bound : ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X) (fit : 2*N ≤ X) (lt : K ≤ X) (h : z ≤ X)
    (sq : z^2 ≤ N) (hpc : ((primesLE X).card:ℝ)*Real.log X ≤ 2*X) (pos : 0 ≤ L)
    (m1 : primeSum (rootLogWeight 1) z ≤ α*L) (m3 : primeSum (rootLogWeight 3) z ≤ α*L)
    (d1 : primeSum (rootLogWeight 1) X - primeSum (rootLogWeight 1) z ≤ α*L)
    (d3 : primeSum (rootLogWeight 3) X - primeSum (rootLogWeight 3) z ≤ α*L)
    (e1 : diagonalSum 1 z ≤ 0.1250025*L^2) (e3 : diagonalSum 3 z ≤ 0.1250025*L^2)
    (small : 417/448*α ≤ 1) :
    L*(2*smoothTotal 1 N X+2*smoothTotal 3 N X-
        ∑ i ∈ range N, smallSum 1 K N z i-∑ i ∈ range N, smallSum 3 K N z i) +
      417/448*(∑ i ∈ range N, smallSum 1 K N z i^2+∑ i ∈ range N, smallSum 3 K N z i^2-
        2*∑ i ∈ range N, smallSum 1 K N z i*smallSum 3 K N z i) ≤
      (6*α+417/448*0.250005)*N*L^2 + L*(4*smallPrimeConstant K*X+4*C*z) +
        417/448*(16*C^2*N+4*N*(α*L)) := by
  have one : (1:ℕ) = 1 ∨ (1:ℕ) = 3 := Or.inl rfl
  have three : (3:ℕ) = 1 ∨ (3:ℕ) = 3 := Or.inr rfl
  have w1 : primeSum (weight 1 K N) z ≤ primeSum (rootLogWeight 1) z :=
    primeSum_le (fun _ => weight_le_rootLogWeight one N big) z
  have w3 : primeSum (weight 3 K N) z ≤ primeSum (rootLogWeight 3) z :=
    primeSum_le (fun _ => weight_le_rootLogWeight three N big) z
  have n1 : 0 ≤ primeSum (weight 1 K N) z := sum_nonneg fun p _ => weight_nonneg 1 K N p
  have n3 : 0 ≤ primeSum (weight 3 K N) z := sum_nonneg fun p _ => weight_nonneg 3 K N p
  have tail1 := primeSum_sub_le (fun _ => weight_le_rootLogWeight one N big) h
  have tail3 := primeSum_sub_le (fun _ => weight_le_rootLogWeight three N big) h
  have t1 := smoothTotal_le one fit big lt hpc
  have t3 := smoothTotal_le three fit big lt hpc
  have a1 := primeSum_weight_le one N big bound z
  have a3 := primeSum_weight_le three N big bound z
  have s1 := second_moment one N big bound sq
  have s3 := second_moment three N big bound sq
  have mx := mixed_moment N big bound sq
  have env := quadratic_moment_bound pos n1 n3 (w1.trans m1) (w3.trans m3) small
  have nN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have k1 := mul_le_mul_of_nonneg_left (tail1.trans d1) nN
  have k3 := mul_le_mul_of_nonneg_left (tail3.trans d3) nN
  have B : 2*smoothTotal 1 N X+2*smoothTotal 3 N X-
      ∑ i ∈ range N, smallSum 1 K N z i-∑ i ∈ range N, smallSum 3 K N z i ≤
      N*(primeSum (weight 1 K N) z+primeSum (weight 3 K N) z) + 4*N*(α*L) +
        (4*smallPrimeConstant K*X+4*C*z) := by
    linarith
  have V : ∑ i ∈ range N, smallSum 1 K N z i^2+∑ i ∈ range N, smallSum 3 K N z i^2-
      2*∑ i ∈ range N, smallSum 1 K N z i*smallSum 3 K N z i ≤
      N*(primeSum (weight 1 K N) z-primeSum (weight 3 K N) z)^2 +
        N*(diagonalSum 1 z + diagonalSum 3 z) + 16*C^2*N + 4*N*primeSum (weight 1 K N) z := by
    linarith
  have LB := mul_le_mul_of_nonneg_left B pos
  have PV := mul_le_mul_of_nonneg_left V (by norm_num : (0:ℝ) ≤ 417/448)
  have envN := mul_le_mul_of_nonneg_left env nN
  have D := mul_le_mul_of_nonneg_left (add_le_add e1 e3) nN
  have M1 := mul_le_mul_of_nonneg_left (w1.trans m1) (by positivity : (0:ℝ) ≤ 417/448*(4*N))
  linarith

end
end B0141
