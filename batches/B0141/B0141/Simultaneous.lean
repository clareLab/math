module

public import B0141.PointwiseInequality
public import B0141.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter Statements
open scoped Classical
noncomputable section

variable {K N X : ℕ}

theorem card_primesLE_le (K : ℕ) : (primesLE K).card ≤ K := by
  calc (primesLE K).card ≤ (Ioc 0 K).card := card_le_card fun p hp => by
        obtain ⟨le, pr⟩ := mem_primesLE.mp hp
        exact mem_Ioc.mpr ⟨pr.pos, le⟩
    _ = K := by simp

theorem smallPrimeConstant_le (K : ℕ) : smallPrimeConstant K ≤ 44+4*K := by
  have each : ∀ p ∈ primesLE K, (1:ℝ)*Real.log p/p ≤ 1 := by
    intro p hp
    have pp : (0:ℝ) < p := by exact_mod_cast (prime_of_mem_primesLE hp).pos
    rw [one_mul, div_le_one pp]
    linarith [Real.log_le_sub_one_of_pos pp]
  have s := sum_le_sum each
  rw [sum_const, nsmul_eq_mul, mul_one] at s
  have c : ((primesLE K).card:ℝ) ≤ K := by exact_mod_cast card_primesLE_le K
  unfold smallPrimeConstant mertens
  linarith

theorem lowOrder_small {L C : ℝ} (big : 4 ≤ K) (cube : (K:ℝ)^3 ≤ L) (pc : 1 ≤ C)
    (large : 3*10^26 + 4*10^7*C ≤ L) :
    L*(4*smallPrimeConstant K*(K*N)+4*C*N) + 417/448*(16*C^2*N+4*N*(0.50000001*L)) ≤
      4/10^7*N*L^2 := by
  have k4 : (4:ℝ) ≤ K := by exact_mod_cast big
  have nN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have L0 : 0 ≤ L := by linarith
  have sK : smallPrimeConstant K*K ≤ 15*(K:ℝ)^2 := by
    have a := mul_le_mul_of_nonneg_right (smallPrimeConstant_le K) (by linarith : (0:ℝ) ≤ K)
    have b := mul_le_mul_of_nonneg_left (sub_nonneg.mpr k4) (by linarith : (0:ℝ) ≤ 11*K)
    nlinarith
  have kk : 6*10^8*(K:ℝ)^2 ≤ L := by
    by_contra h
    push Not at h
    have c1 : L^3 < (6*10^8*(K:ℝ)^2)^3 := pow_lt_pow_left₀ h L0 (by norm_num)
    have c2 : ((K:ℝ)^3)^2 ≤ L^2 := pow_le_pow_left₀ (by positivity) cube 2
    have e : (6*10^8*(K:ℝ)^2)^3 = 216*10^24*((K:ℝ)^3)^2 := by ring
    rw [e] at c1
    have m := mul_le_mul_of_nonneg_right large (sq_nonneg L)
    have e2 : L*L^2 = L^3 := by ring
    have cl : 0 ≤ C*L^2 := mul_nonneg (by linarith) (sq_nonneg L)
    have l2 := sq_nonneg L
    linarith
  have LN := mul_nonneg L0 nN
  have t1 : L*(4*smallPrimeConstant K*(K*N)) ≤ 1/10^7*N*L^2 := by
    have a : 4*smallPrimeConstant K*K ≤ 1/10^7*L := by linarith
    have b := mul_le_mul_of_nonneg_left a LN
    have e1 : L*(4*smallPrimeConstant K*(K*N)) = L*N*(4*smallPrimeConstant K*K) := by ring
    have e2 : L*N*(1/10^7*L) = 1/10^7*N*L^2 := by ring
    linarith
  have t2 : L*(4*C*N) ≤ 1/10^7*N*L^2 := by
    have a : 4*C ≤ 1/10^7*L := by linarith
    have b := mul_le_mul_of_nonneg_left a LN
    have e1 : L*(4*C*N) = L*N*(4*C) := by ring
    have e2 : L*N*(1/10^7*L) = 1/10^7*N*L^2 := by ring
    linarith
  have t3 : 417/448*(16*C^2*N) ≤ 1/10^7*N*L^2 := by
    have a : (4*10^7*C)^2 ≤ L^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have b := mul_le_mul_of_nonneg_left a nN
    have c : 0 ≤ N*C^2 := mul_nonneg nN (sq_nonneg C)
    have e1 : (N:ℝ)*(4*10^7*C)^2 = 16*10^14*(N*C^2) := by ring
    have e2 : 417/448*(16*C^2*(N:ℝ)) = 417/448*16*(N*C^2) := by ring
    have e3 : 1/10^7*(N:ℝ)*L^2 = 1/10^7*(N*L^2) := by ring
    linarith
  have t4 : 417/448*(4*N*(0.50000001*L)) ≤ 1/10^7*N*L^2 := by
    have a : (2.1:ℝ)*10^7 ≤ L := by linarith
    have b := mul_le_mul_of_nonneg_left a LN
    have e1 : 417/448*(4*(N:ℝ)*(0.50000001*L)) = 417/448*4*0.50000001*(L*N) := by ring
    have e2 : L*N*L = (N:ℝ)*L^2 := by ring
    have e3 : L*N*((2.1:ℝ)*10^7) = 2.1*10^7*(L*N) := by ring
    have e4 : 1/10^7*(N:ℝ)*L^2 = 1/10^7*(N*L^2) := by ring
    linarith
  have e : L*(4*smallPrimeConstant K*(K*N)+4*C*N) + 417/448*(16*C^2*N+4*N*(0.50000001*L)) =
      L*(4*smallPrimeConstant K*(K*N)) + L*(4*C*N) + 417/448*(16*C^2*N) +
        417/448*(4*N*(0.50000001*L)) := by ring
  rw [e]
  linarith

theorem log_ratio_small : ∀ᶠ N : ℕ in atTop,
    Real.log (Real.log N) ≤ 1/10^9*Real.log N := by
  have h := Real.isLittleO_log_id_atTop.bound (c := 1/10^9) (by norm_num)
  filter_upwards [tendsto_log_nat.eventually h, tendsto_log_nat.eventually
    (eventually_ge_atTop 1)] with N a b
  simp only [Real.norm_eq_abs, id] at a
  rw [abs_of_nonneg (Real.log_nonneg b), abs_of_nonneg (by linarith)] at a
  exact a

theorem primeSum_and_diagonal_bounds {c : ℕ} (hc : c = 1 ∨ c = 3) : ∃ B : ℕ, ∀ N ≥ B, ∀ K : ℕ,
    4 ≤ K →
    (K:ℝ)^3 ≤ Real.log N →
      primeSum (rootLogWeight c) N.sqrt ≤ 0.50000001*Real.log N ∧
      primeSum (rootLogWeight c) (K*N) - primeSum (rootLogWeight c) N.sqrt ≤ 0.50000001*Real.log N ∧
      diagonalSum c N.sqrt ≤ 0.1250025*Real.log N^2 := by
  have law := (rootWeight_hasWeightedPNT hc).eventually_mertens_bounds (ε := 1/(2*10^9))
      (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.mp law
  obtain ⟨D, hD⟩ := eventually_atTop.mp (diagonalSum_le hc)
  obtain ⟨E, hE⟩ := eventually_atTop.mp (log_ratio_small.and
    (tendsto_log_nat.eventually (eventually_ge_atTop (10^12))))
  refine ⟨max (max (B^2) (D^2)) (max E 2), fun N hN K big cube => ?_⟩
  have hB2 : B^2 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hD2 : D^2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hE' : E ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have h2 : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  obtain ⟨ps, _, _, _, sl, sh⟩ := breakPoint_bounds h2
  obtain ⟨lr, lbig⟩ := hE N hE'
  have zB : B ≤ N.sqrt := Nat.le_sqrt'.mpr hB2
  have zD : D ≤ N.sqrt := Nat.le_sqrt'.mpr hD2
  have k0 : 0 < K := by omega
  have n0 : 0 < N := by omega
  have X0 : B ≤ K*N := le_trans (le_trans (Nat.le_self_pow (by decide) B) hB2)
    (Nat.le_mul_of_pos_left N k0)
  obtain ⟨zl, zu⟩ := hB _ zB
  obtain ⟨_, Xu⟩ := hB _ X0
  have lz := Real.log_natCast_nonneg N.sqrt
  have kpos : (0:ℝ) < K := by exact_mod_cast k0
  have logK : 3*Real.log K ≤ Real.log (Real.log N) := by
    have := Real.log_le_log (pow_pos kpos 3) cube
    rwa [Real.log_pow] at this
  have logX : Real.log (↑(K*N:ℕ)) = Real.log K + Real.log N := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast k0.ne') (by exact_mod_cast n0.ne')]
  have lK : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have e : mertens (rootWeight c) N.sqrt = 1 + primeSum (rootLogWeight c) N.sqrt := rfl
  have e' : mertens (rootWeight c) (K*N) = 1 + primeSum (rootLogWeight c) (K*N) := rfl
  rw [e] at zl zu
  rw [e', logX] at Xu
  refine ⟨by linarith, by linarith, ?_⟩
  have dz := hD _ zD
  have sq : Real.log N.sqrt^2 ≤ (Real.log N/2)^2 := pow_le_pow_left₀ lz (by linarith) 2
  have e2 : (Real.log N/2)^2 = Real.log N^2/4 := by ring
  linarith

theorem combined_moment_eventually : ∃ B : ℕ, ∀ N ≥ B, ∀ K : ℕ, 4 ≤ K → (K:ℝ)^3 ≤ Real.log N →
    Real.log N*(2*smoothTotal 1 N (K*N)+2*smoothTotal 3 N (K*N)-
        ∑ i ∈ range N, smallSum 1 K N N.sqrt i-∑ i ∈ range N, smallSum 3 K N N.sqrt i) +
      417/448*(∑ i ∈ range N, smallSum 1 K N N.sqrt i^2+
        ∑ i ∈ range N, smallSum 3 K N N.sqrt i^2-
        2*∑ i ∈ range N, smallSum 1 K N N.sqrt i*smallSum 3 K N N.sqrt i) ≤
      3.232707*N*Real.log N^2 := by
  obtain ⟨C, pc, bound⟩ := theta_le_mul
  obtain ⟨B1, h1⟩ := primeSum_and_diagonal_bounds (c := 1) (Or.inl rfl)
  obtain ⟨B3, h3⟩ := primeSum_and_diagonal_bounds (c := 3) (Or.inr rfl)
  obtain ⟨P, hP⟩ := eventually_atTop.mp card_primes_mul_log_le
  obtain ⟨Q, hQ⟩ := eventually_atTop.mp
    (tendsto_log_nat.eventually (eventually_ge_atTop (3*10^26 + 4*10^7*C)))
  refine ⟨max (max B1 B3) (max (max P Q) 1), fun N hN K big cube => ?_⟩
  have hB1 : B1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hB3 : B3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hPN : P ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hN)
  have hQN : Q ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) hN)
  have h1N : 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  obtain ⟨m1, d1, e1⟩ := h1 N hB1 K big cube
  obtain ⟨m3, d3, e3⟩ := h3 N hB3 K big cube
  have large := hQ N hQN
  have L0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have fit : 2*N ≤ K*N := Nat.mul_le_mul (by omega) le_rfl
  have lt : K ≤ K*N := Nat.le_mul_of_pos_right K h1N
  have zN : N.sqrt ≤ N := Nat.sqrt_le_self N
  have zX : N.sqrt ≤ K*N := zN.trans (Nat.le_mul_of_pos_left N (by omega))
  have hpc := hP (K*N) (hPN.trans (Nat.le_mul_of_pos_left N (by omega)))
  have moment := combined_moment_le (α := 0.50000001) K (by omega) bound fit lt zX
      (Nat.sqrt_le' N) hpc
    L0 m1 m3 d1 d3 e1 e3 (by norm_num)
  have low := lowOrder_small (N := N) big cube pc large
  have zc : (N.sqrt:ℝ) ≤ N := by exact_mod_cast zN
  have extra : Real.log N*(4*C*N.sqrt) ≤ Real.log N*(4*C*N) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zc (by linarith)) L0
  have NL : (0:ℝ) ≤ N*Real.log N^2 := by positivity
  push_cast at moment low
  have e : Real.log N*(4*smallPrimeConstant K*(K*N)+4*C*N.sqrt) =
      Real.log N*(4*smallPrimeConstant K*(K*N)) + Real.log N*(4*C*N.sqrt) := by ring
  have f : Real.log N*(4*smallPrimeConstant K*(K*N)+4*C*N) =
      Real.log N*(4*smallPrimeConstant K*(K*N)) + Real.log N*(4*C*N) := by ring
  rw [e] at moment
  rw [f] at low
  linarith

theorem newPrimes_of_mem_jointLargePrimeOffsets (big : 4 ≤ K) {i : ℕ}
    (hi : i ∈ jointLargePrimeOffsets N (K*N)) :
    i < N ∧ (HasNewPrimeFactorAbove 1 (K*N) (N+i) ∧ HasNewPrimeFactorAbove 3 (K*N) (N+i)) := by
  obtain ⟨entry, h1, h3⟩ := mem_filter.mp hi
  have u := mem_range.mp entry
  have bound : 2*(N+i) ≤ K*N := by nlinarith [Nat.mul_le_mul big (le_refl N)]
  unfold value at h1 h3
  exact ⟨u, newPrimeFactor_of bound h1, newPrimeFactor_of bound h3⟩

theorem sieveLimit_pow_le (N : ℕ) : sieveLimit N ^ 5 ≤ N := by
  have yl := (sieveLimit_bounds N).1
  rcases Nat.eq_zero_or_pos (sieveLimit N) with h|h
  · rw [h]
    simp
  · exact (Nat.pow_le_pow_right h (by norm_num)).trans yl

theorem simultaneous_dyadicCount_ge : ∀ᶠ N : ℕ in atTop, ∀ K : ℕ, 4 ≤ K → (K : ℝ) ^ 3 ≤ Real.log N →
    (0.133932 : ℝ) * N ≤ dyadicCount
      (fun x => HasNewPrimeFactorAbove 1 (K * N) x ∧ HasNewPrimeFactorAbove 3 (K * N) x) N := by
  obtain ⟨B, hB⟩ := combined_moment_eventually
  filter_upwards [eventually_ge_atTop B, sifted_card_le_eventually, eventually_ge_atTop 1,
    tendsto_log_nat.eventually (eventually_gt_atTop 0)] with N hN sift one lpos K big cube
  have fit : 2*N ≤ K*N := Nat.mul_le_mul (by omega) le_rfl
  have zX : N.sqrt ≤ K*N := (Nat.sqrt_le_self N).trans (Nat.le_mul_of_pos_left N (by omega))
  have top : sieveLimit N ^ 5 ≤ K*N :=
    (sieveLimit_pow_le N).trans (Nat.le_mul_of_pos_left N (by omega))
  have hSum := sum_offset_weight_bound_ite (z := N.sqrt) K fit zX top
  have moment := hB N hN K big cube
  have cnt := card_le_dyadicCount
    (fun x => HasNewPrimeFactorAbove 1 (K * N) x ∧ HasNewPrimeFactorAbove 3 (K * N) x)
    (jointLargePrimeOffsets N (K*N)) fun i hi => newPrimes_of_mem_jointLargePrimeOffsets big hi
  have cntR : ((jointLargePrimeOffsets N (K*N)).card : ℝ) ≤ dyadicCount
      (fun x => HasNewPrimeFactorAbove 1 (K * N) x ∧ HasNewPrimeFactorAbove 3 (K * N) x) N := by
    exact_mod_cast cnt
  have Q : 0 < Real.log N^2 := pow_pos lpos 2
  have hβ := mul_le_mul_of_nonneg_right sift (by positivity : (0:ℝ) ≤ Real.log N^2/80)
  have NQ : 0 ≤ (N:ℝ)*Real.log N^2 := by positivity
  have c : 0 < (1556/417-1/80)*Real.log N^2 := mul_pos (by norm_num) Q
  have key : (0.133932*N)*((1556/417-1/80)*Real.log N^2) ≤
      (jointLargePrimeOffsets N (K*N)).card*((1556/417-1/80)*Real.log N^2) := by
    have e1 : (0.133932*(N:ℝ))*((1556/417-1/80)*Real.log N^2) =
        0.133932*(1556/417-1/80)*(N*Real.log N^2) := by ring
    have e2 : (N:ℝ)*(1556/417*Real.log N^2) = 1556/417*(N*Real.log N^2) := by ring
    have e3 : 0.05*(N:ℝ)*(Real.log N^2/80) = 0.05/80*(N*Real.log N^2) := by ring
    have e4 : 3.232707*(N:ℝ)*Real.log N^2 = 3.232707*(N*Real.log N^2) := by ring
    linarith
  exact (le_of_mul_le_mul_right key c).trans cntR

theorem card_progression_le {q : ℕ} [NeZero q] (tot : Nat.totient q = 2) :
    ∀ᶠ X : ℕ in atTop,
      (((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]).card : ℝ) * Real.log X ≤ 0.525*X := by
  have t := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := q) (Nat.coprime_one_left q)
  rw [tot] at t
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (t.eventually_le_const (by norm_num : ((2:ℕ):ℝ)⁻¹ < 0.525))
  filter_upwards [ev, eventually_gt_atTop 0] with X h pos
  simp only [Nat.floor_natCast] at h
  have xp : (0:ℝ) < X := by exact_mod_cast pos
  rwa [div_le_iff₀ xp] at h

theorem totient_four : Nat.totient 4 = 2 := by
  rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
  norm_num

theorem totient_three : Nat.totient 3 = 2 := by
  rw [Nat.totient_prime Nat.prime_three]

instance rootModulus_neZero (c : ℕ) : NeZero (rootModulus c) :=
  ⟨by unfold rootModulus; split <;> norm_num⟩

theorem totient_rootModulus {c : ℕ} (hc : c = 1 ∨ c = 3) : Nat.totient (rootModulus c) = 2 := by
  rcases hc with rfl|rfl
  · exact totient_four
  · exact totient_three

theorem modEq_of_newPrime {c x p : ℕ} (hc : c = 1 ∨ c = 3) (pr : p.Prime) (big : 3 < p)
    (dv : p ∣ x^2+c) : p ≡ 1 [MOD rootModulus c] := by
  rcases hc with rfl|rfl
  · exact mod_four_of_dvd pr (by omega) dv
  · exact mod_three_of_dvd pr big dv

def indicesBetweenPrimeThresholds (c N X : ℕ) :=
  (Ico N (2*N)).filter fun x => HasNewPrimeFactorAbove c (4*N) x ∧ ¬HasNewPrimeFactorAbove c X x

theorem indicesBetweenPrimeThresholds_card_le {c : ℕ} (hc : c = 1 ∨ c = 3) (N X : ℕ) (hN : 1 ≤ N) :
    (indicesBetweenPrimeThresholds c N X).card ≤
      ((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD rootModulus c]).card := by
  let f : ℕ → ℕ := fun x =>
    if h : HasNewPrimeFactorAbove c (4*N) x then Classical.choose h else 0
  have spec (x : ℕ) (hx : x ∈ indicesBetweenPrimeThresholds c N X) :
      (f x).Prime ∧ 4*N < f x ∧ f x ∣ x^2+c ∧
      (∀ m < x, ¬f x ∣ m^2+c) ∧ ¬HasNewPrimeFactorAbove c X x := by
    have h := (mem_filter.mp hx).2
    simp only [f, dite_eq_left h.1]
    exact ⟨(Classical.choose_spec h.1).1, (Classical.choose_spec h.1).2.1,
      (Classical.choose_spec h.1).2.2.1, (Classical.choose_spec h.1).2.2.2, h.2⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨pr, gt, dv, nw, old⟩ := spec x hx
    have le : f x ≤ X := le_of_not_gt fun h => old ⟨f x, pr, h, dv, nw⟩
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos, le⟩, pr, ?_⟩
    exact modEq_of_newPrime hc pr (by omega) dv
  · intro x hx y hy e
    obtain ⟨px, gx, dx, nx, _⟩ := spec x hx
    obtain ⟨py, gy, dy, ny, _⟩ := spec y hy
    rcases Nat.lt_trichotomy x y with h|h|h
    · exact absurd (e ▸ dx) (ny x h)
    · exact h
    · exact absurd (e ▸ dy) (nx y h)

theorem dyadicCount_le_add {P Q : ℕ → Prop} (N : ℕ) (S T : Finset ℕ)
    (h : ∀ x ∈ Ico N (2*N), P x → Q x ∨ x ∈ S ∨ x ∈ T) :
    dyadicCount P N ≤ dyadicCount Q N + S.card + T.card := by
  unfold Statements.dyadicCount
  have sub : (Ico N (2*N)).filter P ⊆ ((Ico N (2*N)).filter Q ∪ S) ∪ T := by
    intro x hx
    obtain ⟨m, p⟩ := mem_filter.mp hx
    rcases h x m p with a|a|a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨m, a⟩))
    · exact mem_union_left _ (mem_union_right _ a)
    · exact mem_union_right _ a
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem dyadicCount_mono {P Q : ℕ → Prop} (h : ∀ x, P x → Q x) (N : ℕ) :
    dyadicCount P N ≤ dyadicCount Q N := by
  unfold Statements.dyadicCount
  exact card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).2⟩

theorem simultaneous_threshold : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, N ≤ X →
    544 * (X : ℝ) ≤ N * Real.log N →
    (0.132 : ℝ) * N <
      dyadicCount (fun x => HasNewPrimeFactorAbove 1 X x ∧ HasNewPrimeFactorAbove 3 X x) N := by
  obtain ⟨A1, hA1⟩ := eventually_atTop.mp
    (card_progression_le (q := rootModulus 1) (totient_rootModulus (Or.inl rfl)))
  obtain ⟨A3, hA3⟩ := eventually_atTop.mp
    (card_progression_le (q := rootModulus 3) (totient_rootModulus (Or.inr rfl)))
  filter_upwards [simultaneous_dyadicCount_ge, eventually_ge_atTop A1, eventually_ge_atTop A3,
    eventually_ge_atTop 1, tendsto_log_nat.eventually (eventually_ge_atTop 64)]
    with N win h1 h3 one l64 X hX hl
  have cube : ((4:ℕ):ℝ)^3 ≤ Real.log N := by norm_num; linarith
  have W := win 4 le_rfl cube
  have lpos : 0 < Real.log N := by linarith
  have split := dyadicCount_le_add
    (P := fun x => HasNewPrimeFactorAbove 1 (4 * N) x ∧ HasNewPrimeFactorAbove 3 (4 * N) x)
    (Q := fun x => HasNewPrimeFactorAbove 1 X x ∧ HasNewPrimeFactorAbove 3 X x) N
    (indicesBetweenPrimeThresholds 1 N X) (indicesBetweenPrimeThresholds 3 N X) (by
      intro x m p
      by_cases a : HasNewPrimeFactorAbove 1 X x
      · by_cases b : HasNewPrimeFactorAbove 3 X x
        · exact Or.inl ⟨a, b⟩
        · exact Or.inr (Or.inr (mem_filter.mpr ⟨m, p.2, b⟩))
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨m, p.1, a⟩)))
  have c1 := indicesBetweenPrimeThresholds_card_le (c := 1) (Or.inl rfl) N X one
  have c3 := indicesBetweenPrimeThresholds_card_le (c := 3) (Or.inr rfl) N X one
  have p1 := hA1 X (h1.trans hX)
  have p3 := hA3 X (h3.trans hX)
  have lX : Real.log N ≤ Real.log X := Real.log_le_log (by positivity)
    (by exact_mod_cast hX)
  have a0 : (0:ℝ) ≤ ((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD rootModulus 1]).card :=
    Nat.cast_nonneg _
  have b0 : (0:ℝ) ≤ ((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD rootModulus 3]).card :=
    Nat.cast_nonneg _
  have tot := (Nat.cast_le (α := ℝ)).mpr
    (split.trans (Nat.add_le_add (Nat.add_le_add le_rfl c1) c3))
  push_cast at tot
  generalize (((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD rootModulus 1]).card : ℝ) = a
    at tot p1 a0
  generalize (((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ 1 [MOD rootModulus 3]).card : ℝ) = b
    at tot p3 b0
  have pa := mul_le_mul_of_nonneg_left lX a0
  have pb := mul_le_mul_of_nonneg_left lX b0
  have ab : (a+b)*Real.log N ≤ (1.05/544*N)*Real.log N := by linarith
  have ab' := le_of_mul_le_mul_right ab lpos
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast one
  linarith

theorem simultaneous_density : ∀ᶠ x : ℝ in atTop, 0.13393 * x <
    countUpTo (fun n => HasPrimitiveDivisor 1 n ∧ HasPrimitiveDivisor 3 n) ⌊x⌋₊ := by
  apply eventually_countUpTo_gt _ (by norm_num) (by norm_num : (0.13393:ℝ) < 0.133932)
  filter_upwards [simultaneous_dyadicCount_ge, tendsto_log_nat.eventually (eventually_ge_atTop 64)]
    with N win l64
  have W := win 4 le_rfl (by norm_num; linarith)
  have m := dyadicCount_mono
    (P := fun x => HasNewPrimeFactorAbove 1 (4 * N) x ∧ HasNewPrimeFactorAbove 3 (4 * N) x)
    (Q := fun n => HasPrimitiveDivisor 1 n ∧ HasPrimitiveDivisor 3 n)
    (fun x hx => ⟨hasPrimitiveDivisor_of hx.1, hasPrimitiveDivisor_of hx.2⟩) N
  have mR : (dyadicCount (fun x => HasNewPrimeFactorAbove 1 (4 * N) x ∧
      HasNewPrimeFactorAbove 3 (4 * N) x) N : ℝ) ≤
      dyadicCount (fun n => HasPrimitiveDivisor 1 n ∧ HasPrimitiveDivisor 3 n) N := by
    exact_mod_cast m
  exact W.trans mR

theorem simultaneousPrimitiveDivisors : Statements.SimultaneousPrimitiveDivisors :=
  ⟨simultaneous_dyadicCount_ge, simultaneous_threshold, simultaneous_density⟩

end
end B0141
