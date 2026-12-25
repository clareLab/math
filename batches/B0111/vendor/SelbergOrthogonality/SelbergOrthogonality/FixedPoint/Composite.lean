module

public import SelbergDefinitions.FixedPoint.Composite
public import SelbergOrthogonality.FixedPoint.SquareDivisors

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.FixedPoint

def sqw (C C0 θ : ℝ) (L : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if Squarefree n then ∏ p ∈ n.primeFactors, mloc C C0 θ L p 1 else 0,
    by simp [not_squarefree_zero]⟩

variable {C C0 θ : ℝ} {L : ℕ}

theorem mloc_nonneg (hC : 0 ≤ C) (p k : ℕ) : 0 ≤ mloc C C0 θ L p k := by
  unfold mloc
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hC (Real.rpow_nonneg (Real.log_natCast_nonneg p) _)
  · apply pow_nonneg
    have h1 : 0 ≤ 1 + log p := by linarith [Real.log_natCast_nonneg p]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg h1 _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem mstar_nonneg (hC : 0 ≤ C) (n : ℕ) : 0 ≤ mstar C C0 θ L n :=
  prod_nonneg (fun p _ => mloc_nonneg hC p _)

theorem factorization_eq_zero_of_notMem {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at h

theorem mstar_mul {a b : ℕ} (hab : a.Coprime b) :
    mstar C C0 θ L (a * b) = mstar C C0 θ L a * mstar C C0 θ L b := by
  unfold mstar
  rw [hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.factorization_mul_apply_of_coprime hab,
      factorization_eq_zero_of_notMem (Finset.disjoint_left.mp hab.disjoint_primeFactors hp),
      add_zero]
  · refine prod_congr rfl (fun p hp => ?_)
    rw [Nat.factorization_mul_apply_of_coprime hab,
      factorization_eq_zero_of_notMem (Finset.disjoint_right.mp hab.disjoint_primeFactors hp),
      zero_add]

theorem sqw_apply (n : ℕ) : sqw C C0 θ L n =
    if Squarefree n then ∏ p ∈ n.primeFactors, mloc C C0 θ L p 1 else 0 := rfl

theorem sqw_eq_mstar {n : ℕ} (hn : Squarefree n) : sqw C C0 θ L n = mstar C C0 θ L n := by
  rw [sqw_apply, ite_eq_left hn]
  refine prod_congr rfl (fun p hp => ?_)
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

theorem sqw_mult : (sqw C C0 θ L).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqw_apply], fun {m n} hm hn hmn => ?_⟩
  rw [sqw_apply, sqw_apply, sqw_apply]
  by_cases hsm : Squarefree m
  · by_cases hsn : Squarefree n
    · have h : Squarefree (m * n) := Nat.squarefree_mul_iff.mpr ⟨hmn, hsm, hsn⟩
      simp only [h, hsm, hsn, ↓reduceIte]
      rw [hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors]
    · have h : ¬ Squarefree (m * n) := fun h => hsn (Nat.squarefree_mul_iff.mp h).2.2
      simp [h, hsn]
  · have h : ¬ Squarefree (m * n) := fun h => hsm (Nat.squarefree_mul_iff.mp h).2.1
    simp [h, hsm]

theorem sqw_logWeight (hC : 0 ≤ C) (hL : ∀ p : ℕ, L ≤ p → 2 * C ^ (1 / (3 : ℝ)) ≤ log p) :
    LogWeight C 3 (sqw C C0 θ L) where
  mult := sqw_mult
  nonneg n := by
    rw [sqw_apply]
    split_ifs
    · exact prod_nonneg (fun p _ => mloc_nonneg hC p 1)
    · exact le_rfl
  support n h := by
    rw [sqw_apply] at h
    by_cases hs : Squarefree n
    · refine ⟨hs, fun p hp => hL p ?_⟩
      rw [ite_eq_left hs] at h
      have h2 := (prod_ne_zero_iff.mp h) p hp
      unfold mloc at h2
      by_contra hlt
      exact h2 (ite_eq_left (lt_of_not_ge hlt))
    · rw [ite_eq_right hs] at h
      exact absurd rfl h
  prime p hp := by
    rw [sqw_apply, ite_eq_left hp.squarefree, hp.primeFactors, prod_singleton]
    unfold mloc
    split_ifs with h1 h2
    · exact mul_nonneg hC (Real.rpow_nonneg (Real.log_natCast_nonneg p) _)
    · exact le_rfl
    · exact absurd rfl h2

theorem prod_pow_factorization_apply {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) (e : ℕ → ℕ)
    (q : ℕ) : (∏ p ∈ F, p ^ e p).factorization q = if q ∈ F then e q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hF p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [sum_congr rfl (fun p hp => by rw [(hF p hp).factorization_pow, Finsupp.single_apply])]
  exact sum_ite_eq' F q e

def sqpart (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p = 1), p

def fullpart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => n.factorization p ≠ 1), p ^ n.factorization p

theorem fullpart_mul_sqpart {n : ℕ} (hn : n ≠ 0) : fullpart n * sqpart n = n := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, fullpart, sqpart,
    ← prod_filter_not_mul_prod_filter n.primeFactors (fun p => n.factorization p = 1)]
  congr 1
  refine prod_congr rfl (fun p hp => ?_)
  rw [(mem_filter.mp hp).2, pow_one]

theorem sqpart_factorization (n q : ℕ) :
    (sqpart n).factorization q = if q ∈ n.primeFactors.filter (fun p => n.factorization p = 1)
      then 1 else 0 := by
  have := prod_pow_factorization_apply (F := n.primeFactors.filter (fun p => n.factorization p = 1))
    (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (fun _ => 1) q
  simpa [sqpart] using this

theorem fullpart_factorization (n q : ℕ) :
    (fullpart n).factorization q = if q ∈ n.primeFactors.filter (fun p => n.factorization p ≠ 1)
      then n.factorization q else 0 :=
  prod_pow_factorization_apply
    (fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) _ q

theorem sqpart_ne_zero (n : ℕ) : sqpart n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)

theorem fullpart_ne_zero (n : ℕ) : fullpart n ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)

theorem sqpart_squarefree (n : ℕ) : Squarefree (sqpart n) := by
  apply Nat.squarefree_of_factorization_le_one (sqpart_ne_zero n)
  intro q
  rw [sqpart_factorization]
  split_ifs <;> omega

theorem coprime_fullpart_sqpart (n : ℕ) : (fullpart n).Coprime (sqpart n) := by
  rw [← Nat.disjoint_primeFactors (fullpart_ne_zero n) (sqpart_ne_zero n)]
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  have h1 := Nat.support_factorization (fullpart n) ▸ hq1
  have h2 := Nat.support_factorization (sqpart n) ▸ hq2
  rw [Finsupp.mem_support_iff, fullpart_factorization] at h1
  rw [Finsupp.mem_support_iff, sqpart_factorization] at h2
  split_ifs at h1 h2 with ha hb
  · exact (mem_filter.mp ha).2 (mem_filter.mp hb).2
  · exact h2 rfl
  · exact h1 rfl
  · exact h1 rfl

theorem fullpart_squarefull (n : ℕ) :
    ∀ p ∈ (fullpart n).primeFactors, 2 ≤ (fullpart n).factorization p := by
  intro p hp
  have h1 := Nat.support_factorization (fullpart n) ▸ hp
  rw [Finsupp.mem_support_iff] at h1
  rw [fullpart_factorization] at h1 ⊢
  split_ifs at h1 ⊢ with h
  · have h2 := (mem_filter.mp h).2
    omega
  · exact absurd rfl h1

theorem mstar_eq (n : ℕ) (hn : n ≠ 0) :
    mstar C C0 θ L n = mstar C C0 θ L (fullpart n) * sqw C C0 θ L (sqpart n) := by
  rw [sqw_eq_mstar (sqpart_squarefree n), ← mstar_mul (coprime_fullpart_sqpart n),
    fullpart_mul_sqpart hn]

theorem squarefull_cube_sq {l : ℕ} (hl : l ≠ 0)
    (h : ∀ p ∈ l.primeFactors, 2 ≤ l.factorization p) :
    ∃ a c : ℕ, 0 < a ∧ 0 < c ∧ l = a ^ 3 * c ^ 2 := by
  refine ⟨∏ p ∈ l.primeFactors, p ^ (l.factorization p % 2), ∏ p ∈ l.primeFactors, p ^ ((l.factorization p - 3 * (l.factorization p % 2)) / 2),
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)),
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hl]
  rw [Finsupp.prod, Nat.support_factorization, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl (fun p hp => ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have := h p hp
  omega

theorem squarefull_root {l : ℕ} (hl : l ≠ 0)
    (h : ∀ p ∈ l.primeFactors, 2 ≤ l.factorization p) :
    ∃ m : ℕ, m ^ 2 ∣ l ∧ l ≤ m ^ 3 := by
  refine ⟨∏ p ∈ l.primeFactors, p ^ (l.factorization p / 2), ?_, ?_⟩
  · conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hl]
    rw [Finsupp.prod, Nat.support_factorization, ← prod_pow]
    apply prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hl]
    rw [Finsupp.prod, Nat.support_factorization, ← prod_pow]
    apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    rw [← pow_mul]
    have := h p hp
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

theorem rankin_squarefull {Λ : Finset ℕ}
    (hΛ : ∀ l ∈ Λ, l ≠ 0 ∧ ∀ p ∈ l.primeFactors, 2 ≤ l.factorization p) {A : ℝ} (hA : 0 ≤ A)
    (f : ℕ → ℝ) (hf : ∀ l ∈ Λ, f l ≤ A * (l : ℝ) ^ (-(5 / 8 : ℝ))) :
    ∑ l ∈ Λ, f l ≤ A * ((∑' a : ℕ, (a : ℝ) ^ (-(15 / 8 : ℝ))) * ∑' c : ℕ, (c : ℝ) ^ (-(5 / 4 : ℝ))) := by
  classical
  have hex : ∀ l ∈ Λ, ∃ q : ℕ × ℕ, 0 < q.1 ∧ 0 < q.2 ∧ l = q.1 ^ 3 * q.2 ^ 2 := by
    intro l hl
    obtain ⟨a, c, ha, hc, he⟩ := squarefull_cube_sq (hΛ l hl).1 (hΛ l hl).2
    exact ⟨(a, c), ha, hc, he⟩
  choose! g hg using hex
  have hinj : Set.InjOn g Λ := by
    intro l1 h1 l2 h2 heq
    rw [(hg l1 h1).2.2, (hg l2 h2).2.2, heq]
  set h : ℕ × ℕ → ℝ := fun q => (q.1 : ℝ) ^ (-(15 / 8 : ℝ)) * (q.2 : ℝ) ^ (-(5 / 4 : ℝ))
  have hterm : ∀ l ∈ Λ, f l ≤ A * h (g l) := by
    intro l hl
    refine (hf l hl).trans (le_of_eq ?_)
    congr 1
    obtain ⟨ha, hc, he⟩ := hg l hl
    simp only [h]
    generalize g l = q at ha hc he ⊢
    subst he
    push_cast
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hs1 : Summable (fun a : ℕ => (a : ℝ) ^ (-(15 / 8 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs2 : Summable (fun c : ℕ => (c : ℝ) ^ (-(5 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hnn1 : ∀ a : ℕ, 0 ≤ (a : ℝ) ^ (-(15 / 8 : ℝ)) := fun a => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnn2 : ∀ c : ℕ, 0 ≤ (c : ℝ) ^ (-(5 / 4 : ℝ)) := fun c => Real.rpow_nonneg (Nat.cast_nonneg _) _
  set P := Λ.image g
  calc ∑ l ∈ Λ, f l ≤ ∑ l ∈ Λ, A * h (g l) := sum_le_sum hterm
    _ = A * ∑ q ∈ P, h q := by rw [← mul_sum, sum_image hinj]
    _ ≤ A * ∑ q ∈ P.image Prod.fst ×ˢ P.image Prod.snd, h q := by
        apply mul_le_mul_of_nonneg_left _ hA
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          exact mem_product.mpr ⟨mem_image_of_mem _ hq, mem_image_of_mem _ hq⟩
        · intro q _ _
          exact mul_nonneg (hnn1 _) (hnn2 _)
    _ = A * ((∑ a ∈ P.image Prod.fst, (a : ℝ) ^ (-(15 / 8 : ℝ))) *
          ∑ c ∈ P.image Prod.snd, (c : ℝ) ^ (-(5 / 4 : ℝ))) := by
        rw [sum_product, sum_mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul (hs1.sum_le_tsum _ (fun a _ => hnn1 a)) (hs2.sum_le_tsum _ (fun c _ => hnn2 c))
          (sum_nonneg (fun c _ => hnn2 c)) (tsum_nonneg hnn1)

theorem mstar_ne_zero_ge {n : ℕ} (h : mstar C C0 θ L n ≠ 0) : ∀ p ∈ n.primeFactors, L ≤ p := by
  intro p hp
  have h2 := (prod_ne_zero_iff.mp h) p hp
  unfold mloc at h2
  by_contra hlt
  exact h2 (ite_eq_left (lt_of_not_ge hlt))

theorem mstar_le_rpow {κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (h1 : ∀ p : ℕ, L ≤ p → p.Prime → C * log p ^ (-3 : ℝ) ≤ 1)
    (h2 : ∀ p : ℕ, L ≤ p → p.Prime → C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ (p : ℝ) ^ κ)
    {n : ℕ} (hn : n ≠ 0) : mstar C C0 θ L n ≤ (n : ℝ) ^ κ := by
  have e : (n : ℝ) ^ κ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ κ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl (fun p _ => ?_)
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  rw [e]
  apply prod_le_prod₀ (fun p _ => mloc_nonneg hC p _)
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
  have hpk : 1 ≤ (p : ℝ) ^ κ := Real.one_le_rpow hp1 hκ
  unfold mloc
  split_ifs with hlt hk
  · positivity
  · rw [hk, pow_one]
    exact (h1 p (le_of_not_gt hlt) hpr).trans hpk
  · exact pow_le_pow_left₀ (by
      have : 0 ≤ 1 + log p := by linarith [Real.log_natCast_nonneg p]
      positivity) (h2 p (le_of_not_gt hlt) hpr) _

theorem sqw_tsum_le (hC : 1 ≤ C) (hL2 : 2 ≤ L)
    (hL : ∀ p : ℕ, L ≤ p → 2 * C ^ (1 / (3 : ℝ)) ≤ log p) :
    ∑' k : ℕ, sqw C C0 θ L (k + 2) / ((k + 2 : ℕ) : ℝ) ≤
      C * log L ^ (-(1 / 2 : ℝ)) * ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) / ((k : ℝ) + 2) := by
  have hw := sqw_logWeight (C0 := C0) (θ := θ) (by linarith : (0 : ℝ) ≤ C) hL
  have hC0 : (0 : ℝ) < C := by linarith
  have hlogL : 0 < log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff 2).mpr (hw.summable hC0 (by norm_num)))
    ((summable_log_rpow (by norm_num)).mul_left _)
  by_cases h0 : sqw C C0 θ L (k + 2) = 0
  · rw [h0, zero_div]
    have : 0 < (k : ℝ) + 2 := by positivity
    have : 0 ≤ log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  have hge : L ≤ k + 2 := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < k + 2 by omega)
    have := (hw.support _ h0).2
    have hpL : L ≤ p := by
      by_contra hlt
      have h2 := h0
      rw [sqw_apply, ite_eq_left (hw.support _ h0).1] at h2
      have h3 := (prod_ne_zero_iff.mp h2) p hp
      unfold mloc at h3
      exact h3 (ite_eq_left (lt_of_not_ge hlt))
    exact hpL.trans (Nat.le_of_mem_primeFactors hp)
  have hle := hw.le hC0 (by norm_num) (show 1 < k + 2 by omega)
  have hk2 : (L : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hge
  have hlk : log (L : ℝ) ≤ log ((k : ℝ) + 2) := Real.log_le_log (by positivity) hk2
  have hlk0 : 0 < log ((k : ℝ) + 2) := lt_of_lt_of_le hlogL hlk
  have hsplit : log ((k : ℝ) + 2) ^ (-(3 : ℝ)) =
      log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) * log ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hlk0]
    norm_num
  have hhalf : log ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ)) ≤ log (L : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hlogL hlk (by norm_num)
  push_cast at hle ⊢
  rw [hsplit] at hle
  rw [div_le_iff₀ (by positivity)]
  calc sqw C C0 θ L (k + 2) ≤ C * (log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) *
        log ((k : ℝ) + 2) ^ (-(1 / 2 : ℝ))) := hle
    _ ≤ C * (log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) * log (L : ℝ) ^ (-(1 / 2 : ℝ))) := by
        gcongr
    _ = C * log (L : ℝ) ^ (-(1 / 2 : ℝ)) * (log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) / ((k : ℝ) + 2)) *
          ((k : ℝ) + 2) := by
        field_simp

theorem mstar_one : mstar C C0 θ L 1 = 1 := by simp [mstar]

theorem fullpart_dvd {n : ℕ} (hn : n ≠ 0) : fullpart n ∣ n :=
  Dvd.intro _ (fullpart_mul_sqpart hn)

theorem composite_mass_core {C C0 θ κ c x Y Ks Ku : ℝ} {L : ℕ}
    (hC : 1 ≤ C) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 4) (hc : 1 ≤ c) (hL2 : 2 ≤ L)
    (hsq : ∀ w : ArithmeticFunction ℝ, LogWeight C 3 w →
      (∀ v : ℕ, 1 < v → w v ≤ C * log v ^ (-(3 : ℝ))) ∧
      Summable (fun m : ℕ => w m / m) ∧
      ∀ X x Y : ℝ, 2 ≤ X → X ≤ x → x + Y ≤ 2 * X → X ^ (0.29 : ℝ) ≤ Y →
      ∀ I : Finset ℕ, (∀ u ∈ I, x ≤ u ∧ (u : ℝ) < x + Y) →
        ∑ u ∈ I, w u ≤ Ks * Y / log X ^ ((3 : ℝ) + 1) ∧
        ∑ u ∈ I with ¬ u.Prime, w u ≤
          Ks * Y / log X ^ ((3 : ℝ) + 1) *
            (∑' m : ℕ, w (m + 2) / ((m + 2 : ℕ) : ℝ) + log X ^ (1 - (3 : ℝ))))
    (hKs : 0 ≤ Ks)
    (husq : ∀ X x Y : ℝ, 1 ≤ X → X / c ≤ x → x ≤ c * X → X ^ (0.3 : ℝ) / c ≤ Y →
      Y ≤ c * X ^ (0.3 : ℝ) → ∀ S : Finset ℕ,
      (∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y ∧ ∃ m : ℕ, X ^ (1 / 1500 : ℝ) < m ∧ m ^ 2 ∣ n) →
      (#S : ℝ) ≤ Ku * Y * X ^ (-(1 / 1500 : ℝ)))
    (hL1 : ∀ p : ℕ, L ≤ p → 2 * C ^ (1 / (3 : ℝ)) ≤ log p)
    (hL3 : ∀ p : ℕ, L ≤ p → p.Prime → C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ (p : ℝ) ^ κ)
    (hx2 : 2 ≤ x) (hY1 : x ^ (0.3 : ℝ) / c ≤ Y) (hY2 : Y ≤ c * x ^ (0.3 : ℝ))
    (E1 : c * x ^ (0.3 : ℝ) ≤ x) (E2 : c * x ^ (0.29 : ℝ) ≤ x ^ (0.3 : ℝ))
    (E3 : c * x ^ (0.2915 : ℝ) ≤ x ^ (0.3 : ℝ)) (E4 : 2 * x ^ (1 / 500 : ℝ) ≤ x)
    (S : Finset ℕ) (hS : ∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y ∧ ¬ n.Prime) :
    ∑ n ∈ S, mstar C C0 θ L n ≤
      Ku * Y * x ^ (-(1 / 1500 : ℝ)) * (2 * x) ^ κ +
      Ks * Y / log x ^ ((3 : ℝ) + 1) *
        (C * log L ^ (-(1 / 2 : ℝ)) *
          ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) / ((k : ℝ) + 2) + log x ^ (1 - (3 : ℝ))) +
      16 * Ks * Y / log x ^ ((3 : ℝ) + 1) * ((L : ℝ) ^ (-(1 / 8 : ℝ)) *
        ((∑' a : ℕ, (a : ℝ) ^ (-(15 / 8 : ℝ))) * ∑' c : ℕ, (c : ℝ) ^ (-(5 / 4 : ℝ)))) := by
  classical
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hlx : 0 < log x := Real.log_pos (by linarith)
  have hY0 : 0 < Y := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0 _) hc0) hY1
  have hYx : Y ≤ x := hY2.trans E1
  have hn0 : ∀ n ∈ S, n ≠ 0 := by
    intro n hn h
    have := (hS n hn).1
    rw [h, Nat.cast_zero] at this
    linarith
  have hw := sqw_logWeight (C0 := C0) (θ := θ) hC0 hL1
  have hle1 : ∀ p : ℕ, L ≤ p → p.Prime → C * log p ^ (-3 : ℝ) ≤ 1 := by
    intro p hp _
    have h1 := hL1 p hp
    have hC3 : (C ^ (1 / (3 : ℝ))) ^ (3 : ℕ) = C := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hC0]
      norm_num
    have hcp : 0 < C ^ (1 / (3 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hlp : 0 < log p := lt_of_lt_of_le (by positivity) h1
    have h3 : C ≤ log p ^ (3 : ℕ) := by
      calc C = (C ^ (1 / (3 : ℝ))) ^ (3 : ℕ) := hC3.symm
        _ ≤ (2 * C ^ (1 / (3 : ℝ))) ^ (3 : ℕ) := by gcongr; linarith
        _ ≤ log p ^ (3 : ℕ) := by gcongr
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlp.le, Real.rpow_natCast,
      ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h3
  have hmle : ∀ n : ℕ, n ≠ 0 → mstar C C0 θ L n ≤ (n : ℝ) ^ κ :=
    fun n hn => mstar_le_rpow hC0 hκ0 hle1 hL3 hn
  set lim := x ^ (1 / 500 : ℝ) with hlim
  have hlim0 : 0 < lim := Real.rpow_pos_of_pos hx0 _
  rw [← sum_filter_add_sum_filter_not S (fun n => fullpart n = 1),
    ← sum_filter_add_sum_filter_not (S.filter (fun n => ¬ fullpart n = 1)) (fun n => lim < fullpart n)]
  set S1 := S.filter (fun n => fullpart n = 1)
  set S3 := (S.filter (fun n => ¬ fullpart n = 1)).filter (fun n => lim < fullpart n)
  set S2 := (S.filter (fun n => ¬ fullpart n = 1)).filter (fun n => ¬ lim < fullpart n)
  have hS1 : ∑ n ∈ S1, mstar C C0 θ L n ≤ Ks * Y / log x ^ ((3 : ℝ) + 1) *
      (C * log L ^ (-(1 / 2 : ℝ)) *
        ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) / ((k : ℝ) + 2) + log x ^ (1 - (3 : ℝ))) := by
    have heq : ∀ n ∈ S1, mstar C C0 θ L n = sqw C C0 θ L n := by
      intro n hn
      have hnS := (mem_filter.mp hn).1
      have h1 := (mem_filter.mp hn).2
      have hsp : sqpart n = n := by
        have := fullpart_mul_sqpart (hn0 n hnS)
        rwa [h1, one_mul] at this
      rw [mstar_eq n (hn0 n hnS), h1, mstar_one, one_mul, hsp]
    rw [sum_congr rfl heq]
    have hfil : S1.filter (fun u => ¬ u.Prime) = S1 :=
      filter_true_of_mem (fun n hn => (hS n (mem_filter.mp hn).1).2.2)
    have hY29 : x ^ (0.29 : ℝ) ≤ Y := by
      have h := (le_div_iff₀ hc0).mpr (show x ^ (0.29 : ℝ) * c ≤ x ^ (0.3 : ℝ) by linarith)
      linarith
    have hb := ((hsq _ hw).2.2 x x Y hx2 le_rfl (by linarith) hY29
      S1 (fun u hu => ⟨(hS u (mem_filter.mp hu).1).1, (hS u (mem_filter.mp hu).1).2.1⟩)).2
    rw [hfil] at hb
    refine hb.trans ?_
    have hpos : 0 ≤ Ks * Y / log x ^ ((3 : ℝ) + 1) := by positivity
    have ht := sqw_tsum_le (C0 := C0) (θ := θ) hC hL2 hL1
    gcongr
  have hS3 : ∑ n ∈ S3, mstar C C0 θ L n ≤ Ku * Y * x ^ (-(1 / 1500 : ℝ)) * (2 * x) ^ κ := by
    have hmem : ∀ n ∈ S3, x ≤ n ∧ (n : ℝ) < x + Y ∧
        ∃ m : ℕ, x ^ (1 / 1500 : ℝ) < m ∧ m ^ 2 ∣ n := by
      intro n hn
      have hnS := (mem_filter.mp (mem_filter.mp hn).1).1
      have hlt := (mem_filter.mp hn).2
      refine ⟨(hS n hnS).1, (hS n hnS).2.1, ?_⟩
      obtain ⟨m, hm2, hm3⟩ := squarefull_root (fullpart_ne_zero n) (fullpart_squarefull n)
      refine ⟨m, ?_, dvd_trans hm2 (fullpart_dvd (hn0 n hnS))⟩
      by_contra hle
      push Not at hle
      have h3 : ((m : ℝ)) ^ (3 : ℕ) ≤ (x ^ (1 / 1500 : ℝ)) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3
      rw [← Real.rpow_natCast (x ^ (1 / 1500 : ℝ)), ← Real.rpow_mul hx0.le] at h3
      have h4 : ((fullpart n : ℕ) : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by exact_mod_cast hm3
      have : (1 / 1500 : ℝ) * ((3 : ℕ) : ℝ) = 1 / 500 := by norm_num
      rw [this] at h3
      linarith
    have hcard := husq x x Y hx1 (div_le_self hx0.le hc) (le_mul_of_one_le_left hx0.le hc)
      hY1 hY2 S3 hmem
    have hbound : ∀ n ∈ S3, mstar C C0 θ L n ≤ (2 * x) ^ κ := by
      intro n hn
      have hnS := (mem_filter.mp (mem_filter.mp hn).1).1
      refine (hmle n (hn0 n hnS)).trans ?_
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hκ0
      linarith [(hS n hnS).2.1]
    calc ∑ n ∈ S3, mstar C C0 θ L n ≤ ∑ n ∈ S3, (2 * x) ^ κ := sum_le_sum hbound
      _ = #S3 * (2 * x) ^ κ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Ku * Y * x ^ (-(1 / 1500 : ℝ)) * (2 * x) ^ κ := by
          gcongr
  have hS2 : ∑ n ∈ S2, mstar C C0 θ L n ≤ 16 * Ks * Y / log x ^ ((3 : ℝ) + 1) *
      ((L : ℝ) ^ (-(1 / 8 : ℝ)) *
        ((∑' a : ℕ, (a : ℝ) ^ (-(15 / 8 : ℝ))) * ∑' c : ℕ, (c : ℝ) ^ (-(5 / 4 : ℝ)))) := by
    set Λ := S2.image fullpart
    have hΛ : ∀ l ∈ Λ, l ≠ 0 ∧ l ≠ 1 ∧ (l : ℝ) ≤ lim := by
      intro l hl
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hl
      exact ⟨fullpart_ne_zero n, (mem_filter.mp (mem_filter.mp hn).1).2,
        le_of_not_gt (mem_filter.mp hn).2⟩
    rw [← sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem fullpart hn)]
    have hlog2 : ∀ l ∈ Λ, log x ^ ((3 : ℝ) + 1) / 16 ≤ log (x / l) ^ ((3 : ℝ) + 1) := by
      intro l hl
      have hl0 : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (hΛ l hl).1
      have hsq2 : x ^ (1 / 2 : ℝ) ≤ x / l := by
        rw [le_div_iff₀ hl0]
        calc x ^ (1 / 2 : ℝ) * l ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
              gcongr
              exact (hΛ l hl).2.2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
          _ = x := by rw [← Real.rpow_add hx0]; norm_num
      have hl1 : log x / 2 ≤ log (x / l) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hsq2
        rw [Real.log_rpow hx0] at this
        linarith
      have e4 : (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) := by norm_num
      rw [e4, Real.rpow_natCast, Real.rpow_natCast]
      have h0 : 0 ≤ log x / 2 := by positivity
      have := pow_le_pow_left₀ h0 hl1 4
      have e : (log x / 2) ^ 4 = log x ^ 4 / 16 := by ring
      linarith
    have hinner : ∀ l ∈ Λ, ∑ n ∈ S2 with fullpart n = l, mstar C C0 θ L n ≤
        16 * Ks * Y / log x ^ ((3 : ℝ) + 1) * (mstar C C0 θ L l / l) := by
      intro l hl
      obtain ⟨hl0, hl1, hllim⟩ := hΛ l hl
      have hl0' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl0
      set F := S2.filter (fun n => fullpart n = l)
      have hFS : ∀ n ∈ F, n ∈ S := fun n hn =>
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hFl : ∀ n ∈ F, fullpart n = l := fun n hn => (mem_filter.mp hn).2
      have hrw : ∀ n ∈ F, mstar C C0 θ L n = mstar C C0 θ L l * sqw C C0 θ L (sqpart n) := by
        intro n hn
        rw [mstar_eq n (hn0 n (hFS n hn)), hFl n hn]
      have hnl : ∀ n ∈ F, n = l * sqpart n := by
        intro n hn
        rw [← hFl n hn, fullpart_mul_sqpart (hn0 n (hFS n hn))]
      have hinj : Set.InjOn sqpart F := by
        intro a ha b hb hab
        rw [hnl a ha, hnl b hb]
        exact congrArg (l * ·) hab
      rw [sum_congr rfl hrw, ← mul_sum, ← sum_image hinj]
      have hmem : ∀ u ∈ F.image sqpart, x / l ≤ u ∧ (u : ℝ) < x / l + Y / l := by
        intro u hu
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
        have hb := hS n (hFS n hn)
        have he : (n : ℝ) = l * sqpart n := by exact_mod_cast hnl n hn
        rw [he] at hb
        rw [← add_div, div_le_iff₀ hl0', lt_div_iff₀ hl0']
        constructor <;> linarith [hb.1, hb.2.1]
      have hX2 : 2 ≤ x / l := by
        rw [le_div_iff₀ hl0']
        linarith
      have hX29 : (x / l) ^ (0.29 : ℝ) ≤ Y / l := by
        rw [Real.div_rpow hx0.le hl0'.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hl0' _) hl0']
        have hl71 : (l : ℝ) ^ (0.71 : ℝ) ≤ x ^ (0.0015 : ℝ) := by
          calc (l : ℝ) ^ (0.71 : ℝ) ≤ lim ^ (0.71 : ℝ) := Real.rpow_le_rpow hl0'.le hllim (by norm_num)
            _ = x ^ (1 / 500 * 0.71 : ℝ) := by rw [hlim, ← Real.rpow_mul hx0.le]
            _ ≤ x ^ (0.0015 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hsplit : (l : ℝ) = (l : ℝ) ^ (0.29 : ℝ) * (l : ℝ) ^ (0.71 : ℝ) := by
          rw [← Real.rpow_add hl0']
          norm_num
        have hY3 : x ^ (0.2915 : ℝ) ≤ Y := by
          have h := (le_div_iff₀ hc0).mpr (show x ^ (0.2915 : ℝ) * c ≤ x ^ (0.3 : ℝ) by linarith)
          linarith
        have h29 : x ^ (0.29 : ℝ) * x ^ (0.0015 : ℝ) = x ^ (0.2915 : ℝ) := by
          rw [← Real.rpow_add hx0]
          norm_num
        calc x ^ (0.29 : ℝ) * l = (l : ℝ) ^ (0.29 : ℝ) * (x ^ (0.29 : ℝ) * (l : ℝ) ^ (0.71 : ℝ)) := by
              conv_lhs => rw [hsplit]
              ring
          _ ≤ (l : ℝ) ^ (0.29 : ℝ) * (x ^ (0.29 : ℝ) * x ^ (0.0015 : ℝ)) := by gcongr
          _ ≤ (l : ℝ) ^ (0.29 : ℝ) * Y := by rw [h29]; gcongr
          _ = Y * (l : ℝ) ^ (0.29 : ℝ) := by ring
      have hxY : x / l + Y / l ≤ 2 * (x / l) := by
        rw [← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hl0']
        linarith
      have hb := ((hsq _ hw).2.2 (x / l) (x / l) (Y / l) hX2 le_rfl hxY hX29 _ hmem).1
      have hml : 0 ≤ mstar C C0 θ L l := mstar_nonneg hC0 l
      have hlx4 : 0 < log x ^ ((3 : ℝ) + 1) := by positivity
      calc mstar C C0 θ L l * ∑ s ∈ F.image sqpart, sqw C C0 θ L s
          ≤ mstar C C0 θ L l * (Ks * (Y / l) / log (x / l) ^ ((3 : ℝ) + 1)) := by gcongr
        _ ≤ mstar C C0 θ L l * (Ks * (Y / l) / (log x ^ ((3 : ℝ) + 1) / 16)) := by
            gcongr
            exact hlog2 l hl
        _ = 16 * Ks * Y / log x ^ ((3 : ℝ) + 1) * (mstar C C0 θ L l / l) := by
            field_simp
    have hrank : ∑ l ∈ Λ, mstar C C0 θ L l / l ≤ (L : ℝ) ^ (-(1 / 8 : ℝ)) *
        ((∑' a : ℕ, (a : ℝ) ^ (-(15 / 8 : ℝ))) * ∑' c : ℕ, (c : ℝ) ^ (-(5 / 4 : ℝ))) := by
      refine rankin_squarefull ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _) _ ?_
      · intro l hl
        obtain ⟨n, _, rfl⟩ := mem_image.mp hl
        exact ⟨fullpart_ne_zero n, fullpart_squarefull n⟩
      · intro l hl
        obtain ⟨hl0, hl1, _⟩ := hΛ l hl
        have hl0' : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero hl0
        by_cases hm : mstar C C0 θ L l = 0
        · rw [hm, zero_div]
          positivity
        have hLl : (L : ℝ) ≤ l := by
          obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (show 1 < l by omega)
          exact_mod_cast (mstar_ne_zero_ge hm p hp).trans (Nat.le_of_mem_primeFactors hp)
        have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        have h1 : mstar C C0 θ L l / l ≤ (l : ℝ) ^ (κ - 1) := by
          rw [Real.rpow_sub hl0', Real.rpow_one]
          gcongr
          exact hmle l hl0
        have h2 : (l : ℝ) ^ (κ - 1) ≤ (l : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0)
            (by linarith)
        have h3 : (l : ℝ) ^ (-(3 / 4 : ℝ)) = (l : ℝ) ^ (-(1 / 8 : ℝ)) * (l : ℝ) ^ (-(5 / 8 : ℝ)) := by
          rw [← Real.rpow_add hl0']
          norm_num
        have h4 : (l : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (L : ℝ) ^ (-(1 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hL0 hLl (by norm_num)
        calc mstar C C0 θ L l / l ≤ (l : ℝ) ^ (-(1 / 8 : ℝ)) * (l : ℝ) ^ (-(5 / 8 : ℝ)) := by
              rw [← h3]
              exact h1.trans h2
          _ ≤ (L : ℝ) ^ (-(1 / 8 : ℝ)) * (l : ℝ) ^ (-(5 / 8 : ℝ)) := by gcongr
    calc ∑ l ∈ Λ, ∑ n ∈ S2 with fullpart n = l, mstar C C0 θ L n
        ≤ ∑ l ∈ Λ, 16 * Ks * Y / log x ^ ((3 : ℝ) + 1) * (mstar C C0 θ L l / l) :=
          sum_le_sum hinner
      _ = 16 * Ks * Y / log x ^ ((3 : ℝ) + 1) * ∑ l ∈ Λ, mstar C C0 θ L l / l := by
          rw [mul_sum]
      _ ≤ _ := by
          have : 0 ≤ 16 * Ks * Y / log x ^ ((3 : ℝ) + 1) := by positivity
          gcongr
  linarith

theorem eventually_rpow_ge (a b : ℝ) (ha : 0 < a) : ∀ᶠ x : ℝ in Filter.atTop, b ≤ x ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop b

theorem eventually_small {f : ℝ → ℝ} (hf : Filter.Tendsto f Filter.atTop (nhds 0)) (ε : ℝ)
    (hε : 0 < ε) : ∀ᶠ x : ℝ in Filter.atTop, f x ≤ ε :=
  (hf.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)

theorem eventually_log_pow_small {r s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, x ^ (-s) * log x ^ r ≤ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).bound hε
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at hx
  have hl : 0 ≤ log x ^ r := Real.rpow_nonneg (Real.log_nonneg hx1) _
  rw [abs_of_nonneg hl] at hx
  have hp : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx0 _
  calc x ^ (-s) * log x ^ r ≤ x ^ (-s) * (ε * x ^ s) := mul_le_mul_of_nonneg_left hx hp.le
    _ = ε * (x ^ (-s) * x ^ s) := by ring
    _ = ε := by rw [← Real.rpow_add hx0]; simp

theorem composite_mass {C C0 θ κ c : ℝ} (hC : 1 ≤ C) (hC0 : 0 ≤ C0) (hθκ : θ < κ)
    (hκ0 : 0 ≤ κ) (hκ : κ < 1 / 1500) (hc : 1 ≤ c) :
    ∀ δ : ℝ, 0 < δ → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L → ∀ x Y : ℝ, (L : ℝ) / 2 ≤ x →
      x ^ (0.3 : ℝ) / c ≤ Y → Y ≤ c * x ^ (0.3 : ℝ) → ∀ S : Finset ℕ,
      (∀ n ∈ S, x ≤ n ∧ (n : ℝ) < x + Y ∧ ¬ n.Prime) →
      ∑ n ∈ S, mstar C C0 θ L n ≤ δ * Y / log x ^ 4 := by
  intro δ hδ
  obtain ⟨Ks, hKs, hsq⟩ := squarefree_sums hC (by norm_num : (2 : ℝ) ≤ 3)
  obtain ⟨Ku, hKu, husq⟩ := square_divisors hc
  set Z := (∑' a : ℕ, (a : ℝ) ^ (-(15 / 8 : ℝ))) * ∑' c : ℕ, (c : ℝ) ^ (-(5 / 4 : ℝ)) with hZdef
  set T := ∑' k : ℕ, log ((k : ℝ) + 2) ^ (-(5 / 2 : ℝ)) / ((k : ℝ) + 2) with hTdef
  have hZ : 0 ≤ Z := mul_nonneg (tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (tsum_nonneg (fun a => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hT : 0 ≤ T := tsum_nonneg (fun k => by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg h1) _) (by linarith))
  have hC0' : (0 : ℝ) < C := by linarith
  have hcC : 0 < C * 2 ^ C0 := by positivity
  have exs : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ∧ c ≤ x ^ (0.7 : ℝ) ∧ c ≤ x ^ (0.01 : ℝ) ∧
      c ≤ x ^ (0.0085 : ℝ) ∧ 2 ≤ x ^ (499 / 500 : ℝ) ∧
      x ^ (-(1 / 1500 - κ)) * log x ^ ((3 : ℝ) + 1) ≤ δ / 3 / (Ku * 2 ^ κ) ∧
      log x ^ (-(2 : ℝ)) ≤ δ / 6 / Ks :=
    (Filter.eventually_ge_atTop 2).and ((eventually_rpow_ge _ _ (by norm_num)).and
      ((eventually_rpow_ge _ _ (by norm_num)).and ((eventually_rpow_ge _ _ (by norm_num)).and
      ((eventually_rpow_ge _ _ (by norm_num)).and ((eventually_log_pow_small (by linarith)
        (by positivity)).and (eventually_small
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp Real.tendsto_log_atTop)
          _ (by positivity)))))))
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp exs
  have hpl := (isLittleO_log_rpow_rpow_atTop C0 (sub_pos.mpr hθκ)).bound (inv_pos.mpr hcC)
  have els : ∀ᶠ t : ℝ in Filter.atTop, 2 ≤ t ∧ 2 * X0 ≤ t ∧ Real.exp 1 ≤ t ∧
      2 * C ^ (1 / (3 : ℝ)) ≤ log t ∧
      ‖log t ^ C0‖ ≤ (C * 2 ^ C0)⁻¹ * ‖t ^ (κ - θ)‖ ∧
      log t ^ (-(1 / 2 : ℝ)) ≤ δ / 6 / (Ks * C * T + 1) ∧
      t ^ (-(1 / 8 : ℝ)) ≤ δ / 3 / (16 * Ks * Z + 1) :=
    (Filter.eventually_ge_atTop 2).and ((Filter.eventually_ge_atTop _).and
      ((Filter.eventually_ge_atTop _).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (hpl.and
      ((eventually_small ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          Real.tendsto_log_atTop) _ (by positivity)).and
       (eventually_small (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)) _
          (by positivity)))))))
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.mp els
  refine ⟨⌈t0⌉₊, fun L hL x Y hx hY1 hY2 S hS => ?_⟩
  have hLt : t0 ≤ (L : ℝ) := (Nat.le_ceil t0).trans (by exact_mod_cast hL)
  obtain ⟨hL2', hLX, hLe, hLlog, _, hLhalf, hL8⟩ := ht0 L hLt
  have hL2 : 2 ≤ L := by exact_mod_cast hL2'
  have hxX : X0 ≤ x := by linarith
  obtain ⟨hx2, hc7, hc01, hc0085, h499, hsmall1, hsmall2⟩ := hX0 x hxX
  have hx0 : 0 < x := by linarith
  have hsplit : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have E1 : c * x ^ (0.3 : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_right hc7 (Real.rpow_pos_of_pos hx0 (0.3 : ℝ)).le
    rw [hsplit] at this
    norm_num at this
    linarith
  have E2 : c * x ^ (0.29 : ℝ) ≤ x ^ (0.3 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hc01 (Real.rpow_pos_of_pos hx0 (0.29 : ℝ)).le
    rw [hsplit] at this
    norm_num at this ⊢
    linarith
  have E3 : c * x ^ (0.2915 : ℝ) ≤ x ^ (0.3 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hc0085 (Real.rpow_pos_of_pos hx0 (0.2915 : ℝ)).le
    rw [hsplit] at this
    norm_num at this ⊢
    linarith
  have E4 : 2 * x ^ (1 / 500 : ℝ) ≤ x := by
    have := mul_le_mul_of_nonneg_right h499 (Real.rpow_pos_of_pos hx0 (1 / 500 : ℝ)).le
    rw [hsplit] at this
    norm_num at this
    linarith
  have hL1 : ∀ p : ℕ, L ≤ p → 2 * C ^ (1 / (3 : ℝ)) ≤ log p := by
    intro p hp
    exact (ht0 p (hLt.trans (by exact_mod_cast hp))).2.2.2.1
  have hL3 : ∀ p : ℕ, L ≤ p → p.Prime → C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ (p : ℝ) ^ κ := by
    intro p hp _
    have hpt : t0 ≤ (p : ℝ) := hLt.trans (by exact_mod_cast hp)
    obtain ⟨_, _, hpe, _, hb, _, _⟩ := ht0 p hpt
    have hp0 : (0 : ℝ) < p := by linarith [Real.exp_pos 1]
    have hlp : 1 ≤ log p := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hpe
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_pos (Real.rpow_pos_of_pos hp0 _)] at hb
    have h1 : (1 + log p) ^ C0 ≤ 2 ^ C0 * log p ^ C0 := by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hC0
    have h2 : C * 2 ^ C0 * log p ^ C0 ≤ (p : ℝ) ^ (κ - θ) := by
      have := mul_le_mul_of_nonneg_left hb hcC.le
      rwa [← mul_assoc, mul_inv_cancel₀ hcC.ne', one_mul] at this
    have h3 : (p : ℝ) ^ (κ - θ) * (p : ℝ) ^ θ = (p : ℝ) ^ κ := by
      rw [← Real.rpow_add hp0]
      ring_nf
    have hpθ : 0 < (p : ℝ) ^ θ := Real.rpow_pos_of_pos hp0 _
    calc C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ C * (2 ^ C0 * log p ^ C0) * (p : ℝ) ^ θ := by
          gcongr
      _ = (C * 2 ^ C0 * log p ^ C0) * (p : ℝ) ^ θ := by ring
      _ ≤ (p : ℝ) ^ (κ - θ) * (p : ℝ) ^ θ := by gcongr
      _ = (p : ℝ) ^ κ := h3
  have hcore := composite_mass_core (C0 := C0) (θ := θ) hC hκ0 (by linarith) hc hL2 hsq hKs.le husq
    hL1 hL3 hx2 hY1 hY2 E1 E2 E3 E4 S hS
  have hlx : 0 < log x := Real.log_pos (by linarith)
  have e4 : log x ^ ((3 : ℝ) + 1) = log x ^ 4 := by
    rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e4] at hcore hsmall1
  set Q := Y / log x ^ 4 with hQ
  have hY0 : 0 < Y := lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hx0 _) (by linarith)) hY1
  have hQ0 : 0 < Q := by positivity
  have hlx4 : 0 < log x ^ 4 := by positivity
  have t1 : Ku * Y * x ^ (-(1 / 1500 : ℝ)) * (2 * x) ^ κ =
      Q * (Ku * 2 ^ κ * (x ^ (-(1 / 1500 - κ)) * log x ^ 4)) := by
    rw [Real.mul_rpow (by norm_num) hx0.le, hQ]
    have : x ^ (-(1 / 1500 - κ)) = x ^ (-(1 / 1500 : ℝ)) * x ^ κ := by
      rw [hsplit]
      ring_nf
    rw [this]
    field_simp
  have t1b : Ku * 2 ^ κ * (x ^ (-(1 / 1500 - κ)) * log x ^ 4) ≤ δ / 3 := by
    have hk : 0 < Ku * 2 ^ κ := by positivity
    calc Ku * 2 ^ κ * (x ^ (-(1 / 1500 - κ)) * log x ^ 4) ≤ Ku * 2 ^ κ * (δ / 3 / (Ku * 2 ^ κ)) :=
          mul_le_mul_of_nonneg_left hsmall1 hk.le
      _ = δ / 3 := by field_simp
  have t2 : Ks * Y / log x ^ 4 * (C * log L ^ (-(1 / 2 : ℝ)) * T + log x ^ (1 - (3 : ℝ))) =
      Q * (Ks * C * T * log L ^ (-(1 / 2 : ℝ)) + Ks * log x ^ (-(2 : ℝ))) := by
    rw [hQ, show (1 - (3 : ℝ)) = -2 by norm_num]
    ring
  have t2a : Ks * C * T * log L ^ (-(1 / 2 : ℝ)) ≤ δ / 6 := by
    have hk : 0 ≤ Ks * C * T := by positivity
    calc Ks * C * T * log L ^ (-(1 / 2 : ℝ)) ≤ Ks * C * T * (δ / 6 / (Ks * C * T + 1)) :=
          mul_le_mul_of_nonneg_left hLhalf hk
      _ ≤ δ / 6 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have e : δ / 6 * (Ks * C * T + 1) = Ks * C * T * (δ / 6) + δ / 6 := by ring
          have : 0 ≤ δ / 6 := by positivity
          linarith
  have t2b : Ks * log x ^ (-(2 : ℝ)) ≤ δ / 6 := by
    calc Ks * log x ^ (-(2 : ℝ)) ≤ Ks * (δ / 6 / Ks) := mul_le_mul_of_nonneg_left hsmall2 hKs.le
      _ = δ / 6 := by field_simp
  have t3 : 16 * Ks * Y / log x ^ 4 * ((L : ℝ) ^ (-(1 / 8 : ℝ)) * Z) =
      Q * (16 * Ks * Z * (L : ℝ) ^ (-(1 / 8 : ℝ))) := by
    rw [hQ]
    ring
  have t3b : 16 * Ks * Z * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ / 3 := by
    have hk : 0 ≤ 16 * Ks * Z := by positivity
    calc 16 * Ks * Z * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 16 * Ks * Z * (δ / 3 / (16 * Ks * Z + 1)) :=
          mul_le_mul_of_nonneg_left hL8 hk
      _ ≤ δ / 3 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have e : δ / 3 * (16 * Ks * Z + 1) = 16 * Ks * Z * (δ / 3) + δ / 3 := by ring
          have : 0 ≤ δ / 3 := by positivity
          linarith
  rw [t1, t2, t3] at hcore
  have hfin : δ * Y / log x ^ 4 = Q * δ := by
    rw [hQ]
    ring
  rw [hfin]
  have := mul_le_mul_of_nonneg_left (show Ku * 2 ^ κ * (x ^ (-(1 / 1500 - κ)) * log x ^ 4) +
    (Ks * C * T * log L ^ (-(1 / 2 : ℝ)) + Ks * log x ^ (-(2 : ℝ))) +
    16 * Ks * Z * (L : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ by linarith) hQ0.le
  linarith

end Selberg.FixedPoint
