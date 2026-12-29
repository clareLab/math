module

public import B0189.Petz.Pinching
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace B0189

open Matrix Filter Topology
open scoped ComplexOrder

section PiKronecker

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def piKronecker (M : Fin n → Matrix ι ι ℂ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun a b => ∏ k, M k (a k) (b k)

omit [Fintype ι] [DecidableEq ι] in
theorem piKronecker_apply (M : Fin n → Matrix ι ι ℂ) (a b : Fin n → ι) :
    piKronecker M a b = ∏ k, M k (a k) (b k) := rfl

omit [DecidableEq ι] in
theorem piKronecker_mul (M N : Fin n → Matrix ι ι ℂ) :
    piKronecker M * piKronecker N = piKronecker fun k => M k * N k := by
  ext a c
  change ∑ b : Fin n → ι, (∏ k, M k (a k) (b k)) * (∏ k, N k (b k) (c k)) =
    ∏ k, ∑ x, M k (a k) x * N k x (c k)
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun b _ => Finset.prod_mul_distrib.symm

omit [Fintype ι] in
theorem piKronecker_one : (piKronecker fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext a b
  change ∏ k, (if a k = b k then (1 : ℂ) else 0) = if a = b then 1 else 0
  by_cases h : a = b
  · subst h
    simp
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

omit [Fintype ι] [DecidableEq ι] in
theorem conjTranspose_piKronecker (M : Fin n → Matrix ι ι ℂ) :
    (piKronecker M)ᴴ = piKronecker fun k => (M k)ᴴ := by
  ext a b
  simp only [conjTranspose_apply, piKronecker_apply, star_prod]

omit [DecidableEq ι] in
theorem trace_piKronecker (M : Fin n → Matrix ι ι ℂ) :
    (piKronecker M).trace = ∏ k, (M k).trace := by
  simp only [trace, diag_apply, piKronecker_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [DecidableEq ι] in
theorem piKronecker_sum [Fintype κ] (f : Fin n → κ → Matrix ι ι ℂ) :
    (piKronecker fun k => ∑ i, f k i) = ∑ p : Fin n → κ, piKronecker fun k => f k (p k) := by
  ext a b
  refine Eq.trans ?_
    (Matrix.sum_apply a b Finset.univ fun p : Fin n → κ => piKronecker fun k => f k (p k)).symm
  change ∏ k, (∑ i, f k i) (a k) (b k) = ∑ p : Fin n → κ, ∏ k, f k (p k) (a k) (b k)
  calc ∏ k, (∑ i, f k i) (a k) (b k) = ∏ k, ∑ i, f k i (a k) (b k) :=
        Finset.prod_congr rfl fun k _ => Matrix.sum_apply _ _ _ _
    _ = ∑ p : Fin n → κ, ∏ k, f k (p k) (a k) (b k) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

omit [Fintype ι] [DecidableEq ι] in
theorem piKronecker_smul (c : Fin n → ℝ) (M : Fin n → Matrix ι ι ℂ) :
    (piKronecker fun k => c k • M k) = (∏ k, c k) • piKronecker M := by
  ext a b
  change ∏ k, c k • M k (a k) (b k) = (∏ k, c k) • ∏ k, M k (a k) (b k)
  simp only [Complex.real_smul, Finset.prod_mul_distrib, Complex.ofReal_prod]

omit [Fintype ι] [DecidableEq ι] in
theorem piKronecker_eq_zero (M : Fin n → Matrix ι ι ℂ) {k : Fin n} (hk : M k = 0) :
    piKronecker M = 0 := by
  ext a b
  change ∏ k, M k (a k) (b k) = 0
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; rfl)

omit [Fintype ι] [DecidableEq ι] in
theorem isSelfAdjoint_piKronecker {M : Fin n → Matrix ι ι ℂ} (hM : ∀ k, IsSelfAdjoint (M k)) :
    IsSelfAdjoint (piKronecker M) := by
  show (piKronecker M)ᴴ = _
  rw [conjTranspose_piKronecker]
  exact congrArg piKronecker (funext fun k => hM k)

variable [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] [Fintype κ] in
theorem piKronecker_resolution_mul (P : κ → Matrix ι ι ℂ)
    (hP : ∀ k l, P k * P l = if k = l then P k else 0) (p p' : Fin n → κ) :
    (piKronecker fun k => P (p k)) * (piKronecker fun k => P (p' k)) =
      if p = p' then piKronecker fun k => P (p k) else 0 := by
  rw [piKronecker_mul]
  split_ifs with h
  · subst h
    simp [hP]
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact piKronecker_eq_zero _ (k := k) (by rw [hP, ite_eq_right hk])

omit [Fintype ι] [DecidableEq κ] in
theorem sum_piKronecker_resolution (P : κ → Matrix ι ι ℂ) (hsum : ∑ k, P k = 1) :
    ∑ p : Fin n → κ, (piKronecker fun k => P (p k)) = 1 := by
  rw [← piKronecker_sum (fun (_ : Fin n) (i : κ) => P i)]
  simp only [hsum]
  exact piKronecker_one

theorem piKronecker_const_eq_sum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (piKronecker fun _ : Fin n => A) = ∑ p : Fin n → ι,
      (∏ k, hA.eigenvalues (p k)) • piKronecker fun k => eigenvectorProjection hA (p k) := by
  conv_lhs => rw [← sum_smul_eigenvectorProjection hA]
  rw [piKronecker_sum (fun _ i => hA.eigenvalues i • eigenvectorProjection hA i)]
  exact Finset.sum_congr rfl fun p _ =>
    piKronecker_smul (fun k => hA.eigenvalues (p k)) (fun k => eigenvectorProjection hA (p k))

theorem cfc_rpow_piKronecker {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (q : ℝ) :
    cfc (fun r : ℝ => r ^ q) (piKronecker fun _ : Fin n => A) =
      piKronecker fun _ => cfc (fun r : ℝ => r ^ q) A := by
  have hR := piKronecker_resolution_mul (n := n) _ (eigenvectorProjection_mul hA.1)
  have hRs := sum_piKronecker_resolution (n := n) _ (sum_eigenvectorProjection hA.1)
  have hRh : ∀ p : Fin n → ι,
      IsSelfAdjoint (piKronecker fun k => eigenvectorProjection hA.1 (p k)) := fun p =>
    isSelfAdjoint_piKronecker fun k => isSelfAdjoint_eigenvectorProjection hA.1 (p k)
  have hsa := isSelfAdjoint_sum_smul hRh (fun p => ∏ k, hA.1.eigenvalues (p k))
  rw [piKronecker_const_eq_sum hA.1, cfc_sum_smul_of_resolution _ _ hR hRs hsa,
    cfc_eq_sum_eigenvectorProjection hA.1, piKronecker_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [piKronecker_smul (fun k => hA.1.eigenvalues (p k) ^ q)
    (fun k => eigenvectorProjection hA.1 (p k)),
    Real.finsetProd_rpow _ _ (fun k _ => hA.eigenvalues_nonneg (p k))]

theorem posSemidef_piKronecker {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (piKronecker fun _ : Fin n => A).PosSemidef := by
  have hR := piKronecker_resolution_mul (n := n) _ (eigenvectorProjection_mul hA.1)
  have hRh : ∀ p : Fin n → ι,
      IsSelfAdjoint (piKronecker fun k => eigenvectorProjection hA.1 (p k)) := fun p =>
    isSelfAdjoint_piKronecker fun k => isSelfAdjoint_eigenvectorProjection hA.1 (p k)
  have hRp : ∀ p : Fin n → ι,
      (piKronecker fun k => eigenvectorProjection hA.1 (p k)).PosSemidef := fun p =>
    posSemidef_of_isSelfAdjoint_of_idempotent (hRh p) (by rw [hR, ite_eq_left rfl])
  rw [piKronecker_const_eq_sum hA.1]
  exact posSemidef_sum_smul hRp fun p => Finset.prod_nonneg fun k _ => hA.eigenvalues_nonneg (p k)

end PiKronecker

section Types

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def sequenceType (p : Fin n → ι) : ι → Fin (n + 1) := fun i =>
  ⟨(Finset.univ.filter fun k => p k = i).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

omit [Fintype ι] in
theorem prod_eq_prod_pow_sequenceType [Fintype ι] (y : ι → ℝ) (p : Fin n → ι) :
    ∏ k, y (p k) = ∏ i, y i ^ (sequenceType p i : ℕ) := by
  rw [← Finset.prod_fiberwise Finset.univ p (fun k => y (p k))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2], Finset.prod_const]
  rfl

end Types

section Limit

theorem le_of_pow_le_mul_pow {a b c : ℝ} (hb : 0 ≤ b)
    (h : ∀ n : ℕ, 0 < n → a ^ n ≤ ((n : ℝ) + 1) ^ c * b ^ n) : a ≤ b := by
  rcases lt_or_ge a 0 with ha | ha
  · linarith
  have key : ∀ n : ℕ, 0 < n → a ≤ ((n : ℝ) + 1) ^ (c / n) * b := fun n hn => by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 := Real.rpow_le_rpow (pow_nonneg ha n) (h n hn) (inv_nonneg.2 (Nat.cast_nonneg n))
    rw [Real.pow_rpow_inv_natCast ha hn.ne', Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
      (pow_nonneg hb n), Real.pow_rpow_inv_natCast hb hn.ne', ← Real.rpow_mul (by positivity),
      ← div_eq_mul_inv] at h1
    exact h1
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (c / n)) atTop (𝓝 1) := by
    have h1 := (tendsto_rpow_div_mul_add c 1 (-1) zero_ne_one).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine h1.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    congr 2
    ring
  have h2 := hlim.mul_const b
  rw [one_mul] at h2
  exact ge_of_tendsto h2 (eventually_atTop.2 ⟨1, fun n hn => key n hn⟩)

end Limit

section ArakiLiebThirring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_eq_re_of_isSelfAdjoint {M : Matrix ι ι ℂ} (hM : IsSelfAdjoint M) :
    M.trace = (M.trace.re : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  rw [← Complex.star_def, ← trace_conjTranspose, show Mᴴ = M from hM]

omit [DecidableEq ι] in
theorem trace_mul_eq_re_of_isSelfAdjoint {A B : Matrix ι ι ℂ} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : (A * B).trace = ((A * B).trace.re : ℂ) := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, show Aᴴ = A from hA,
    show Bᴴ = B from hB, trace_mul_comm]

theorem re_pow_of_eq_re {z : ℂ} (hz : z = (z.re : ℂ)) (n : ℕ) : (z ^ n).re = z.re ^ n := by
  rw [show z ^ n = ((z.re ^ n : ℝ) : ℂ) by rw [Complex.ofReal_pow, ← hz], Complex.ofReal_re]

theorem re_trace_rpow_mul_rpow_le {X Y : Matrix ι ι ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (cfc (fun r : ℝ => r ^ q) X * cfc (fun r : ℝ => r ^ q) Y).trace.re ≤
      (cfc (fun r : ℝ => r ^ q) (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y * X *
        cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y)).trace.re := by
  have hsY : IsSelfAdjoint (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y) := cfc_predicate _ _
  have hZ : (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y * X *
      cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y).PosSemidef := by
    have h := hX.conjTranspose_mul_mul_same (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y)
    rwa [show (cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y)ᴴ = _ from hsY] at h
  set Z := cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y * X * cfc (fun r : ℝ => r ^ (1 / 2 : ℝ)) Y
    with hZdef
  have hZq : (cfc (fun r : ℝ => r ^ q) Z).PosSemidef :=
    posSemidef_cfc hZ.1 fun k => Real.rpow_nonneg (hZ.eigenvalues_nonneg k) q
  refine le_of_pow_le_mul_pow (c := Fintype.card ι * (1 - q)) (re_trace_nonneg hZq)
    fun n hn => ?_
  set P := eigenvectorProjection hY.1 with hPdef
  set R : (Fin n → ι) → Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    fun p => piKronecker fun k => P (p k) with hRdef
  have hR : ∀ p p', R p * R p' = if p = p' then R p else 0 :=
    piKronecker_resolution_mul P (eigenvectorProjection_mul hY.1)
  set Q : (ι → Fin (n + 1)) → Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    fun t => ∑ p ∈ Finset.univ.filter (fun p => sequenceType p = t), R p with hQdef
  have hQ : ∀ t t', Q t * Q t' = if t = t' then Q t else 0 :=
    sum_fiberwise_resolution R sequenceType hR
  have hQs : ∑ t, Q t = 1 := by
    rw [hQdef, Finset.sum_fiberwise]
    exact sum_piKronecker_resolution P (sum_eigenvectorProjection hY.1)
  have hQh : ∀ t, IsSelfAdjoint (Q t) := fun t => by
    show star _ = _
    rw [star_sum]
    exact Finset.sum_congr rfl fun p _ =>
      (isSelfAdjoint_piKronecker fun k => isSelfAdjoint_eigenvectorProjection hY.1 (p k)).star_eq
  set ν : (ι → Fin (n + 1)) → ℝ := fun t => ∏ i, hY.1.eigenvalues i ^ (t i : ℕ) with hνdef
  have hν : ∀ t, 0 ≤ ν t := fun t =>
    Finset.prod_nonneg fun i _ => pow_nonneg (hY.eigenvalues_nonneg i) _
  have hYn : (piKronecker fun _ : Fin n => Y) = ∑ t, ν t • Q t := by
    rw [piKronecker_const_eq_sum hY.1]
    simp only [hQdef, Finset.smul_sum]
    rw [← Finset.sum_fiberwise Finset.univ sequenceType]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun p hp => ?_
    rw [prod_eq_prod_pow_sequenceType, (Finset.mem_filter.1 hp).2]
  have h := re_trace_rpow_mul_rpow_le_of_resolution (posSemidef_piKronecker (n := n) hX) Q hQ
    hQs hQh hν hq0 hq1
  rw [← hYn, cfc_rpow_piKronecker hX, cfc_rpow_piKronecker hY, cfc_rpow_piKronecker hY,
    piKronecker_mul, piKronecker_mul, piKronecker_mul, ← hZdef, cfc_rpow_piKronecker hZ,
    trace_piKronecker, trace_piKronecker, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    re_pow_of_eq_re (trace_mul_eq_re_of_isSelfAdjoint (cfc_predicate _ _) (cfc_predicate _ _)),
    re_pow_of_eq_re (trace_eq_re_of_isSelfAdjoint (cfc_predicate _ _)),
    Fintype.card_fun, Fintype.card_fin] at h
  refine h.trans_eq ?_
  congr 1
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast, ← Real.rpow_mul
    (by positivity)]

end ArakiLiebThirring

end B0189

end
