module

public import B0039.Comparison.CouplingEnergy
public import B0039.Comparison.Truncation

@[expose] public section

namespace B0039

noncomputable section

section Realization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

def TransInv (M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ) : Prop :=
  ∀ (u u' : Fin r → Ω) (s s' t : Fin m → LampVal k), M (u, s + t) (u', s' + t) = M (u, s) (u', s')

theorem transInv_lampKernel (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) :
    TransInv (lampKernel P κ (m := m)) := by
  intro u u' s s' t
  simp only [lampKernel, Prod.mk.injEq, add_left_inj, add_right_comm s t]

omit [Fintype Ω] in
theorem transInv_lazyK {M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : TransInv M) :
    TransInv (lazyK M) := by
  intro u u' s s' t
  rw [lazyK_apply, lazyK_apply, hM]
  simp only [Prod.mk.injEq, add_left_inj]

omit [Fintype Ω] in
theorem transInv_one : TransInv (1 : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ) := by
  intro u u' s s' t
  simp only [Matrix.one_apply, Prod.mk.injEq, add_left_inj]

omit [DecidableEq Ω] in
theorem transInv_mul {M N : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : TransInv M)
    (hN : TransInv N) : TransInv (M * N) := by
  intro u u'' s s'' t
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [← sum_shift t (fun s' => M (u, s + t) (u', s') * N (u', s') (u'', s'' + t))]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [hM, hN]

theorem transInv_pow {M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : TransInv M)
    (n : ℕ) : TransInv (M ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact transInv_one
  | succ n ih =>
    rw [pow_succ]
    exact transInv_mul ih hM

theorem transInv_cesaro {M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : TransInv M)
    (T : ℕ) : TransInv (cesaro M T) := by
  intro u u' s s' t
  rw [cesaro_apply, cesaro_apply]
  congr 1
  exact Finset.sum_congr rfl fun h _ => transInv_pow (transInv_lazyK hM) (h + 1) u u' s s' t

def incr (M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ) (π : Ω → ℝ)
    (z : Fin m → LampVal k) : ℝ :=
  ∑ u, resLaw π u * ∑ u', M (u, 0) (u', z)

omit [DecidableEq Ω] in
theorem isLaw_incr {M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : IsStoch M)
    {π : Ω → ℝ} (hπ : IsLaw π) : IsLaw (incr M π) := by
  refine ⟨fun z => Finset.sum_nonneg fun u _ => mul_nonneg (resLaw_nonneg hπ.1 u)
    (Finset.sum_nonneg fun u' _ => hM.1 _ _), ?_⟩
  unfold incr
  rw [Finset.sum_comm]
  have h : ∀ u : Fin r → Ω, ∑ z : Fin m → LampVal k, resLaw π u * ∑ u', M (u, 0) (u', z) =
      resLaw π u := by
    intro u
    rw [← Finset.mul_sum, Finset.sum_comm]
    have := hM.2 (u, 0)
    rw [Fintype.sum_prod_type] at this
    rw [this, mul_one]
  rw [Finset.sum_congr rfl fun u _ => h u]
  exact sum_resLaw hπ.2

omit [DecidableEq Ω] in
theorem kEnergy_transInv {M : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ} (hM : TransInv M)
    (π : Ω → ℝ) {X : Type*} [PseudoMetricSpace X] (f : (Fin m → LampVal k) → X) :
    kEnergy (lNu π) M (fun p => f p.2) = incrEnergy (incr M π) f := by
  have key : ∀ (u : Fin r → Ω) (s : Fin m → LampVal k) (u' : Fin r → Ω),
      ∑ s', M (u, s) (u', s') * dist (f s) (f s') ^ 2 =
        ∑ z, M (u, 0) (u', z) * dist (f s) (f (s + z)) ^ 2 := by
    intro u s u'
    rw [← sum_translate s (fun s' => M (u, s) (u', s') * dist (f s) (f s') ^ 2)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h := hM u u' 0 z s
    rw [zero_add, add_comm z s] at h
    rw [h]
  calc kEnergy (lNu π) M (fun p => f p.2)
      = ∑ u, ∑ s, ∑ u', ∑ z, resLaw π u / nQ m k *
          (M (u, 0) (u', z) * dist (f s) (f (s + z)) ^ 2) := by
        simp only [kEnergy, lNu]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_prod_type]
        dsimp only
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [← Finset.mul_sum, ← key u s u', Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ => by ring
    _ = incrEnergy (incr M π) f := by
        unfold incrEnergy incr
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [sum3_swap]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun u' _ => by ring

omit [Fintype Ω] in
theorem resampleCoupling_nonneg {π : Ω → ℝ} (hπ : ∀ x, 0 ≤ π x) (G : Finset (Fin r → Ω))
    (pq : LSpace Ω r m k × LSpace Ω r m k) : 0 ≤ resampleCoupling π G pq := by
  have hQ := nQ_pos m k
  unfold resampleCoupling lNu
  refine mul_nonneg (div_nonneg (resLaw_nonneg hπ _) hQ.le) ?_
  split_ifs <;> positivity

theorem resampleCoupling_margL (π : Ω → ℝ) (G : Finset (Fin r → Ω)) (p : LSpace Ω r m k) :
    ∑ q, resampleCoupling π G (p, q) = lNu π p := by
  unfold resampleCoupling
  dsimp only
  rw [← Finset.mul_sum]
  conv_rhs => rw [← mul_one (lNu π p)]
  congr 1
  by_cases h : p.1 ∈ G
  · simp only [h, ite_true]
    rw [Fintype.sum_prod_type]
    have e : ∀ u' : Fin r → Ω, ∑ s' : Fin m → LampVal k,
        (if (u', s').1 = p.1 then 1 / nQ m k else 0) = if u' = p.1 then 1 else 0 := by
      intro u'
      dsimp only
      split_ifs
      · exact sum_inv_nQ
      · simp
    rw [Finset.sum_congr rfl fun u' _ => e u', Finset.sum_ite_eq']
    simp
  · simp only [h, ite_false]
    rw [Finset.sum_ite_eq']
    simp

omit [Fintype Ω] in
theorem resampleCoupling_symm (π : Ω → ℝ) (G : Finset (Fin r → Ω)) (p q : LSpace Ω r m k) :
    resampleCoupling π G (p, q) = resampleCoupling π G (q, p) := by
  unfold resampleCoupling lNu
  dsimp only
  by_cases hpq : q.1 = p.1
  · rw [hpq]
    by_cases hp : p.1 ∈ G
    · simp only [hp, ite_true]
    · simp only [hp, ite_false]
      by_cases hq : q = p
      · rw [hq]
      · rw [ite_eq_right hq, ite_eq_right (Ne.symm hq)]
  · have hne : q ≠ p := fun h => hpq (by rw [h])
    have h1 : (if p.1 ∈ G then (if q.1 = p.1 then 1 / nQ m k else 0)
        else (if q = p then (1 : ℝ) else 0)) = 0 := by
      split_ifs <;> rfl
    have h2 : (if q.1 ∈ G then (if p.1 = q.1 then 1 / nQ m k else 0)
        else (if p = q then (1 : ℝ) else 0)) = 0 := by
      rw [ite_eq_right (Ne.symm hpq), ite_eq_right (Ne.symm hne)]
      split_ifs <;> rfl
    rw [h1, h2, mul_zero, mul_zero]

theorem resampleCoupling_margR (π : Ω → ℝ) (G : Finset (Fin r → Ω)) (q : LSpace Ω r m k) :
    ∑ p, resampleCoupling π G (p, q) = lNu π q := by
  rw [Finset.sum_congr rfl fun p _ => resampleCoupling_symm π G p q]
  exact resampleCoupling_margL π G q

theorem energy_resampleCoupling_const (π : Ω → ℝ) (G : Finset (Fin r → Ω)) {X : Type*}
    [PseudoMetricSpace X] (f : (Fin m → LampVal k) → X) :
    energy (resampleCoupling π G) (fun p : LSpace Ω r m k => f p.2) =
      (∑ u ∈ G, resLaw π u) * lampVar f := by
  rw [energy_resampleCoupling, Finset.sum_mul]
  rfl

end Realization

end

end B0039
