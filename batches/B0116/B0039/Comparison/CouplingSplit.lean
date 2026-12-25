module

public import B0039.Comparison.Lamplighter

@[expose] public section

namespace B0039

noncomputable section

section Coupling

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

def qq (k : ℕ) : ℝ := Fintype.card (LampVal k)

theorem qq_pos (k : ℕ) : 0 < qq k := Nat.cast_pos.2 Fintype.card_pos

theorem nQ_eq (m k : ℕ) : nQ m k = qq k ^ m := by
  unfold nQ qq
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

omit [DecidableEq Ω] in
theorem mixAt_univ {ι A : Type*} [Fintype ι] [DecidableEq ι] (u u' : ι → A) :
    mixAt Finset.univ u u' = u' := by
  funext i
  simp [mixAt_apply]

theorem kEnergy_lampKernel (π : Ω → ℝ) (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k)
    {X : Type*} [PseudoMetricSpace X] (F : LSpace Ω r m k → X) :
    kEnergy (lNu π) (lampKernel P κ) F =
      wCell r * ∑ c, ∑ p : LSpace Ω r m k, lNu π p *
          ∑ y, P (p.1 c) y * dist (F p) (F (Function.update p.1 c y, p.2)) ^ 2 +
        wLamp r m * ∑ J, ∑ p : LSpace Ω r m k, lNu π p *
          dist (F p) (F (p.1, p.2 + Pi.single J (κ p.1))) ^ 2 := by
  unfold kEnergy
  have e : ∀ p : LSpace Ω r m k, ∑ q, lNu π p * lampKernel P κ p q * dist (F p) (F q) ^ 2 =
      lNu π p * ∑ q, lampKernel P κ p q * dist (F p) (F q) ^ 2 := by
    intro p
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  simp only [e, lampKernel_sum]
  exact sum_lin _ _ _ _ _

theorem energy_resampleCoupling (π : Ω → ℝ) (G : Finset (Fin r → Ω)) {X : Type*}
    [PseudoMetricSpace X]
    (F : LSpace Ω r m k → X) :
    energy (resampleCoupling π G) F = ∑ u ∈ G, resLaw π u *
      ∑ s, ∑ s', 1 / nQ m k * (1 / nQ m k) * dist (F (u, s)) (F (u, s')) ^ 2 := by
  unfold energy
  rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G),
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h0 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ G), ∑ s : Fin m → LampVal k,
      ∑ q : LSpace Ω r m k, resampleCoupling π G ((u, s), q) * dist (F (u, s)) (F q) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun s _ => ?_
    have hu' : u ∉ G := (Finset.mem_filter.1 hu).2
    unfold resampleCoupling
    simp only [hu', ite_false]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hq
    · rw [hq, dist_self]
      ring
    · ring
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have e : ∀ u' : Fin r → Ω, ∑ s' : Fin m → LampVal k,
      resampleCoupling π G ((u, s), (u', s')) * dist (F (u, s)) (F (u', s')) ^ 2 =
      if u' = u then ∑ s', resLaw π u * (1 / nQ m k * (1 / nQ m k) *
        dist (F (u, s)) (F (u, s')) ^ 2) else 0 := by
    intro u'
    unfold resampleCoupling lNu
    simp only [hu, ite_true]
    split_ifs with h
    · subst h
      exact Finset.sum_congr rfl fun s' _ => by ring
    · exact Finset.sum_eq_zero fun s' _ => by simp
  rw [Finset.sum_congr rfl fun u' _ => e u', Finset.sum_ite_eq']
  simp

omit [DecidableEq Ω] in
theorem resLaw_D_marg2 {π : Ω → ℝ} {D : Matrix Ω Ω ℝ} (hDπ : IsStat π D) (u' : Fin r → Ω) :
    ∑ u : Fin r → Ω, ∏ i, π (u i) * D (u i) (u' i) = resLaw π u' := by
  rw [← Fintype.prod_sum (fun i x => π x * D x (u' i))]
  exact Finset.prod_congr rfl fun i _ => hDπ (u' i)

omit [Fintype Ω] [DecidableEq Ω] in
theorem resLaw_D_split (π : Ω → ℝ) (D : Matrix Ω Ω ℝ) (u u' : Fin r → Ω) :
    ∏ i, π (u i) * D (u i) (u' i) = resLaw π u * ∏ i, D (u i) (u' i) :=
  Finset.prod_mul_distrib

omit [DecidableEq Ω] in
theorem sum_D_coord {D : Matrix Ω Ω ℝ} (hD : IsStoch D) (u : Fin r → Ω) (c : Fin r)
    (g : Ω → ℝ) : ∑ u' : Fin r → Ω, (∏ i, D (u i) (u' i)) * g (u' c) = ∑ y, D (u c) y * g y :=
  sum_prod_coord (fun i => D (u i)) (fun i => hD.2 (u i)) c g

omit [DecidableEq Ω] in
theorem cell_split {π : Ω → ℝ} (hπ : IsLaw π) {P D : Matrix Ω Ω ℝ} (hD : IsStoch D)
    (hsym : ∀ x y, π x * D x y = π y * D y x) {β : ℝ}
    (hcomp : ∀ (X : HadamardSpace) (f : Ω → X), kEnergy π D f ≤ β * kEnergy π P f)
    (X : HadamardSpace) (F : LSpace Ω r m k → X) (s : Fin m → LampVal k) :
    ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
        dist (F (q.1, s)) (F (q.2, s)) ^ 2 ≤
      β * ∑ c, ∑ u, resLaw π u *
        ∑ y, P (u c) y * dist (F (u, s)) (F (Function.update u c y, s)) ^ 2 := by
  have hw0 : ∀ a b, 0 ≤ π a * D a b := fun a b => mul_nonneg (hπ.1 a) (hD.1 a b)
  have hsplit := split_energy (w := fun a b => π a * D a b) hw0 hsym (fun u => F (u, s))
    Finset.univ
  simp only [mixAt_univ, mixAt_single] at hsplit
  refine hsplit.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have e1 : ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
      dist (F (q.1, s)) (F (Function.update q.1 c (q.2 c), s)) ^ 2 =
      ∑ u, resLaw π u * ∑ y, D (u c) y * dist (F (u, s)) (F (Function.update u c y, s)) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [resLaw_D_split, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    exact sum_D_coord hD u c (fun y => dist (F (u, s)) (F (Function.update u c y, s)) ^ 2)
  rw [e1]
  have hres : ∀ K : Matrix Ω Ω ℝ, ∑ u, resLaw π u *
      ∑ y, K (u c) y * dist (F (u, s)) (F (Function.update u c y, s)) ^ 2 =
      ∑ u, resLaw π u * kEnergy π K (fun x => F (Function.update u c x, s)) := by
    intro K
    have h := sum_resample π hπ.2 c
      (fun u => ∑ y, K (u c) y * dist (F (u, s)) (F (Function.update u c y, s)) ^ 2)
    simp only [Function.update_self, Function.update_idem] at h
    unfold resLaw
    rw [← h]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    simp only [kEnergy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hres D, hres P, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have h1 := hcomp X (fun x => F (Function.update u c x, s))
  have h2 := resLaw_nonneg hπ.1 u
  nlinarith

theorem update_eq_add_single (s : Fin m → LampVal k) (J : Fin m) (z : LampVal k) :
    Function.update s J (s J + z) = s + Pi.single J z := by
  funext i
  by_cases h : i = J
  · subst h
    simp
  · simp [h]

theorem lamp_split {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]
    (H : (Fin m → LampVal k) → X) :
    ∑ s, ∑ s', 1 / nQ m k * (1 / nQ m k) * dist (H s) (H s') ^ 2 ≤
      ∑ J, ∑ s, 1 / nQ m k * ∑ z, 1 / qq k * dist (H s) (H (s + Pi.single J z)) ^ 2 := by
  have hq := qq_pos k
  have hw0 : ∀ _a _b : LampVal k, (0 : ℝ) ≤ 1 / qq k * (1 / qq k) := fun _ _ => by positivity
  have hsplit := split_energy (w := fun _ _ : LampVal k => 1 / qq k * (1 / qq k)) hw0
    (fun _ _ => rfl) H Finset.univ
  have hprod : ∏ _i : Fin m, (1 / qq k * (1 / qq k)) = 1 / nQ m k * (1 / nQ m k) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nQ_eq, mul_pow, one_div_pow]
  have hprod1 : ∏ _i : Fin m, (1 / qq k) = 1 / nQ m k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nQ_eq, one_div_pow]
  simp only [mixAt_univ, mixAt_single, hprod] at hsplit
  rw [Fintype.sum_prod_type] at hsplit
  refine hsplit.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hlaw : ∀ _i : Fin m, ∑ _a : LampVal k, 1 / qq k = 1 := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold qq
    field_simp
  have hc := sum_prod_coord (fun _ _ => 1 / qq k) hlaw J
    (fun y => dist (H s) (H (Function.update s J y)) ^ 2)
  simp only [hprod1] at hc
  have e1 : ∑ s' : Fin m → LampVal k, 1 / nQ m k * (1 / nQ m k) *
      dist (H s) (H (Function.update s J (s' J))) ^ 2 =
      1 / nQ m k * ∑ s' : Fin m → LampVal k, 1 / nQ m k *
        dist (H s) (H (Function.update s J (s' J))) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  rw [e1, hc]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft (s J))]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.coe_addLeft, update_eq_add_single]

omit [DecidableEq Ω] in
theorem good_avg {D : Matrix Ω Ω ℝ} (κ : (Fin r → Ω) → LampVal k) (u : Fin r → Ω)
    (hu : ∀ z : LampVal k, 1 / qq k ≤
      4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0))
    (φ : LampVal k → ℝ) (hφ : ∀ z, 0 ≤ φ z) :
    ∑ z, 1 / qq k * φ z ≤ 4 * ∑ u', (∏ i, D (u i) (u' i)) * φ (κ u') := by
  calc ∑ z, 1 / qq k * φ z
      ≤ ∑ z, (4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0)) * φ z :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hu z) (hφ z)
    _ = 4 * ∑ u', (∏ i, D (u i) (u' i)) * φ (κ u') := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]
        ring

end Coupling

end

end B0039
