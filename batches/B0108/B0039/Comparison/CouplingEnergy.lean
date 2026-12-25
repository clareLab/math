module

public import B0039.Comparison.CouplingSplit
public import B0039.Comparison.Smoothing

@[expose] public section

namespace B0039

noncomputable section

section Main

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

theorem sum3_swap {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem energy_resampleCoupling_le {π : Ω → ℝ} (hπ : IsLaw π) {P D : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hD : IsStoch D) (hDπ : IsStat π D) (hsym : ∀ x y, π x * D x y = π y * D y x) {β : ℝ}
    (hβ1 : 1 ≤ β)
    (hcomp : ∀ (X : HadamardSpace) (f : Ω → X), kEnergy π D f ≤ β * kEnergy π P f)
    (hr : 2 ≤ r) (hm : 1 ≤ m) (κ : (Fin r → Ω) → LampVal k) (G : Finset (Fin r → Ω))
    (hG : ∀ u ∈ G, ∀ z : LampVal k, 1 / qq k ≤
      4 * ∑ u', (∏ i, D (u i) (u' i)) * (if κ u' = z then 1 else 0))
    (X : HadamardSpace) (F : LSpace Ω r m k → X) :
    energy (resampleCoupling π G) F ≤ 60 * m * r * β * kEnergy (lNu π) (lampKernel P κ) F := by
  have hQ := nQ_pos m k
  have hQ' : (0 : ℝ) ≤ 1 / nQ m k := by positivity
  have hW0 : ∀ q : (Fin r → Ω) × (Fin r → Ω), 0 ≤ ∏ i, π (q.1 i) * D (q.1 i) (q.2 i) :=
    fun q => Finset.prod_nonneg fun i _ => mul_nonneg (hπ.1 _) (hD.1 _ _)
  have hA : energy (resampleCoupling π G) F ≤ 4 * ∑ q : (Fin r → Ω) × (Fin r → Ω),
      (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) * ∑ J, ∑ s, 1 / nQ m k *
        dist (F (q.1, s)) (F (q.1, s + Pi.single J (κ q.2))) ^ 2 := by
    rw [energy_resampleCoupling]
    have hstep : ∀ u ∈ G, resLaw π u *
        ∑ s, ∑ s', 1 / nQ m k * (1 / nQ m k) * dist (F (u, s)) (F (u, s')) ^ 2 ≤
        resLaw π u * (4 * ∑ J, ∑ s, 1 / nQ m k * ∑ u', (∏ i, D (u i) (u' i)) *
          dist (F (u, s)) (F (u, s + Pi.single J (κ u'))) ^ 2) := by
      intro u hu
      refine mul_le_mul_of_nonneg_left ?_ (resLaw_nonneg hπ.1 u)
      refine (lamp_split (fun s => F (u, s))).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun J _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have h1 := good_avg κ u (hG u hu)
        (fun z => dist (F (u, s)) (F (u, s + Pi.single J z)) ^ 2) (fun z => sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 hQ'
      linarith
    have hnn : ∀ u : Fin r → Ω, 0 ≤ resLaw π u * (4 * ∑ J, ∑ s, 1 / nQ m k *
        ∑ u', (∏ i, D (u i) (u' i)) * dist (F (u, s)) (F (u, s + Pi.single J (κ u'))) ^ 2) :=
      fun u => mul_nonneg (resLaw_nonneg hπ.1 u) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun s _ => mul_nonneg hQ'
          (Finset.sum_nonneg fun u' _ => mul_nonneg
            (Finset.prod_nonneg fun i _ => hD.1 _ _) (sq_nonneg _))))
    refine (Finset.sum_le_sum hstep).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ G) fun u _ _ => hnn u).trans (le_of_eq ?_))
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [resLaw_D_split, Finset.mul_sum]
    rw [sum3_swap]
    exact Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun J _ =>
      Finset.sum_congr rfl fun s _ => by ring
  have hB : ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
      ∑ J, ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.1, s + Pi.single J (κ q.2))) ^ 2 ≤
      3 * (2 * ((m : ℝ) * ∑ s, 1 / nQ m k * ∑ q : (Fin r → Ω) × (Fin r → Ω),
          (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
        ∑ J, ∑ p : LSpace Ω r m k, lNu π p *
          dist (F p) (F (p.1, p.2 + Pi.single J (κ p.1))) ^ 2) := by
    have htri : ∀ (q : (Fin r → Ω) × (Fin r → Ω)) (J : Fin m) (s : Fin m → LampVal k),
        dist (F (q.1, s)) (F (q.1, s + (Pi.single J (κ q.2) : Fin m → LampVal k))) ^ 2 ≤
        3 * (dist (F (q.1, s)) (F (q.2, s)) ^ 2 +
          dist (F (q.2, s)) (F (q.2, s + (Pi.single J (κ q.2) : Fin m → LampVal k))) ^ 2 +
          dist (F (q.2, s + (Pi.single J (κ q.2) : Fin m → LampVal k)))
            (F (q.1, s + (Pi.single J (κ q.2) : Fin m → LampVal k))) ^ 2) :=
      fun q J s => sq_dist_le_three _ _ _ _
    have e3 : ∀ (q : (Fin r → Ω) × (Fin r → Ω)) (J : Fin m), ∑ s : Fin m → LampVal k,
        1 / nQ m k *
          dist (F (q.2, s + Pi.single J (κ q.2))) (F (q.1, s + Pi.single J (κ q.2))) ^ 2 =
        ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2 := by
      intro q J
      rw [sum_shift (Pi.single J (κ q.2))
        (fun s => 1 / nQ m k * dist (F (q.2, s)) (F (q.1, s)) ^ 2)]
      exact Finset.sum_congr rfl fun s _ => by rw [dist_comm]
    have e1 : ∀ q : (Fin r → Ω) × (Fin r → Ω), ∑ _J : Fin m, ∑ s, 1 / nQ m k *
        dist (F (q.1, s)) (F (q.2, s)) ^ 2 =
        (m : ℝ) * ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2 := by
      intro q
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
        ∑ J, ∑ s, 1 / nQ m k * dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2 =
        ∑ J, ∑ p : LSpace Ω r m k, lNu π p *
          dist (F p) (F (p.1, p.2 + Pi.single J (κ p.1))) ^ 2 := by
      rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_comm]
      have e4 : ∀ u' : Fin r → Ω, ∑ u : Fin r → Ω, (∏ i, π (u i) * D (u i) (u' i)) *
          ∑ J, ∑ s, 1 / nQ m k * dist (F (u', s)) (F (u', s + Pi.single J (κ u'))) ^ 2 =
          resLaw π u' * ∑ J, ∑ s, 1 / nQ m k *
            dist (F (u', s)) (F (u', s + Pi.single J (κ u'))) ^ 2 := by
        intro u'
        rw [← Finset.sum_mul, resLaw_D_marg2 hDπ u']
      rw [Finset.sum_congr rfl fun u' _ => e4 u']
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
      unfold lNu
      dsimp only
      ring
    have e5 : ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
        ((m : ℝ) * ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) =
        (m : ℝ) * ∑ s, 1 / nQ m k * ∑ q : (Fin r → Ω) × (Fin r → Ω),
          (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) * dist (F (q.1, s)) (F (q.2, s)) ^ 2 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => by ring
    have hper : ∀ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
        ∑ J, ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.1, s + Pi.single J (κ q.2))) ^ 2 ≤
        (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
          (3 * (2 * ((m : ℝ) * ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
            ∑ J, ∑ s, 1 / nQ m k *
              dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2)) := by
      intro q
      refine mul_le_mul_of_nonneg_left ?_ (hW0 q)
      have h1 : ∑ J, ∑ s, 1 / nQ m k *
          dist (F (q.1, s)) (F (q.1, s + Pi.single J (κ q.2))) ^ 2 ≤
          ∑ J, ∑ s, (3 * (1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
            3 * (1 / nQ m k * dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2) +
            3 * (1 / nQ m k * dist (F (q.2, s + Pi.single J (κ q.2)))
              (F (q.1, s + Pi.single J (κ q.2))) ^ 2)) := by
        refine Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun s _ => ?_
        have := mul_le_mul_of_nonneg_left (htri q J s) hQ'
        linarith
      refine h1.trans (le_of_eq ?_)
      calc ∑ J, ∑ s : Fin m → LampVal k,
            (3 * (1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
              3 * (1 / nQ m k * dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2) +
              3 * (1 / nQ m k * dist (F (q.2, s + Pi.single J (κ q.2)))
                (F (q.1, s + Pi.single J (κ q.2))) ^ 2))
          = 3 * (∑ J, ∑ s : Fin m → LampVal k, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2 +
              ∑ J, ∑ s : Fin m → LampVal k, 1 / nQ m k *
                dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2 +
              ∑ J, ∑ s : Fin m → LampVal k, 1 / nQ m k * dist (F (q.2, s + Pi.single J (κ q.2)))
                (F (q.1, s + Pi.single J (κ q.2))) ^ 2) := by
            simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
            rfl
        _ = 3 * ((m : ℝ) * ∑ s : Fin m → LampVal k, 1 / nQ m k *
                dist (F (q.1, s)) (F (q.2, s)) ^ 2 +
              ∑ J, ∑ s : Fin m → LampVal k, 1 / nQ m k *
                dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2 +
              (m : ℝ) * ∑ s : Fin m → LampVal k, 1 / nQ m k *
                dist (F (q.1, s)) (F (q.2, s)) ^ 2) := by
            rw [Finset.sum_congr rfl fun J _ => e3 q J, e1 q]
        _ = _ := by ring
    have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hper q
    have e6 : ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
        (3 * (2 * ((m : ℝ) * ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
          ∑ J, ∑ s, 1 / nQ m k * dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2)) =
        3 * (2 * ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
            ((m : ℝ) * ∑ s, 1 / nQ m k * dist (F (q.1, s)) (F (q.2, s)) ^ 2) +
          ∑ q : (Fin r → Ω) × (Fin r → Ω), (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) *
            ∑ J, ∑ s, 1 / nQ m k *
              dist (F (q.2, s)) (F (q.2, s + Pi.single J (κ q.2))) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e6, e2, e5] at hsum
    exact hsum
  have hC : ∑ s, 1 / nQ m k * ∑ q : (Fin r → Ω) × (Fin r → Ω),
      (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) * dist (F (q.1, s)) (F (q.2, s)) ^ 2 ≤
      β * ∑ c, ∑ p : LSpace Ω r m k, lNu π p *
        ∑ y, P (p.1 c) y * dist (F p) (F (Function.update p.1 c y, p.2)) ^ 2 := by
    have h1 : ∀ s, 1 / nQ m k * ∑ q : (Fin r → Ω) × (Fin r → Ω),
        (∏ i, π (q.1 i) * D (q.1 i) (q.2 i)) * dist (F (q.1, s)) (F (q.2, s)) ^ 2 ≤
        1 / nQ m k * (β * ∑ c, ∑ u, resLaw π u *
          ∑ y, P (u c) y * dist (F (u, s)) (F (Function.update u c y, s)) ^ 2) :=
      fun s => mul_le_mul_of_nonneg_left (cell_split hπ hD hsym hcomp X F s) hQ'
    refine (Finset.sum_le_sum fun s _ => h1 s).trans (le_of_eq ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
    unfold lNu
    dsimp only
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [kEnergy_lampKernel]
  set Ec := ∑ c, ∑ p : LSpace Ω r m k, lNu π p *
    ∑ y, P (p.1 c) y * dist (F p) (F (Function.update p.1 c y, p.2)) ^ 2 with hEc
  set El := ∑ J, ∑ p : LSpace Ω r m k, lNu π p *
    dist (F p) (F (p.1, p.2 + Pi.single J (κ p.1))) ^ 2 with hEl
  have hEc0 : 0 ≤ Ec := Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (div_nonneg (resLaw_nonneg hπ.1 _) hQ.le)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hP.1 _ _) (sq_nonneg _))
  have hEl0 : 0 ≤ El := Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun p _ =>
    mul_nonneg (div_nonneg (resLaw_nonneg hπ.1 _) hQ.le) (sq_nonneg _)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrne : (r : ℝ) ≠ 0 := by
    intro h
    rw [h] at hr'
    norm_num at hr'
  have hmne : (m : ℝ) ≠ 0 := by
    intro h
    rw [h] at hm'
    norm_num at hm'
  have hr0 : (0 : ℝ) < r := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hwc : 1 / (2 * (r : ℝ)) ≤ wCell r := by
    unfold wCell
    have h1 : 1 / (r : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr0 (by norm_num)]
      linarith
    have h2 : 1 / (2 * (r : ℝ)) = (1 / 2) * (1 / r) := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwl : wLamp r m = 1 / (r * m) := by
    unfold wLamp
    rw [one_div_mul_one_div]
  have hwl0 : 0 ≤ wLamp r m := by
    rw [hwl]
    positivity
  have hwc0 : 0 ≤ wCell r := le_trans (by positivity) hwc
  have hCm := mul_le_mul_of_nonneg_left hC (by positivity : (0 : ℝ) ≤ m)
  have hfin : energy (resampleCoupling π G) F ≤ 12 * (2 * (m * (β * Ec)) + El) := by
    have := hA.trans (mul_le_mul_of_nonneg_left hB (by norm_num))
    linarith
  have hβ0 : (0 : ℝ) ≤ β := by linarith
  have k1 : Ec ≤ 2 * r * (wCell r * Ec + wLamp r m * El) := by
    have h1 : 0 ≤ wLamp r m * El := mul_nonneg hwl0 hEl0
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwc hEc0)
      (by positivity : (0 : ℝ) ≤ 2 * r)
    have h3 : 2 * (r : ℝ) * (1 / (2 * r) * Ec) = Ec := by
      rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hrne), one_mul]
    nlinarith
  have k2 : El ≤ r * m * (wCell r * Ec + wLamp r m * El) := by
    have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ r * m) (mul_nonneg hwc0 hEc0)
    have h3 : (r : ℝ) * m * (wLamp r m * El) = El := by
      rw [hwl, ← mul_assoc, mul_one_div_cancel (mul_ne_zero hrne hmne), one_mul]
    nlinarith
  have k3 : m * (β * Ec) ≤ m * (β * (2 * r * (wCell r * Ec + wLamp r m * El))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k1 hβ0) hm0.le
  have hk0 : 0 ≤ wCell r * Ec + wLamp r m * El :=
    add_nonneg (mul_nonneg hwc0 hEc0) (mul_nonneg hwl0 hEl0)
  have k4 : (r : ℝ) * m * (wCell r * Ec + wLamp r m * El) ≤
      r * m * β * (wCell r * Ec + wLamp r m * El) := by
    have h1 : (r : ℝ) * m * 1 ≤ r * m * β := mul_le_mul_of_nonneg_left hβ1 (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hk0
    linarith
  nlinarith

end Main

end

end B0039
