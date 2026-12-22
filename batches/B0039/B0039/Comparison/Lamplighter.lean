module

public import B0039.Comparison.Splitting
public import B0039.Comparison.Kernel
public import B0039.Info.ProdLaw
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace B0039

noncomputable section

abbrev LampVal (k : ℕ) : Type := Fin k → ZMod 2

abbrev LSpace (Ω : Type) (r m k : ℕ) : Type := (Fin r → Ω) × (Fin m → LampVal k)

section Defs

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

def resLaw (π : Ω → ℝ) {r : ℕ} (u : Fin r → Ω) : ℝ := ∏ i, π (u i)

def nQ (m k : ℕ) : ℝ := Fintype.card (Fin m → LampVal k)

def wCell (r : ℕ) : ℝ := (1 - 1 / (r : ℝ)) * (1 / r)

def wLamp (r m : ℕ) : ℝ := (1 / (r : ℝ)) * (1 / m)

def lampKernel (P : Matrix Ω Ω ℝ) {r m k : ℕ} (κ : (Fin r → Ω) → LampVal k) :
    Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ := fun p q =>
  wCell r * ∑ c, ∑ y, P (p.1 c) y * (if q = (Function.update p.1 c y, p.2) then 1 else 0) +
    wLamp r m * ∑ J, (if q = (p.1, p.2 + Pi.single J (κ p.1)) then 1 else 0)

def lNu (π : Ω → ℝ) {r m k : ℕ} (p : LSpace Ω r m k) : ℝ := resLaw π p.1 / nQ m k

def resampleCoupling (π : Ω → ℝ) {r m k : ℕ} (G : Finset (Fin r → Ω))
    (pq : LSpace Ω r m k × LSpace Ω r m k) : ℝ :=
  lNu π pq.1 * if pq.1.1 ∈ G then (if pq.2.1 = pq.1.1 then 1 / nQ m k else 0)
    else (if pq.2 = pq.1 then 1 else 0)

end Defs

section Basic

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

theorem nQ_pos (m k : ℕ) : 0 < nQ m k := Nat.cast_pos.2 Fintype.card_pos

theorem lampKernel_sum (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) (p : LSpace Ω r m k)
    (g : LSpace Ω r m k → ℝ) :
    ∑ q, lampKernel P κ p q * g q =
      wCell r * ∑ c, ∑ y, P (p.1 c) y * g (Function.update p.1 c y, p.2) +
        wLamp r m * ∑ J, g (p.1, p.2 + Pi.single J (κ p.1)) := by
  have h1 : ∀ c y, ∑ q : LSpace Ω r m k,
      P (p.1 c) y * (if q = (Function.update p.1 c y, p.2) then 1 else 0) * g q =
      P (p.1 c) y * g (Function.update p.1 c y, p.2) := by
    intro c y
    simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have h2 : ∀ J, ∑ q : LSpace Ω r m k,
      (if q = (p.1, p.2 + Pi.single J (κ p.1)) then (1 : ℝ) else 0) * g q =
      g (p.1, p.2 + Pi.single J (κ p.1)) := by
    intro J
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp
  have e : ∀ q, lampKernel P κ p q * g q =
      wCell r * ∑ c, ∑ y, P (p.1 c) y * (if q = (Function.update p.1 c y, p.2) then 1 else 0) *
          g q +
        wLamp r m * ∑ J, (if q = (p.1, p.2 + Pi.single J (κ p.1)) then 1 else 0) * g q := by
    intro q
    unfold lampKernel
    rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  congr 2
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => h1 c y
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun J _ => h2 J

omit [Fintype Ω] [DecidableEq Ω] in
theorem resLaw_nonneg {π : Ω → ℝ} (hπ : ∀ x, 0 ≤ π x) (u : Fin r → Ω) : 0 ≤ resLaw π u :=
  Finset.prod_nonneg fun _ _ => hπ _

omit [DecidableEq Ω] in
theorem sum_resLaw {π : Ω → ℝ} (hπ : ∑ x, π x = 1) : ∑ u : Fin r → Ω, resLaw π u = 1 :=
  sum_prod_one (fun _ => π) (fun _ => hπ)

theorem sum_shift (t : Fin m → LampVal k) (g : (Fin m → LampVal k) → ℝ) :
    ∑ s, g (s + t) = ∑ s, g s :=
  Equiv.sum_comp (Equiv.addRight t) g

omit [DecidableEq Ω] in
theorem sum_cell_stat {π : Ω → ℝ} (hπ : ∑ x, π x = 1) {P : Matrix Ω Ω ℝ} (hπP : IsStat π P)
    (c : Fin r) (g : (Fin r → Ω) → ℝ) :
    ∑ u, resLaw π u * ∑ y, P (u c) y * g (Function.update u c y) = ∑ u, resLaw π u * g u := by
  have hs : ∀ y, ∑ x, π x * P x y = π y := hπP
  have h1 := sum_resample π hπ c (fun u => ∑ y, P (u c) y * g (Function.update u c y))
  simp only [Function.update_self, Function.update_idem] at h1
  have h2 := sum_resample π hπ c g
  unfold resLaw
  rw [← h1, ← h2]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, hs]

theorem sum_lin {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (ν : α → ℝ) (a b : ℝ)
    (X : β → α → ℝ) (Y : γ → α → ℝ) :
    ∑ p, ν p * (a * ∑ c, X c p + b * ∑ J, Y J p) =
      a * ∑ c, ∑ p, ν p * X c p + b * ∑ J, ∑ p, ν p * Y J p := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => by ring

theorem weights_sum (hr : 1 ≤ r) (hm : 1 ≤ m) (E : ℝ) :
    wCell r * (r * E) + wLamp r m * (m * E) = E := by
  unfold wCell wLamp
  have hr' : (r : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hm' : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h1 : (1 / (r : ℝ)) * r = 1 := one_div_mul_cancel hr'
  have h2 : (1 / (m : ℝ)) * m = 1 := one_div_mul_cancel hm'
  calc (1 - 1 / (r : ℝ)) * (1 / r) * (r * E) + (1 / (r : ℝ)) * (1 / m) * (m * E)
      = (1 - 1 / (r : ℝ)) * ((1 / r) * r) * E + (1 / (r : ℝ)) * ((1 / m) * m) * E := by ring
    _ = E := by rw [h1, h2]; ring

theorem isStoch_lampKernel {P : Matrix Ω Ω ℝ} (hP : IsStoch P) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (κ : (Fin r → Ω) → LampVal k) : IsStoch (lampKernel P κ (m := m)) := by
  have hr0 : (0 : ℝ) ≤ 1 - 1 / r := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · unfold lampKernel wCell wLamp
    have h1 : 0 ≤ ∑ c, ∑ y, P (p.1 c) y *
        (if q = (Function.update p.1 c y, p.2) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hP.1 _ _) (by split_ifs <;> norm_num)
    have h2 : 0 ≤ ∑ J, (if q = (p.1, p.2 + Pi.single J (κ p.1)) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun J _ => by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ 1 / r := by positivity
    have h4 : (0 : ℝ) ≤ 1 / m := by positivity
    positivity
  · have h := lampKernel_sum P κ p (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    simp only [hP.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have := weights_sum hr hm 1
    simp only [mul_one] at this
    exact this

omit [DecidableEq Ω] in
theorem lNu_mul_cell {π : Ω → ℝ} (hπ : ∑ x, π x = 1) {P : Matrix Ω Ω ℝ} (hπP : IsStat π P)
    (c : Fin r) (g : LSpace Ω r m k → ℝ) :
    ∑ p : LSpace Ω r m k, lNu π p * ∑ y, P (p.1 c) y * g (Function.update p.1 c y, p.2) =
      ∑ p, lNu π p * g p := by
  have e : ∀ p : LSpace Ω r m k, lNu π p * ∑ y, P (p.1 c) y * g (Function.update p.1 c y, p.2) =
      (resLaw π p.1 * ∑ y, P (p.1 c) y * g (Function.update p.1 c y, p.2)) / nQ m k :=
    fun p => by unfold lNu; ring
  have e' : ∀ p : LSpace Ω r m k, lNu π p * g p = (resLaw π p.1 * g p) / nQ m k :=
    fun p => by unfold lNu; ring
  simp only [e, e', ← Finset.sum_div]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => sum_cell_stat hπ hπP c (fun u => g (u, s))

omit [DecidableEq Ω] in
theorem lNu_mul_lamp {π : Ω → ℝ} (κ : (Fin r → Ω) → LampVal k) (J : Fin m)
    (g : LSpace Ω r m k → ℝ) :
    ∑ p : LSpace Ω r m k, lNu π p * g (p.1, p.2 + Pi.single J (κ p.1)) = ∑ p, lNu π p * g p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact sum_shift (Pi.single J (κ u)) (fun s => resLaw π u / nQ m k * g (u, s))

theorem isStat_lampKernel {π : Ω → ℝ} (hπ : ∑ x, π x = 1) {P : Matrix Ω Ω ℝ} (hπP : IsStat π P)
    (hr : 1 ≤ r) (hm : 1 ≤ m) (κ : (Fin r → Ω) → LampVal k) :
    IsStat (lNu π (m := m)) (lampKernel P κ) := by
  have key : ∀ g : LSpace Ω r m k → ℝ,
      ∑ p, lNu π p * ∑ q, lampKernel P κ p q * g q = ∑ p, lNu π p * g p := by
    intro g
    simp only [lampKernel_sum]
    rw [sum_lin, Finset.sum_congr rfl fun c _ => lNu_mul_cell hπ hπP c g,
      Finset.sum_congr rfl fun J _ => lNu_mul_lamp κ J g]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact weights_sum hr hm _
  intro q₀
  have h := key (fun q => if q = q₀ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h
  simpa using h

end Basic

end

end B0039
