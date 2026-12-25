module

public import B0039.Comparison.Realization
public import B0039.Info.EntropyMix

@[expose] public section

namespace B0039

open Real

noncomputable section

section Prod

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r : ℕ}

def prodK (P : Matrix Ω Ω ℝ) (γ : Fin r → ℕ) : Matrix (Fin r → Ω) (Fin r → Ω) ℝ :=
  fun u u' => ∏ i, (P ^ γ i) (u i) (u' i)

theorem prodK_mul (P : Matrix Ω Ω ℝ) (γ γ' : Fin r → ℕ) :
    prodK P γ * prodK P γ' = prodK P (γ + γ') := by
  ext u u''
  rw [Matrix.mul_apply]
  unfold prodK
  simp only [Pi.add_apply, pow_add, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u' _ => Finset.prod_mul_distrib.symm

theorem prodK_zero (P : Matrix Ω Ω ℝ) : prodK P (0 : Fin r → ℕ) = 1 := by
  ext u u'
  unfold prodK
  simp only [Pi.zero_apply, pow_zero, Matrix.one_apply]
  by_cases h : u = u'
  · subst h
    simp
  · have hne : ∃ i, u i ≠ u' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := hne
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem isStoch_prodK {P : Matrix Ω Ω ℝ} (hP : IsStoch P) (γ : Fin r → ℕ) :
    IsStoch (prodK P γ) :=
  ⟨fun _u _u' => Finset.prod_nonneg fun i _ => (isStoch_pow hP (γ i)).1 _ _, fun u =>
    sum_prod_one (fun i => (P ^ γ i) (u i)) (fun i => (isStoch_pow hP (γ i)).2 (u i))⟩

theorem resLaw_prodK {ν : Ω → ℝ} {P : Matrix Ω Ω ℝ} (hP : IsStat ν P) (γ : Fin r → ℕ)
    (u' : Fin r → Ω) : ∑ u, resLaw ν u * prodK P γ u u' = resLaw ν u' := by
  unfold resLaw prodK
  calc ∑ u : Fin r → Ω, (∏ i, ν (u i)) * ∏ i, (P ^ γ i) (u i) (u' i)
      = ∑ u : Fin r → Ω, ∏ i, (ν (u i) * (P ^ γ i) (u i) (u' i)) :=
        Finset.sum_congr rfl fun u _ => Finset.prod_mul_distrib.symm
    _ = ∏ i, ∑ y, ν y * (P ^ γ i) y (u' i) :=
        (Fintype.prod_sum (fun i y => ν y * (P ^ γ i) y (u' i))).symm
    _ = ∏ i, ν (u' i) := Finset.prod_congr rfl fun i _ => isStat_pow hP (γ i) (u' i)

theorem entropy_prodK_row {P : Matrix Ω Ω ℝ} (hP : IsStoch P) (γ : Fin r → ℕ)
    (u : Fin r → Ω) : entropy (prodK P γ u) = ∑ i, entropy ((P ^ γ i) (u i)) :=
  entropy_prodLaw (p := fun i => (P ^ γ i) (u i)) (fun i => (isStoch_pow hP (γ i)).2 (u i))

theorem prodK_single (P : Matrix Ω Ω ℝ) (c : Fin r) (u u' : Fin r → Ω) :
    prodK P (Pi.single c 1) u u' =
      P (u c) (u' c) * if u' = Function.update u c (u' c) then 1 else 0 := by
  unfold prodK
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
  simp only [Pi.single_eq_same, pow_one]
  congr 1
  have e : ∀ i ∈ Finset.univ.erase c, (P ^ (Pi.single c 1 : Fin r → ℕ) i) (u i) (u' i) =
      if u i = u' i then 1 else 0 := by
    intro i hi
    rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), pow_zero, Matrix.one_apply]
  rw [Finset.prod_congr rfl e]
  by_cases h : u' = Function.update u c (u' c)
  · rw [ite_eq_left h]
    refine Finset.prod_eq_one fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    have h2 : u' i = u i := by rw [h, Function.update_of_ne hi']
    rw [ite_eq_left h2.symm]
  · rw [ite_eq_right h]
    have h3 : ∃ i, i ≠ c ∧ u i ≠ u' i := by
      by_contra hc
      push Not at hc
      apply h
      funext i
      by_cases hic : i = c
      · subst hic
        rw [Function.update_self]
      · rw [Function.update_of_ne hic, hc i hic]
    obtain ⟨i, hic, hi⟩ := h3
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hic, Finset.mem_univ i⟩) (ite_eq_right hi)

theorem entropy_one_row (x : Ω) : entropy ((1 : Matrix Ω Ω ℝ) x) = 0 := by
  unfold entropy
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp

omit [DecidableEq Ω] in
theorem kEnt_nonneg {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) {K : Matrix Ω Ω ℝ} (hK : IsStoch K) :
    0 ≤ kEnt ν K :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hν x)
    (entropy_nonneg_of_law ⟨fun y => hK.1 x y, hK.2 x⟩)

theorem kEnt_pow_le {ν : Ω → ℝ} (hν : ∀ x, 0 ≤ ν x) {P : Matrix Ω Ω ℝ} (hP : IsStoch P)
    (hPν : IsStat ν P) (n : ℕ) : kEnt ν (P ^ n) ≤ n * kEnt ν P := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    unfold kEnt
    exact le_of_eq (Finset.sum_eq_zero fun x _ => by rw [entropy_one_row, mul_zero])
  | succ n ih =>
    have h1 : ∀ x, entropy ((P ^ (n + 1)) x) ≤
        entropy ((P ^ n) x) + ∑ y, (P ^ n) x y * entropy (P y) := by
      intro x
      have hrow : (P ^ (n + 1)) x = fun b => ∑ y, (P ^ n) x y * P y b := by
        funext b
        rw [pow_succ, Matrix.mul_apply]
      rw [hrow]
      exact entropy_vecMul_le ⟨fun y => (isStoch_pow hP n).1 x y, (isStoch_pow hP n).2 x⟩
        fun y => ⟨fun b => hP.1 y b, hP.2 y⟩
    unfold kEnt at ih ⊢
    calc ∑ x, ν x * entropy ((P ^ (n + 1)) x)
        ≤ ∑ x, ν x * (entropy ((P ^ n) x) + ∑ y, (P ^ n) x y * entropy (P y)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h1 x) (hν x)
      _ = ∑ x, ν x * entropy ((P ^ n) x) + ∑ y, ν y * entropy (P y) := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← isStat_pow hPν n y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ n * ∑ x, ν x * entropy (P x) + ∑ y, ν y * entropy (P y) := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * ∑ x, ν x * entropy (P x) := by push_cast; ring

end Prod

section VM

variable {α : Type*} [Fintype α]

def vm (x : α → ℝ) (M : Matrix α α ℝ) : α → ℝ := fun q => ∑ p, x p * M p q

theorem vm_mul (x : α → ℝ) (M N : Matrix α α ℝ) : vm (vm x M) N = vm x (M * N) := by
  funext q
  unfold vm
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => by ring

theorem vm_add (x : α → ℝ) (M N : Matrix α α ℝ) (q : α) :
    vm x (M + N) q = vm x M q + vm x N q := by
  unfold vm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.add_apply, mul_add]

theorem vm_smul (x : α → ℝ) (c : ℝ) (M : Matrix α α ℝ) (q : α) :
    vm x (c • M) q = c * vm x M q := by
  unfold vm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring

theorem vm_sum {ι : Type*} (x : α → ℝ) (S : Finset ι) (M : ι → Matrix α α ℝ) (q : α) :
    vm x (∑ i ∈ S, M i) q = ∑ i ∈ S, vm x (M i) q := by
  unfold vm
  simp only [Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem vm_one [DecidableEq α] (x : α → ℝ) : vm x 1 = x := by
  funext q
  unfold vm
  simp [Matrix.one_apply]

theorem isLaw_vm {x : α → ℝ} (hx : IsLaw x) {M : Matrix α α ℝ} (hM : IsStoch M) :
    IsLaw (vm x M) := by
  refine ⟨fun q => Finset.sum_nonneg fun p _ => mul_nonneg (hx.1 p) (hM.1 p q), ?_⟩
  unfold vm
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hM.2, mul_one]
  exact hx.2

end VM

section Ops

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {r m k : ℕ}

def cellOp (P : Matrix Ω Ω ℝ) (γ : Fin r → ℕ) : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ :=
  fun p q => prodK P γ p.1 q.1 * if q.2 = p.2 then 1 else 0

def lampOp (κ : (Fin r → Ω) → LampVal k) (J : Fin m) :
    Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ :=
  fun p q => if q = (p.1, p.2 + Pi.single J (κ p.1)) then 1 else 0

theorem cellOp_mul (P : Matrix Ω Ω ℝ) (γ γ' : Fin r → ℕ) :
    cellOp (m := m) (k := k) P γ * cellOp P γ' = cellOp P (γ + γ') := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  unfold cellOp
  rw [← prodK_mul, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single p.2]
  · show (prodK P γ p.1 u' * (if p.2 = p.2 then (1 : ℝ) else 0)) *
        (prodK P γ' u' q.1 * (if q.2 = p.2 then 1 else 0)) = _
    rw [ite_eq_left rfl]
    ring
  · intro s' _ hs'
    simp [hs']
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem cellOp_zero (P : Matrix Ω Ω ℝ) :
    cellOp (m := m) (k := k) P (0 : Fin r → ℕ) = 1 := by
  ext p q
  unfold cellOp
  rw [prodK_zero, Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : p.1 = q.1
  · by_cases h2 : q.2 = p.2
    · have : p = q := Prod.ext h1 h2.symm
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left this, one_mul]
    · have : p ≠ q := fun h => h2 (by rw [h])
      rw [ite_eq_right h2, ite_eq_right this, mul_zero]
  · have : p ≠ q := fun h => h1 (by rw [h])
    rw [ite_eq_right h1, ite_eq_right this, zero_mul]

theorem isStoch_cellOp {P : Matrix Ω Ω ℝ} (hP : IsStoch P) (γ : Fin r → ℕ) :
    IsStoch (cellOp (m := m) (k := k) P γ) := by
  refine ⟨fun p q => mul_nonneg ((isStoch_prodK hP γ).1 _ _) (by split_ifs <;> norm_num),
    fun p => ?_⟩
  unfold cellOp
  rw [Fintype.sum_prod_type]
  have e : ∀ u' : Fin r → Ω, ∑ s' : Fin m → LampVal k,
      prodK P γ p.1 u' * (if s' = p.2 then 1 else 0) = prodK P γ p.1 u' := by
    intro u'
    simp
  rw [Finset.sum_congr rfl fun u' _ => e u']
  exact (isStoch_prodK hP γ).2 p.1

theorem isStoch_lampOp (κ : (Fin r → Ω) → LampVal k) (J : Fin m) :
    IsStoch (lampOp (m := m) κ J) := by
  refine ⟨fun p q => by unfold lampOp; split_ifs <;> norm_num, fun p => ?_⟩
  unfold lampOp
  simp

theorem cell_move (P : Matrix Ω Ω ℝ) (c : Fin r) (u : Fin r → Ω) (s : Fin m → LampVal k)
    (q : LSpace Ω r m k) :
    ∑ y, P (u c) y * (if q = (Function.update u c y, s) then 1 else 0) =
      cellOp P (Pi.single c 1) (u, s) q := by
  unfold cellOp
  rw [prodK_single, Finset.sum_eq_single (q.1 c)]
  · by_cases h1 : q.1 = Function.update u c (q.1 c)
    · by_cases h2 : q.2 = s
      · have : q = (Function.update u c (q.1 c), s) := Prod.ext h1 h2
        rw [ite_eq_left this, ite_eq_left h1, ite_eq_left h2]
        ring
      · have : q ≠ (Function.update u c (q.1 c), s) := fun h => h2 (by rw [h])
        rw [ite_eq_right this, ite_eq_right h2]
        ring
    · have : q ≠ (Function.update u c (q.1 c), s) := fun h => h1 (by rw [h]; simp)
      rw [ite_eq_right this, ite_eq_right h1]
      ring
  · intro y _ hy
    have : q ≠ (Function.update u c y, s) := fun h => hy (by rw [h]; simp)
    rw [ite_eq_right this, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lampKernel_eq (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) :
    lampKernel P κ = wCell r • ∑ c, cellOp (m := m) P (Pi.single c 1) +
      wLamp r m • ∑ J, lampOp κ J := by
  ext p q
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sum_apply,
    smul_eq_mul, smul_eq_mul]
  unfold lampKernel lampOp
  congr 2
  exact Finset.sum_congr rfl fun c _ => cell_move P c p.1 p.2 q

def thetaL (r : ℕ) : ℝ := 1 / (2 * (r : ℝ))

def resW (r : ℕ) : Option (Fin r) → ℝ
  | none => 1 / 2 / (1 - thetaL r)
  | some _ => wCell r / 2 / (1 - thetaL r)

def dOpt : Option (Fin r) → (Fin r → ℕ)
  | none => 0
  | some c => Pi.single c 1

def resK (P : Matrix Ω Ω ℝ) : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ :=
  ∑ x : Option (Fin r), resW r x • cellOp P (dOpt x)

def lampK (κ : (Fin r → Ω) → LampVal k) : Matrix (LSpace Ω r m k) (LSpace Ω r m k) ℝ :=
  ∑ J : Fin m, (1 / (m : ℝ)) • lampOp κ J

theorem thetaL_le (hr : 1 ≤ r) : thetaL r ≤ 1 / 2 := by
  unfold thetaL
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem thetaL_pos (hr : 1 ≤ r) : 0 < thetaL r := by
  unfold thetaL
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos one_pos (by linarith)

theorem wCell_nonneg (hr : 1 ≤ r) : 0 ≤ wCell r := by
  unfold wCell
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 / (r : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact this
  exact mul_nonneg (by linarith) (by positivity)

theorem resW_nonneg (hr : 1 ≤ r) (x : Option (Fin r)) : 0 ≤ resW r x := by
  have h := thetaL_le hr
  have h1 : 0 < 1 - thetaL r := by linarith
  cases x with
  | none => exact div_nonneg (by norm_num) h1.le
  | some _ => exact div_nonneg (div_nonneg (wCell_nonneg hr) (by norm_num)) h1.le

theorem sum_resW (hr : 1 ≤ r) : ∑ x : Option (Fin r), resW r x = 1 := by
  rw [Fintype.sum_option]
  have h := thetaL_le hr
  have h1 : (1 : ℝ) - thetaL r ≠ 0 := by linarith
  have hr' : (r : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  simp only [resW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e : 1 / 2 / (1 - thetaL r) + (r : ℝ) * (wCell r / 2 / (1 - thetaL r)) =
      (1 / 2 + r * (wCell r / 2)) / (1 - thetaL r) := by ring
  rw [e, div_eq_one_iff_eq h1]
  unfold wCell thetaL
  field_simp
  ring

theorem lazy_eq (P : Matrix Ω Ω ℝ) (κ : (Fin r → Ω) → LampVal k) (hr : 1 ≤ r) :
    lazyK (lampKernel P κ) =
      (1 - thetaL r) • resK (m := m) P + thetaL r • lampK κ := by
  have h := thetaL_le hr
  have h1 : (1 : ℝ) - thetaL r ≠ 0 := by linarith
  ext p q
  rw [lazyK_apply, lampKernel_eq]
  unfold resK lampK
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Fintype.sum_option, resW, dOpt, cellOp_zero, Matrix.one_apply]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  generalize hS1 : ∑ c, cellOp (m := m) (k := k) P (Pi.single c 1) p q = S1
  generalize hS2 : ∑ J, lampOp (m := m) κ J p q = S2
  generalize hI : (if p = q then (1 : ℝ) else 0) = I
  have e1 : (1 - thetaL r) * (1 / 2 / (1 - thetaL r)) = 1 / 2 := by field_simp
  have e2 : (1 - thetaL r) * (wCell r / 2 / (1 - thetaL r)) = wCell r / 2 := by field_simp
  have e3 : thetaL r * (1 / (m : ℝ)) = wLamp r m / 2 := by
    unfold thetaL wLamp
    ring
  linear_combination (-I) * e1 + (-S1) * e2 + (-S2) * e3

theorem isStoch_resK {P : Matrix Ω Ω ℝ} (hP : IsStoch P) (hr : 1 ≤ r) :
    IsStoch (resK (r := r) (m := m) (k := k) P) := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · unfold resK
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun x _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (resW_nonneg hr x) ((isStoch_cellOp hP _).1 p q)
  · have hc : ∀ x : Option (Fin r), ∑ q, cellOp (m := m) (k := k) P (dOpt x) p q = 1 :=
      fun x => (isStoch_cellOp hP _).2 p
    unfold resK
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, mul_one]
    exact sum_resW hr

theorem isStoch_lampK (κ : (Fin r → Ω) → LampVal k) (hm : 1 ≤ m) :
    IsStoch (lampK (m := m) κ) := by
  have hm' : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · unfold lampK
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun J _ => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) ((isStoch_lampOp κ J).1 p q)
  · have hc : ∀ J : Fin m, ∑ q, lampOp (m := m) κ J p q = 1 :=
      fun J => (isStoch_lampOp κ J).2 p
    unfold lampK
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hc, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem pow_expand {α : Type*} [Fintype α] [DecidableEq α] (L R Λ : Matrix α α ℝ) (a b : ℝ)
    (hL : L = a • R + b • Λ) (n : ℕ) :
    L ^ n = a ^ n • R ^ n +
      ∑ t ∈ Finset.range n, (b * a ^ (n - 1 - t)) • (L ^ t * Λ * R ^ (n - 1 - t)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : L ^ (n + 1) = L ^ n * (a • R + b • Λ) := by rw [pow_succ, ← hL]
    have hR : L ^ n * R = a ^ n • R ^ (n + 1) + ∑ t ∈ Finset.range n,
        (b * a ^ (n - 1 - t)) • (L ^ t * Λ * R ^ (n - 1 - t) * R) := by
      rw [ih, add_mul, Finset.sum_mul, smul_mul_assoc, ← pow_succ]
      congr 1
      exact Finset.sum_congr rfl fun t _ => smul_mul_assoc _ _ _
    rw [hstep, mul_add, mul_smul_comm, mul_smul_comm, hR, Finset.sum_range_succ, smul_add,
      Finset.smul_sum]
    have e1 : a • (a ^ n • R ^ (n + 1)) = a ^ (n + 1) • R ^ (n + 1) := by
      rw [smul_smul, ← pow_succ']
    have e2 : ∀ t ∈ Finset.range n,
        a • ((b * a ^ (n - 1 - t)) • (L ^ t * Λ * R ^ (n - 1 - t) * R)) =
          (b * a ^ (n + 1 - 1 - t)) • (L ^ t * Λ * R ^ (n + 1 - 1 - t)) := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      have hx : n + 1 - 1 - t = n - 1 - t + 1 := by omega
      rw [hx, smul_smul, pow_succ, pow_succ, mul_assoc (L ^ t * Λ)]
      congr 1
      ring
    rw [e1, Finset.sum_congr rfl e2]
    have e3 : n + 1 - 1 - n = 0 := by omega
    rw [e3, pow_zero, pow_zero, mul_one, mul_one]
    abel

end Ops

end

end B0039
