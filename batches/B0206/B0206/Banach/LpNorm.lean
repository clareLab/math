module

public import B0206.Defs.Couple
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

namespace B0206.Banach

open Finset Matrix

theorem lpNormFin_nonneg (r : ℝ) {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ lpNormFin r x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) r) _

theorem lpNormFin_zero {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι] :
    lpNormFin r (0 : ι → ℝ) = 0 := by
  unfold lpNormFin
  simp only [Pi.zero_apply, abs_zero, Real.zero_rpow hr.ne', Finset.sum_const_zero]
  exact Real.zero_rpow (one_div_pos.2 hr).ne'

theorem lpNormFin_rpow {r : ℝ} (hr : 0 < r) {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    lpNormFin r x ^ r = ∑ i, |x i| ^ r := by
  unfold lpNormFin
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) r),
    one_div_mul_cancel hr.ne', Real.rpow_one]

theorem lpNormFin_of_nonneg {r : ℝ} {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lpNormFin r x = (∑ i, x i ^ r) ^ (1 / r) := by
  unfold lpNormFin
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hx i)]

theorem rpow_sum_rpow_le {s : ℝ} (hs : 0 < s) {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    (∑ i, f i ^ s) ^ (1 / s) ≤ (∑ i, g i ^ s) ^ (1 / s) :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) s)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (hf i) (hfg i) hs.le) (one_div_pos.2 hs).le

theorem rpow_sum_rpow_eq_zero {s : ℝ} (hs : 0 < s) {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i = 0) : (∑ i, f i ^ s) ^ (1 / s) = 0 := by
  have h : ∀ i, f i ^ s = 0 := fun i => by rw [hf i, Real.zero_rpow hs.ne']
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const_zero,
    Real.zero_rpow (one_div_pos.2 hs).ne']

theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) : (∑ i, f i ^ 2) ^ (1 / 2 : ℝ) ≤ (∑ i, g i ^ 2) ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => sq_nonneg (f i))
    (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hf i) (hfg i) 2) (by norm_num)

theorem sqrt_sum_sq_eq_zero {ι : Type*} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, f i = 0) :
    (∑ i, f i ^ 2) ^ (1 / 2 : ℝ) = 0 := by
  simp [hf]

theorem lpNormFin_le_of_abs_le {r : ℝ} (hr : 0 ≤ r) {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (h : ∀ i, |x i| ≤ |y i|) : lpNormFin r x ≤ lpNormFin r y := by
  unfold lpNormFin
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) r)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hr) (one_div_nonneg.2 hr)

theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) {t : ℝ}
    (ht : 1 ≤ t) : ∑ i ∈ s, y i ^ t ≤ (∑ i ∈ s, y i) ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : t ≠ 0)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc y a ^ t + ∑ i ∈ s, y i ^ t ≤ y a ^ t + (∑ i ∈ s, y i) ^ t := by gcongr
      _ ≤ (y a + ∑ i ∈ s, y i) ^ t :=
        Real.add_rpow_le_rpow_add (hy a) (Finset.sum_nonneg fun i _ => hy i) ht

theorem lpNormFin_le_of_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {ι : Type*} [Fintype ι]
    (x : ι → ℝ) : lpNormFin q x ≤ lpNormFin p x := by
  have hq : 0 < q := hp.trans_le hpq
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  unfold lpNormFin
  have hS : 0 ≤ ∑ i, |x i| ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have key : ∑ i, |x i| ^ q ≤ (∑ i, |x i| ^ p) ^ (q / p) := by
    have h1 : ∀ i, |x i| ^ q = (|x i| ^ p) ^ (q / p) := fun i => by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    simp_rw [h1]
    exact sum_rpow_le_rpow_sum _ _ (fun i => Real.rpow_nonneg (abs_nonneg _) _)
      ((one_le_div hp).2 hpq)
  calc (∑ i, |x i| ^ q) ^ (1 / q) ≤ ((∑ i, |x i| ^ p) ^ (q / p)) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) key
          (one_div_pos.2 hq).le
    _ = (∑ i, |x i| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hS]
        congr 1
        field_simp

theorem conj_holderConjugate {p : ℝ} (hp : 1 < p) : p.HolderConjugate (conj p) :=
  Real.HolderConjugate.conjExponent hp

theorem one_lt_conj {p : ℝ} (hp : 1 < p) : 1 < conj p :=
  (one_lt_div (by linarith)).2 (by linarith)

theorem conj_conj {p : ℝ} (hp : 1 < p) : conj (conj p) = p := by
  have h1 : p - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
  unfold conj
  rw [div_sub_one h1, sub_sub_cancel]
  field_simp

theorem sum_mul_le {p : ℝ} (hp : 1 < p) {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∑ i, a i * b i ≤ lpNormFin p a * lpNormFin (conj p) b :=
  Real.inner_le_Lp_mul_Lq Finset.univ a b (conj_holderConjugate hp)

theorem exists_dual_lpNormFin {p : ℝ} (hp : 1 < p) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∃ b : ι → ℝ, lpNormFin (conj p) b ≤ 1 ∧ ∑ i, a i * b i = lpNormFin p a := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < conj p := one_lt_conj hp
  have hq0 : 0 < conj p := by linarith
  set S := lpNormFin p a with hSdef
  have hS0 : 0 ≤ S := lpNormFin_nonneg p a
  rcases hS0.eq_or_lt with hS | hS
  · refine ⟨0, ?_, ?_⟩
    · rw [lpNormFin_zero hq0]
      exact zero_le_one
    · simp [← hS]
  have hSp : S ^ p = ∑ i, |a i| ^ p := lpNormFin_rpow hp0 a
  let σ : ι → ℝ := fun i => if 0 ≤ a i then 1 else -1
  have hσa : ∀ i, a i * σ i = |a i| := fun i => by
    by_cases h : 0 ≤ a i
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (not_le.1 h)]
  have hσ : ∀ i, |σ i| = 1 := fun i => by
    by_cases h : 0 ≤ a i <;> simp [σ, h]
  have hpq : (p - 1) * conj p = p := by
    have h1 : p - 1 ≠ 0 := (by linarith : (0 : ℝ) < p - 1).ne'
    unfold conj
    field_simp
  have hSpos : 0 < S ^ (p - 1) := Real.rpow_pos_of_pos hS _
  refine ⟨fun i => σ i * |a i| ^ (p - 1) / S ^ (p - 1), ?_, ?_⟩
  · have hb : ∀ i, |σ i * |a i| ^ (p - 1) / S ^ (p - 1)| ^ conj p = |a i| ^ p / S ^ p := by
      intro i
      rw [abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos hSpos, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hSpos.le,
        ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hS.le, hpq]
    unfold lpNormFin
    rw [Finset.sum_congr rfl fun i _ => hb i, ← Finset.sum_div, ← hSp,
      div_self (Real.rpow_pos_of_pos hS p).ne', Real.one_rpow]
  · have hab : ∀ i, a i * (σ i * |a i| ^ (p - 1) / S ^ (p - 1)) = |a i| ^ p / S ^ (p - 1) := by
      intro i
      have : a i * (σ i * |a i| ^ (p - 1) / S ^ (p - 1)) =
          (a i * σ i) * |a i| ^ (p - 1) / S ^ (p - 1) := by ring
      rw [this, hσa]
      congr 1
      rw [mul_comm, ← Real.rpow_add_one' (abs_nonneg _) (by intro h; linarith), sub_add_cancel]
    rw [Finset.sum_congr rfl fun i _ => hab i, ← Finset.sum_div, ← hSp,
      ← Real.rpow_sub hS, sub_sub_cancel, Real.rpow_one]

theorem MatrixNormLE.nonneg {r s : ℝ} (hr : 0 < r) {m n : ℕ} {T : Matrix (Fin n) (Fin m) ℝ}
    {c : ℝ} (h : MatrixNormLE r s T c) (hm : 0 < m) : 0 ≤ c := by
  have h1 := h (Pi.single ⟨0, hm⟩ 1)
  have hone : lpNormFin r (Pi.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) = 1 := by
    unfold lpNormFin
    rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
    · simp
    · intro b _ hb
      simp [hb, Real.zero_rpow hr.ne']
    · simp
  rw [hone, mul_one] at h1
  exact (lpNormFin_nonneg _ _).trans h1

theorem MatrixNormLE.transpose {r s : ℝ} (hr : 1 < r) (hs : 1 < s) {m n : ℕ}
    {T : Matrix (Fin n) (Fin m) ℝ} {c : ℝ} (h : MatrixNormLE r s T c) (hc : 0 ≤ c) :
    MatrixNormLE (conj s) (conj r) Tᵀ c := by
  intro β
  obtain ⟨γ, hγ, hγeq⟩ := exists_dual_lpNormFin (one_lt_conj hr) (Tᵀ *ᵥ β)
  rw [conj_conj hr] at hγ
  rw [← hγeq]
  have h1 : ∑ i, (Tᵀ *ᵥ β) i * γ i = ∑ i, β i * (T *ᵥ γ) i := by
    have := Matrix.dotProduct_mulVec β T γ
    rw [Matrix.mulVec_transpose]
    simpa [dotProduct] using this.symm
  rw [h1]
  have h2 := sum_mul_le (one_lt_conj hs) β (T *ᵥ γ)
  rw [conj_conj hs] at h2
  calc ∑ i, β i * (T *ᵥ γ) i ≤ lpNormFin (conj s) β * lpNormFin s (T *ᵥ γ) := h2
    _ ≤ lpNormFin (conj s) β * (c * lpNormFin r γ) :=
        mul_le_mul_of_nonneg_left (h γ) (lpNormFin_nonneg _ _)
    _ ≤ lpNormFin (conj s) β * (c * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ hc) (lpNormFin_nonneg _ _)
    _ = c * lpNormFin (conj s) β := by ring

end B0206.Banach
