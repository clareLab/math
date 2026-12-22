module

public import B0041.Lattice.Chain
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

namespace B0041

open Finset

variable {d : ℕ}

theorem abs_sub_le_add (a b : ℚ) : |a - b| ≤ |a| + |b| := by
  have := abs_add_le a (-b)
  rwa [← sub_eq_add_neg, abs_neg] at this

theorem sum_range_pow_two (n : ℕ) : ∑ k ∈ range n, (2 : ℚ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    ring

def spanBelow (v : ℕ → Fin d → ℤ) (i : ℕ) : Submodule ℚ (Fin d → ℚ) :=
  Submodule.span ℚ ((fun k => toQ (v k)) '' Set.Iio i)

section Span

variable (v : ℕ → Fin d → ℤ)

theorem spanBelow_mono {i j : ℕ} (h : i ≤ j) : spanBelow v i ≤ spanBelow v j :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem toQ_mem_spanBelow {k i : ℕ} (h : k < i) : toQ (v k) ∈ spanBelow v i :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem spanBelow_succ (i : ℕ) :
    spanBelow v (i + 1) = spanBelow v i ⊔ Submodule.span ℚ {toQ (v i)} := by
  have : Set.Iio (i + 1) = insert i (Set.Iio i) := by
    ext k
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  unfold spanBelow
  rw [this, Set.image_insert_eq, Submodule.span_insert, sup_comm]

end Span

theorem spanBelow_cv (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) :
    spanBelow (cv Λ) i = chainSpan Λ i := by
  induction i with
  | zero =>
    have : Set.Iio (0 : ℕ) = ∅ := by
      ext k
      simp
    unfold spanBelow
    rw [this, Set.image_empty, Submodule.span_empty, chainSpan_zero]
  | succ i ih => rw [spanBelow_succ, ih, chainSpan_succ]

variable [NeZero d]

noncomputable def piv (y : Fin d → ℚ) : Fin d := Classical.epsilon fun k => ∀ k', |y k'| ≤ |y k|

theorem abs_le_piv (y : Fin d → ℚ) (k' : Fin d) : |y k'| ≤ |y (piv y)| := by
  have : ∃ k, ∀ k', |y k'| ≤ |y k| := by
    obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun k => |y k|) Finset.univ_nonempty
    exact ⟨k, fun k' => hk k' (Finset.mem_univ _)⟩
  exact Classical.epsilon_spec this k'

theorem piv_ne_zero {y : Fin d → ℚ} (hy : y ≠ 0) : y (piv y) ≠ 0 := by
  intro h0
  apply hy
  funext k
  have := abs_le_piv y k
  rw [h0, abs_zero] at this
  exact abs_nonpos_iff.1 this

noncomputable def elimMap (v : ℕ → Fin d → ℤ) : ℕ → (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)
  | 0 => LinearMap.id
  | i + 1 =>
    elimMap v i - (LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ)
      (piv (elimMap v i (toQ (v i)))) ∘ₗ elimMap v i).smulRight
      ((elimMap v i (toQ (v i)) (piv (elimMap v i (toQ (v i)))))⁻¹ • elimMap v i (toQ (v i)))

noncomputable def yv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d → ℚ := elimMap v i (toQ (v i))

noncomputable def pv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d := piv (yv v i)

noncomputable def gv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d → ℚ := (yv v i (pv v i))⁻¹ • yv v i

noncomputable def lam (v : ℕ → Fin d → ℤ) (i : ℕ) : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ) (pv v i) ∘ₗ elimMap v i

def Good (v : ℕ → Fin d → ℤ) (i : ℕ) : Prop := ∀ m < i, yv v m ≠ 0

variable (v : ℕ → Fin d → ℤ)

theorem Good.mono {i j : ℕ} (h : Good v j) (hij : i ≤ j) : Good v i := fun m hm => h m (by omega)

@[simp] theorem elimMap_zero (z : Fin d → ℚ) : elimMap v 0 z = z := rfl

theorem elimMap_succ (i : ℕ) (z : Fin d → ℚ) :
    elimMap v (i + 1) z = elimMap v i z - lam v i z • gv v i := rfl

theorem lam_apply (i : ℕ) (z : Fin d → ℚ) : lam v i z = elimMap v i z (pv v i) := rfl

theorem lam_v (j : ℕ) : lam v j (toQ (v j)) = yv v j (pv v j) := rfl

theorem gv_piv {i : ℕ} (hy : yv v i ≠ 0) : gv v i (pv v i) = 1 := by
  simp only [gv, Pi.smul_apply, smul_eq_mul]
  exact inv_mul_cancel₀ (piv_ne_zero hy)

theorem abs_gv_le {i : ℕ} (hy : yv v i ≠ 0) (t : Fin d) : |gv v i t| ≤ 1 := by
  simp only [gv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  have h1 := abs_le_piv (yv v i) t
  have h2 : 0 < |yv v i (pv v i)| := abs_pos.2 (piv_ne_zero hy)
  calc |yv v i (pv v i)|⁻¹ * |yv v i t| ≤ |yv v i (pv v i)|⁻¹ * |yv v i (pv v i)| :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (abs_nonneg _))
    _ = 1 := inv_mul_cancel₀ h2.ne'

theorem elimMap_piv : ∀ i, Good v i → ∀ j < i, ∀ z, elimMap v i z (pv v j) = 0 := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hg j hj z
    have hgi : Good v i := hg.mono v (Nat.le_succ i)
    rw [elimMap_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have hgv : gv v i (pv v j) = 0 := by
        simp only [gv, yv, Pi.smul_apply, smul_eq_mul]
        rw [ih hgi j hj (toQ (v i)), mul_zero]
      rw [ih hgi j hj z, hgv, mul_zero, sub_zero]
    · rw [hj, gv_piv v (hg i (Nat.lt_succ_self i)), mul_one]
      exact sub_self _

theorem gv_piv_of_lt {i : ℕ} (hg : Good v i) {j : ℕ} (hj : j < i) : gv v i (pv v j) = 0 := by
  simp only [gv, yv, Pi.smul_apply, smul_eq_mul]
  rw [elimMap_piv v i hg j hj (toQ (v i)), mul_zero]

theorem elimMap_eq_self {i : ℕ} {z : Fin d → ℚ} (hz : ∀ j < i, z (pv v j) = 0) :
    elimMap v i z = z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun j hj => hz j (by omega)
    have h2 : lam v i z = 0 := by
      show elimMap v i z (pv v i) = 0
      rw [h1]
      exact hz i (Nat.lt_succ_self i)
    rw [elimMap_succ, h1, h2, zero_smul, sub_zero]

theorem sub_elimMap (i : ℕ) (z : Fin d → ℚ) :
    z - elimMap v i z = ∑ j ∈ range i, lam v j z • gv v j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [elimMap_succ, sum_range_succ, ← ih]
    abel

theorem sub_elimMap_mem : ∀ (i : ℕ) (z : Fin d → ℚ), z - elimMap v i z ∈ spanBelow v i
  | 0, z => by simp
  | i + 1, z => by
    have hy : yv v i ∈ spanBelow v (i + 1) := by
      have h1 := sub_elimMap_mem i (toQ (v i))
      have e : yv v i = toQ (v i) - (toQ (v i) - elimMap v i (toQ (v i))) := by
        rw [sub_sub_cancel]
        rfl
      rw [e]
      exact Submodule.sub_mem _ (toQ_mem_spanBelow v (Nat.lt_succ_self i))
        (spanBelow_mono v (Nat.le_succ i) h1)
    have hgm : gv v i ∈ spanBelow v (i + 1) := Submodule.smul_mem _ _ hy
    have e : z - elimMap v (i + 1) z = (z - elimMap v i z) + lam v i z • gv v i := by
      rw [elimMap_succ]
      abel
    rw [e]
    exact Submodule.add_mem _ (spanBelow_mono v (Nat.le_succ i) (sub_elimMap_mem i z))
      (Submodule.smul_mem _ _ hgm)

theorem gv_mem (i : ℕ) : gv v i ∈ spanBelow v (i + 1) := by
  have h1 := sub_elimMap_mem v i (toQ (v i))
  have e : yv v i = toQ (v i) - (toQ (v i) - elimMap v i (toQ (v i))) := by
    rw [sub_sub_cancel]
    rfl
  have hy : yv v i ∈ spanBelow v (i + 1) := by
    rw [e]
    exact Submodule.sub_mem _ (toQ_mem_spanBelow v (Nat.lt_succ_self i))
      (spanBelow_mono v (Nat.le_succ i) h1)
  exact Submodule.smul_mem _ _ hy

theorem elimMap_toQ_v : ∀ i, Good v i → ∀ j < i, elimMap v i (toQ (v j)) = 0 := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hg j hj
    have hgi : Good v i := hg.mono v (Nat.le_succ i)
    rw [elimMap_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have h0 := ih hgi j hj
      have hl : lam v i (toQ (v j)) = 0 := by
        show elimMap v i (toQ (v j)) (pv v i) = 0
        rw [h0]
        rfl
      rw [h0, hl, zero_smul, sub_zero]
    · rw [hj]
      have hp : yv v i (pv v i) ≠ 0 := piv_ne_zero (hg i (Nat.lt_succ_self i))
      show yv v i - yv v i (pv v i) • ((yv v i (pv v i))⁻¹ • yv v i) = 0
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]

theorem elimMap_eq_zero_of_mem {i : ℕ} (hg : Good v i) {z : Fin d → ℚ} (hz : z ∈ spanBelow v i) :
    elimMap v i z = 0 := by
  have : spanBelow v i ≤ LinearMap.ker (elimMap v i) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.2 (elimMap_toQ_v v i hg j hj)
  exact LinearMap.mem_ker.1 (this hz)

theorem mem_spanBelow_of_elimMap_eq_zero {i : ℕ} {z : Fin d → ℚ} (hz : elimMap v i z = 0) :
    z ∈ spanBelow v i := by
  have := sub_elimMap_mem v i z
  rwa [hz, sub_zero] at this

theorem elimMap_eq_zero_iff {i : ℕ} (hg : Good v i) {z : Fin d → ℚ} :
    elimMap v i z = 0 ↔ z ∈ spanBelow v i :=
  ⟨mem_spanBelow_of_elimMap_eq_zero v, elimMap_eq_zero_of_mem v hg⟩

theorem lam_eq_zero_of_mem {j : ℕ} (hg : Good v j) {z : Fin d → ℚ} (hz : z ∈ spanBelow v j) :
    lam v j z = 0 := by
  show elimMap v j z (pv v j) = 0
  rw [elimMap_eq_zero_of_mem v hg hz]
  rfl

theorem elimMap_gv {j : ℕ} (hg : Good v j) : elimMap v j (gv v j) = gv v j :=
  elimMap_eq_self v fun _ hk => gv_piv_of_lt v hg hk

theorem sub_lam_mem {j : ℕ} (hg : Good v (j + 1)) {z : Fin d → ℚ} (hz : z ∈ spanBelow v (j + 1)) :
    z - lam v j z • gv v j ∈ spanBelow v j := by
  apply mem_spanBelow_of_elimMap_eq_zero
  have := elimMap_eq_zero_of_mem v hg hz
  rw [elimMap_succ] at this
  rw [map_sub, map_smul, elimMap_gv v (hg.mono v (Nat.le_succ j))]
  exact this

theorem pv_ne {j : ℕ} (hg : Good v (j + 1)) {k : ℕ} (hk : k < j) : pv v k ≠ pv v j := by
  intro h
  have h1 : yv v j (pv v k) = 0 := elimMap_piv v j (hg.mono v (Nat.le_succ j)) k hk (toQ (v j))
  rw [h] at h1
  exact piv_ne_zero (hg j (Nat.lt_succ_self j)) h1

theorem abs_lam_le : ∀ (j : ℕ), Good v j → ∀ (z : Fin d → ℚ) (B : ℚ),
    (∀ k ≤ j, |z (pv v k)| ≤ B) → |lam v j z| ≤ 2 ^ j * B := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hg z B hz
    have hB : 0 ≤ B := (abs_nonneg _).trans (hz j le_rfl)
    have e : lam v j z = z (pv v j) - ∑ k ∈ range j, lam v k z * gv v k (pv v j) := by
      have h1 := congrFun (sub_elimMap v j z) (pv v j)
      rw [Pi.sub_apply, Finset.sum_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      show elimMap v j z (pv v j) = _
      linarith
    rw [e]
    calc |z (pv v j) - ∑ k ∈ range j, lam v k z * gv v k (pv v j)|
        ≤ |z (pv v j)| + |∑ k ∈ range j, lam v k z * gv v k (pv v j)| := abs_sub_le_add _ _
      _ ≤ B + ∑ k ∈ range j, 2 ^ k * B := by
          refine add_le_add (hz j le_rfl)
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_))
          have hk' := mem_range.1 hk
          rw [abs_mul]
          calc |lam v k z| * |gv v k (pv v j)| ≤ 2 ^ k * B * 1 :=
                mul_le_mul (ih k hk' (hg.mono v hk'.le) z B fun m hm => hz m (by omega))
                  (abs_gv_le v (hg k hk') _) (abs_nonneg _)
                  (mul_nonneg (pow_nonneg (by norm_num) _) hB)
            _ = 2 ^ k * B := mul_one _
      _ = 2 ^ j * B := by
          rw [← sum_mul, sum_range_pow_two]
          ring

theorem abs_sub_elimMap_le {i : ℕ} (hg : Good v i) {z : Fin d → ℚ} {B : ℚ} (hB : 0 ≤ B)
    (hz : ∀ k < i, |z (pv v k)| ≤ B) (t : Fin d) : |(z - elimMap v i z) t| ≤ (2 ^ i - 1) * B := by
  rw [sub_elimMap, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc |∑ j ∈ range i, lam v j z * gv v j t| ≤ ∑ j ∈ range i, |lam v j z * gv v j t| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range i, 2 ^ j * B := sum_le_sum fun j hj => by
        have hj' := mem_range.1 hj
        rw [abs_mul]
        calc |lam v j z| * |gv v j t| ≤ 2 ^ j * B * 1 :=
              mul_le_mul (abs_lam_le v j (hg.mono v hj'.le) z B fun m hm => hz m (by omega))
                (abs_gv_le v (hg j hj') _) (abs_nonneg _)
                (mul_nonneg (pow_nonneg (by norm_num) _) hB)
          _ = 2 ^ j * B := mul_one _
    _ = (2 ^ i - 1) * B := by rw [← sum_mul, sum_range_pow_two]

theorem abs_le_of_mem_spanBelow {i : ℕ} (hg : Good v i) {w : Fin d → ℚ} (hw : w ∈ spanBelow v i)
    {B : ℚ} (hB : 0 ≤ B) (h : ∀ k < i, |w (pv v k)| ≤ B) (t : Fin d) : |w t| ≤ (2 ^ i - 1) * B := by
  have := abs_sub_elimMap_le v hg hB h t
  rwa [elimMap_eq_zero_of_mem v hg hw, sub_zero] at this

theorem abs_yv_le {j : ℕ} (hg : Good v j) (t : Fin d) : |yv v j t| ≤ 2 ^ j * nrm (v j) := by
  have hB : (0 : ℚ) ≤ nrm (v j) := Nat.cast_nonneg _
  have h1 := abs_sub_elimMap_le v hg hB (z := toQ (v j)) (fun k _ => by
    rw [toQ_apply]
    exact abs_le_nrm _ _) t
  have h2 : |toQ (v j) t| ≤ nrm (v j) := by
    rw [toQ_apply]
    exact abs_le_nrm _ _
  have e : yv v j t = toQ (v j) t - (toQ (v j) - elimMap v j (toQ (v j))) t := by
    rw [Pi.sub_apply, sub_sub_cancel]
    rfl
  rw [e]
  calc |toQ (v j) t - (toQ (v j) - elimMap v j (toQ (v j))) t|
      ≤ |toQ (v j) t| + |(toQ (v j) - elimMap v j (toQ (v j))) t| := abs_sub_le_add _ _
    _ ≤ nrm (v j) + (2 ^ j - 1) * nrm (v j) := add_le_add h2 h1
    _ = 2 ^ j * nrm (v j) := by ring

theorem abs_lam_v_le {j : ℕ} (hg : Good v j) : |lam v j (toQ (v j))| ≤ 2 ^ j * nrm (v j) :=
  abs_yv_le v hg _

theorem good_cv (Λ : AddSubgroup (Fin d → ℤ)) {i : ℕ} (h : ∀ m < i, Out Λ (chainSpan Λ m)) :
    Good (cv Λ) i := by
  intro m hm hy
  have h1 : toQ (cv Λ m) ∈ spanBelow (cv Λ) m := mem_spanBelow_of_elimMap_eq_zero (cv Λ) hy
  rw [spanBelow_cv] at h1
  exact cv_notMem (h m hm) h1

theorem good_cv_lev (Λ : AddSubgroup (Fin d → ℤ)) (r : ℕ) : Good (cv Λ) (lev Λ r) :=
  good_cv Λ fun _ hm => (out_of_lt_lev Λ hm).1

end B0041
