module

public import B0180.Lattice.Chain
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section

open B0041

namespace B0180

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

def Wsp (v : ℕ → Fin d → ℤ) (i : ℕ) : Submodule ℚ (Fin d → ℚ) :=
  Submodule.span ℚ ((fun k => toQ (v k)) '' Set.Iio i)

section Span

variable (v : ℕ → Fin d → ℤ)

theorem Wsp_mono {i j : ℕ} (h : i ≤ j) : Wsp v i ≤ Wsp v j :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem toQ_mem_Wsp {k i : ℕ} (h : k < i) : toQ (v k) ∈ Wsp v i :=
  Submodule.subset_span ⟨k, h, rfl⟩

theorem Wsp_succ (i : ℕ) : Wsp v (i + 1) = Wsp v i ⊔ Submodule.span ℚ {toQ (v i)} := by
  have : Set.Iio (i + 1) = insert i (Set.Iio i) := by
    ext k
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  unfold Wsp
  rw [this, Set.image_insert_eq, Submodule.span_insert, sup_comm]

end Span

theorem Wsp_cv (Λ : AddSubgroup (Fin d → ℤ)) (i : ℕ) : Wsp (cv Λ) i = Wc Λ i := by
  induction i with
  | zero =>
    have : Set.Iio (0 : ℕ) = ∅ := by
      ext k
      simp
    unfold Wsp
    rw [this, Set.image_empty, Submodule.span_empty, Wc_zero]
  | succ i ih => rw [Wsp_succ, ih, Wc_succ]

variable [NeZero d]

theorem exists_abs_le (y : Fin d → ℚ) : ∃ k, ∀ k', |y k'| ≤ |y k| := by
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun k => |y k|) Finset.univ_nonempty
  exact ⟨k, fun k' => hk k' (Finset.mem_univ _)⟩

noncomputable def piv (y : Fin d → ℚ) : Fin d :=
  (univ.filter fun k => ∀ k', |y k'| ≤ |y k|).min'
    (by
      obtain ⟨k, hk⟩ := exists_abs_le y
      exact ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩⟩)

theorem abs_le_piv (y : Fin d → ℚ) (k' : Fin d) : |y k'| ≤ |y (piv y)| := by
  have h := (mem_filter.1 (min'_mem (univ.filter fun k => ∀ k', |y k'| ≤ |y k|) (by
    obtain ⟨k, hk⟩ := exists_abs_le y
    exact ⟨k, mem_filter.2 ⟨mem_univ k, hk⟩⟩))).2
  exact h k'

theorem piv_le {y : Fin d → ℚ} {k : Fin d} (hk : ∀ k', |y k'| ≤ |y k|) : piv y ≤ k :=
  min'_le _ _ (mem_filter.2 ⟨mem_univ k, hk⟩)

theorem piv_ne_zero {y : Fin d → ℚ} (hy : y ≠ 0) : y (piv y) ≠ 0 := by
  intro h0
  apply hy
  funext k
  have := abs_le_piv y k
  rw [h0, abs_zero] at this
  exact abs_nonpos_iff.1 this

noncomputable def El (v : ℕ → Fin d → ℤ) : ℕ → (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)
  | 0 => LinearMap.id
  | i + 1 =>
    El v i - (LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ) (piv (El v i (toQ (v i)))) ∘ₗ
      El v i).smulRight ((El v i (toQ (v i)) (piv (El v i (toQ (v i)))))⁻¹ • El v i (toQ (v i)))

noncomputable def yv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d → ℚ := El v i (toQ (v i))

noncomputable def pv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d := piv (yv v i)

noncomputable def gv (v : ℕ → Fin d → ℤ) (i : ℕ) : Fin d → ℚ := (yv v i (pv v i))⁻¹ • yv v i

noncomputable def lam (v : ℕ → Fin d → ℤ) (i : ℕ) : (Fin d → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (R := ℚ) (φ := fun _ : Fin d => ℚ) (pv v i) ∘ₗ El v i

def HasPivots (v : ℕ → Fin d → ℤ) (i : ℕ) : Prop := ∀ m < i, yv v m ≠ 0

variable (v : ℕ → Fin d → ℤ)

theorem HasPivots.mono {i j : ℕ} (h : HasPivots v j) (hij : i ≤ j) : HasPivots v
      i := fun m hm => h m (by omega)

@[simp] theorem El_zero (z : Fin d → ℚ) : El v 0 z = z := rfl

theorem El_succ (i : ℕ) (z : Fin d → ℚ) : El v (i + 1) z = El v i z - lam v i z • gv v i := rfl

theorem lam_apply (i : ℕ) (z : Fin d → ℚ) : lam v i z = El v i z (pv v i) := rfl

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

theorem El_piv : ∀ i, HasPivots v i → ∀ j < i, ∀ z, El v i z (pv v j) = 0 := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hg j hj z
    have hgi : HasPivots v i := hg.mono v (Nat.le_succ i)
    rw [El_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have hgv : gv v i (pv v j) = 0 := by
        simp only [gv, yv, Pi.smul_apply, smul_eq_mul]
        rw [ih hgi j hj (toQ (v i)), mul_zero]
      rw [ih hgi j hj z, hgv, mul_zero, sub_zero]
    · rw [hj, gv_piv v (hg i (Nat.lt_succ_self i)), mul_one]
      exact sub_self _

theorem gv_piv_of_lt {i : ℕ} (hg : HasPivots v i) {j : ℕ} (hj : j < i) : gv v i (pv v j) = 0 := by
  simp only [gv, yv, Pi.smul_apply, smul_eq_mul]
  rw [El_piv v i hg j hj (toQ (v i)), mul_zero]

theorem El_eq_self {i : ℕ} {z : Fin d → ℚ} (hz : ∀ j < i, z (pv v j) = 0) : El v i z = z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 := ih fun j hj => hz j (by omega)
    have h2 : lam v i z = 0 := by
      show El v i z (pv v i) = 0
      rw [h1]
      exact hz i (Nat.lt_succ_self i)
    rw [El_succ, h1, h2, zero_smul, sub_zero]

theorem sub_El (i : ℕ) (z : Fin d → ℚ) : z - El v i z = ∑ j ∈ range i, lam v j z • gv v j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [El_succ, sum_range_succ, ← ih]
    abel

theorem sub_El_mem : ∀ (i : ℕ) (z : Fin d → ℚ), z - El v i z ∈ Wsp v i
  | 0, z => by simp
  | i + 1, z => by
    have hy : yv v i ∈ Wsp v (i + 1) := by
      have h1 := sub_El_mem i (toQ (v i))
      have e : yv v i = toQ (v i) - (toQ (v i) - El v i (toQ (v i))) := by
        rw [sub_sub_cancel]
        rfl
      rw [e]
      exact Submodule.sub_mem _ (toQ_mem_Wsp v (Nat.lt_succ_self i)) (Wsp_mono v (Nat.le_succ i) h1)
    have hgm : gv v i ∈ Wsp v (i + 1) := Submodule.smul_mem _ _ hy
    have e : z - El v (i + 1) z = (z - El v i z) + lam v i z • gv v i := by
      rw [El_succ]
      abel
    rw [e]
    exact Submodule.add_mem _ (Wsp_mono v (Nat.le_succ i) (sub_El_mem i z))
      (Submodule.smul_mem _ _ hgm)

theorem gv_mem (i : ℕ) : gv v i ∈ Wsp v (i + 1) := by
  have h1 := sub_El_mem v i (toQ (v i))
  have e : yv v i = toQ (v i) - (toQ (v i) - El v i (toQ (v i))) := by
    rw [sub_sub_cancel]
    rfl
  have hy : yv v i ∈ Wsp v (i + 1) := by
    rw [e]
    exact Submodule.sub_mem _ (toQ_mem_Wsp v (Nat.lt_succ_self i)) (Wsp_mono v (Nat.le_succ i) h1)
  exact Submodule.smul_mem _ _ hy

theorem El_toQ_v : ∀ i, HasPivots v i → ∀ j < i, El v i (toQ (v j)) = 0 := by
  intro i
  induction i with
  | zero => intro _ j hj; omega
  | succ i ih =>
    intro hg j hj
    have hgi : HasPivots v i := hg.mono v (Nat.le_succ i)
    rw [El_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · have h0 := ih hgi j hj
      have hl : lam v i (toQ (v j)) = 0 := by
        show El v i (toQ (v j)) (pv v i) = 0
        rw [h0]
        rfl
      rw [h0, hl, zero_smul, sub_zero]
    · rw [hj]
      have hp : yv v i (pv v i) ≠ 0 := piv_ne_zero (hg i (Nat.lt_succ_self i))
      show yv v i - yv v i (pv v i) • ((yv v i (pv v i))⁻¹ • yv v i) = 0
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]

theorem El_eq_zero_of_mem {i : ℕ} (hg : HasPivots v i) {z : Fin d → ℚ} (hz : z ∈ Wsp v i) :
    El v i z = 0 := by
  have : Wsp v i ≤ LinearMap.ker (El v i) := by
    apply Submodule.span_le.2
    rintro _ ⟨j, hj, rfl⟩
    exact LinearMap.mem_ker.2 (El_toQ_v v i hg j hj)
  exact LinearMap.mem_ker.1 (this hz)

theorem mem_Wsp_of_El_eq_zero {i : ℕ} {z : Fin d → ℚ} (hz : El v i z = 0) : z ∈ Wsp v i := by
  have := sub_El_mem v i z
  rwa [hz, sub_zero] at this

theorem El_eq_zero_iff {i : ℕ} (hg : HasPivots v i) {z : Fin d → ℚ} : El v i z = 0 ↔ z ∈ Wsp v i :=
  ⟨mem_Wsp_of_El_eq_zero v, El_eq_zero_of_mem v hg⟩

theorem lam_eq_zero_of_mem {j : ℕ} (hg : HasPivots v j) {z : Fin d → ℚ} (hz : z ∈ Wsp v j) :
    lam v j z = 0 := by
  show El v j z (pv v j) = 0
  rw [El_eq_zero_of_mem v hg hz]
  rfl

theorem El_gv {j : ℕ} (hg : HasPivots v j) : El v j (gv v j) = gv v j :=
  El_eq_self v fun _ hk => gv_piv_of_lt v hg hk

theorem lam_gv {j : ℕ} (hg : HasPivots v (j + 1)) : lam v j (gv v j) = 1 := by
  show El v j (gv v j) (pv v j) = 1
  rw [El_gv v (hg.mono v (Nat.le_succ j)), gv_piv v (hg j (Nat.lt_succ_self j))]

theorem lam_congr {j : ℕ} {z z' : Fin d → ℚ} (h : ∀ k ≤ j, z (pv v k) = z' (pv v k)) :
    lam v j z = lam v j z' := by
  have h1 : El v j (z - z') = z - z' := El_eq_self v fun k hk => by
    simp only [Pi.sub_apply, h k hk.le, sub_self]
  have h2 := congrFun h1 (pv v j)
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, h j le_rfl, sub_self] at h2
  show El v j z (pv v j) = El v j z' (pv v j)
  exact sub_eq_zero.1 h2

theorem sub_lam_mem {j : ℕ} (hg : HasPivots v (j + 1)) {z : Fin d → ℚ} (hz : z ∈ Wsp v (j + 1)) :
    z - lam v j z • gv v j ∈ Wsp v j := by
  apply mem_Wsp_of_El_eq_zero
  have := El_eq_zero_of_mem v hg hz
  rw [El_succ] at this
  rw [map_sub, map_smul, El_gv v (hg.mono v (Nat.le_succ j))]
  exact this

theorem pv_ne {j : ℕ} (hg : HasPivots v (j + 1)) {k : ℕ} (hk : k < j) : pv v k ≠ pv v j := by
  intro h
  have h1 : yv v j (pv v k) = 0 := El_piv v j (hg.mono v (Nat.le_succ j)) k hk (toQ (v j))
  rw [h] at h1
  exact piv_ne_zero (hg j (Nat.lt_succ_self j)) h1

theorem abs_lam_le : ∀ (j : ℕ), HasPivots v j → ∀ (z : Fin d → ℚ) (B : ℚ),
    (∀ k ≤ j, |z (pv v k)| ≤ B) → |lam v j z| ≤ 2 ^ j * B := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hg z B hz
    have hB : 0 ≤ B := (abs_nonneg _).trans (hz j le_rfl)
    have e : lam v j z = z (pv v j) - ∑ k ∈ range j, lam v k z * gv v k (pv v j) := by
      have h1 := congrFun (sub_El v j z) (pv v j)
      rw [Pi.sub_apply, Finset.sum_apply] at h1
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      show El v j z (pv v j) = _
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

theorem abs_sub_El_le {i : ℕ} (hg : HasPivots v i) {z : Fin d → ℚ} {B : ℚ} (hB : 0 ≤ B)
    (hz : ∀ k < i, |z (pv v k)| ≤ B) (t : Fin d) : |(z - El v i z) t| ≤ (2 ^ i - 1) * B := by
  rw [sub_El, Finset.sum_apply]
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

theorem abs_le_of_mem_Wsp {i : ℕ} (hg : HasPivots v i) {w : Fin d → ℚ} (hw : w ∈ Wsp v i) {B : ℚ}
    (hB : 0 ≤ B) (h : ∀ k < i, |w (pv v k)| ≤ B) (t : Fin d) : |w t| ≤ (2 ^ i - 1) * B := by
  have := abs_sub_El_le v hg hB h t
  rwa [El_eq_zero_of_mem v hg hw, sub_zero] at this

theorem abs_yv_le {j : ℕ} (hg : HasPivots v j) (t : Fin d) : |yv v j t| ≤ 2 ^ j * nrm (v j) := by
  have hB : (0 : ℚ) ≤ nrm (v j) := Nat.cast_nonneg _
  have h1 := abs_sub_El_le v hg hB (z := toQ (v j)) (fun k _ => by
    rw [toQ_apply]
    exact abs_le_nrm _ _) t
  have h2 : |toQ (v j) t| ≤ nrm (v j) := by
    rw [toQ_apply]
    exact abs_le_nrm _ _
  have e : yv v j t = toQ (v j) t - (toQ (v j) - El v j (toQ (v j))) t := by
    rw [Pi.sub_apply, sub_sub_cancel]
    rfl
  rw [e]
  calc |toQ (v j) t - (toQ (v j) - El v j (toQ (v j))) t|
      ≤ |toQ (v j) t| + |(toQ (v j) - El v j (toQ (v j))) t| := abs_sub_le_add _ _
    _ ≤ nrm (v j) + (2 ^ j - 1) * nrm (v j) := add_le_add h2 h1
    _ = 2 ^ j * nrm (v j) := by ring

theorem abs_lam_v_le {j : ℕ} (hg : HasPivots v j) : |lam v j (toQ (v j))| ≤ 2 ^ j * nrm (v j) :=
  abs_yv_le v hg _

theorem hasPivots_cv (Λ : AddSubgroup (Fin d → ℤ)) {i : ℕ} (h : ∀ m < i, Out Λ (Wc Λ m)) :
    HasPivots (cv Λ) i := by
  intro m hm hy
  have h1 : toQ (cv Λ m) ∈ Wsp (cv Λ) m := mem_Wsp_of_El_eq_zero (cv Λ) hy
  rw [Wsp_cv] at h1
  exact cv_notMem (h m hm) h1

theorem hasPivots_cv_lev (Λ : AddSubgroup (Fin d → ℤ)) (r : ℕ) : HasPivots (cv Λ) (lev Λ r) :=
  hasPivots_cv Λ fun _ hm => (out_of_lt_lev Λ hm).1

end B0180
