module

public import B0174.Block.Counts
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace B0174

open Matrix Module Statements Submodule Finset

noncomputable section

variable {s m w : ℕ}

def pairing (m w : ℕ) (p x : Fin s → ℝ) : ℝ := w + ∑ i, p i * (m - 2 * x i)

def sortedLevel (p : Fin s → ℝ) (n : ℕ) : ℝ :=
  if h : n < s then p (Tuple.sort p ⟨n, h⟩) else 1

def levelWeight (p : Fin s → ℝ) : ℕ → ℝ
  | 0 => sortedLevel p 0
  | n + 1 => sortedLevel p (n + 1) - sortedLevel p n

def levelSet (p : Fin s → ℝ) (n : ℕ) : Finset (Fin s) :=
  univ.filter fun i => n ≤ ((Tuple.sort p).symm i : ℕ)

theorem sum_levelWeight (p : Fin s → ℝ) (a : ℕ) :
    ∑ n ∈ range (a + 1), levelWeight p n = sortedLevel p a := by
  induction a with
  | zero => simp [levelWeight]
  | succ a ih =>
    rw [sum_range_succ, ih, levelWeight]
    ring

theorem levelWeight_nonneg (p : Fin s → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (n : ℕ)
    (hn : n ≤ s) : 0 ≤ levelWeight p n := by
  cases n with
  | zero =>
    unfold levelWeight sortedLevel
    split_ifs
    · exact (hp _).1
    · exact zero_le_one
  | succ n =>
    have h2 : n < s := by omega
    simp only [levelWeight, sortedLevel, dite_eq_left h2]
    by_cases h1 : n + 1 < s
    · rw [dite_eq_left h1]
      have := Tuple.monotone_sort p (show (⟨n, h2⟩ : Fin s) ≤ ⟨n + 1, h1⟩ from
        Fin.mk_le_mk.mpr (Nat.le_succ n))
      simp only [Function.comp_apply] at this
      linarith
    · rw [dite_eq_right h1]
      linarith [(hp (Tuple.sort p ⟨n, h2⟩)).2]

theorem sum_levelWeight_eq_one (p : Fin s → ℝ) :
    ∑ n ∈ range (s + 1), levelWeight p n = 1 := by
  rw [sum_levelWeight]
  simp [sortedLevel]

theorem eq_sum_levelWeight (p : Fin s → ℝ) (i : Fin s) :
    ∑ n ∈ range (s + 1), (if i ∈ levelSet p n then levelWeight p n else 0) = p i := by
  set a := ((Tuple.sort p).symm i : ℕ) with ha
  have has : a < s := ((Tuple.sort p).symm i).2
  have h1 : ∑ n ∈ range (s + 1), (if i ∈ levelSet p n then levelWeight p n else 0) =
      ∑ n ∈ range (a + 1), levelWeight p n := by
    rw [← sum_filter]
    congr 1
    ext n
    simp only [levelSet, mem_filter, mem_univ, true_and, mem_range]
    omega
  rw [h1, sum_levelWeight, sortedLevel, dite_eq_left has]
  congr 1
  have : (⟨a, has⟩ : Fin s) = (Tuple.sort p).symm i := Fin.ext rfl
  rw [this, Equiv.apply_symm_apply]

theorem pairing_eq_sum_levelWeight (p x : Fin s → ℝ) :
    pairing m w p x = ∑ n ∈ range (s + 1),
      levelWeight p n * (w + ∑ i ∈ levelSet p n, (m - 2 * x i)) := by
  have h1 : ∑ i, p i * (m - 2 * x i) = ∑ n ∈ range (s + 1),
      levelWeight p n * ∑ i ∈ levelSet p n, (m - 2 * x i) := by
    have e : ∀ i, p i * ((m : ℝ) - 2 * x i) = ∑ n ∈ range (s + 1),
        (if i ∈ levelSet p n then levelWeight p n * (m - 2 * x i) else 0) := by
      intro i
      rw [← eq_sum_levelWeight p i, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [sum_congr rfl fun i _ => e i, sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum, ← sum_filter]
    congr 1
    ext i
    simp
  rw [pairing, h1]
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_levelWeight_eq_one, one_mul]

theorem finrank_inf_blockSpan_eq_sum (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (e : Fin w ↪ Fin s × Fin m) (I : Finset (Fin s))
    (hcount : (univ.filter fun a => e a ∈ {k : Fin s × Fin m | k.1 ∉ I}).card =
      finrank ℂ ↥(rowSpace M {k : Fin s × Fin m | k.1 ∉ I})) :
    (finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) : ℝ) =
      ∑ i ∈ I, countVec (univ.map e) i := by
  rw [sum_countVec]
  have h1 := finrank_inf_blockSpan M hM I
  have h3 := card_filter_add_card_filter_not (s := univ) (fun a : Fin w => (e a).1 ∈ I)
  simp only [card_univ, Fintype.card_fin, Set.mem_ofPred_eq] at hcount h3
  exact_mod_cast (by omega : finrank ℂ ↥(LinearMap.range M.mulVecLin ⊓ blockSpan I) =
    (univ.filter fun a => (e a).1 ∈ I).card)

theorem exists_valid_pairing_ge (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (p : Fin s → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (I₀ : Finset (Fin s))
    (hI₀ : ∀ I, symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) ≤
      symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I)) :
    ∃ e : Fin w ↪ Fin s × Fin m, (M.submatrix e id).det ≠ 0 ∧
      (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℝ) ≤
        pairing m w p (countVec (univ.map e)) := by
  set R : ℕ → Set (Fin s × Fin m) := fun n => {k | k.1 ∉ levelSet p n} with hR
  have hmono : Monotone R := by
    intro a b hab k hk
    simp only [hR, Set.mem_ofPred_eq, levelSet, mem_filter, mem_univ, true_and, not_le] at hk ⊢
    omega
  obtain ⟨e, he, hcount⟩ := exists_greedy M hM R hmono s
  refine ⟨e, he, ?_⟩
  rw [pairing_eq_sum_levelWeight]
  have hterm : ∀ n ∈ range (s + 1),
      levelWeight p n * (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℝ) ≤
        levelWeight p n * (w + ∑ i ∈ levelSet p n, (m - 2 * countVec (univ.map e) i)) := by
    intro n hn
    have hns : n ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hn)
    refine mul_le_mul_of_nonneg_left ?_ (levelWeight_nonneg p hp n hns)
    have h1 := finrank_inf_blockSpan_eq_sum M hM e (levelSet p n) (hcount n hns)
    have h2 := symDim_blockSpan_eq (m := m) M hM (levelSet p n)
    have h3 : ((symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℕ) : ℝ) ≤
        (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) (levelSet p n)) : ℝ) := by
      exact_mod_cast hI₀ (levelSet p n)
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    linarith
  calc (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℝ)
      = ∑ n ∈ range (s + 1), levelWeight p n *
          (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℝ) := by
        rw [← sum_mul, sum_levelWeight_eq_one, one_mul]
    _ ≤ _ := sum_le_sum hterm

theorem pairing_smul_add_left (p q x : Fin s → ℝ) (a b : ℝ) (hab : a + b = 1) :
    pairing m w (a • p + b • q) x = a * pairing m w p x + b * pairing m w q x := by
  have h : ∑ i, (a • p + b • q) i * ((m : ℝ) - 2 * x i) =
      a * ∑ i, p i * (m - 2 * x i) + b * ∑ i, q i * (m - 2 * x i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold pairing
  rw [h]
  linear_combination (-(w : ℝ)) * hab

theorem pairing_smul_add_right (p x y : Fin s → ℝ) (a b : ℝ) (hab : a + b = 1) :
    pairing m w p (a • x + b • y) = a * pairing m w p x + b * pairing m w p y := by
  have h : ∑ i, p i * ((m : ℝ) - 2 * (a • x + b • y) i) =
      a * ∑ i, p i * (m - 2 * x i) + b * ∑ i, p i * (m - 2 * y i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(p i * m)) * hab
  unfold pairing
  rw [h]
  linear_combination (-(w : ℝ)) * hab

theorem continuous_pairing : Continuous fun z : (Fin s → ℝ) × (Fin s → ℝ) =>
    pairing m w z.1 z.2 := by
  unfold pairing
  fun_prop

def unitCube (s : ℕ) : Set (Fin s → ℝ) := Set.pi Set.univ fun _ => Set.Icc 0 1

theorem validCounts_finite (M : Matrix (Fin s × Fin m) (Fin w) ℂ) : (validCounts M).Finite := by
  refine (Set.finite_range fun e : Fin w ↪ Fin s × Fin m => countVec (univ.map e)).subset ?_
  rintro _ ⟨e, -, rfl⟩
  exact ⟨e, rfl⟩

theorem validCounts_nonempty (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w) :
    (validCounts M).Nonempty := by
  obtain ⟨e, he, -⟩ := exists_greedy M hM (fun _ => (∅ : Set (Fin s × Fin m)))
    (fun _ _ _ => le_rfl) 0
  exact ⟨_, e, he, rfl⟩

theorem min_eq_add_min (x c : ℝ) : min x (c - x) = x + min 0 (c - 2 * x) := by
  rcases le_total x (c - x) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith)]
    ring

theorem exists_convexHull_symDim_le (M : Matrix (Fin s × Fin m) (Fin w) ℂ) (hM : M.rank = w)
    (I₀ : Finset (Fin s))
    (hI₀ : ∀ I, symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) ≤
      symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I)) :
    ∃ x ∈ convexHull ℝ (validCounts M),
      (symDim (LinearMap.range M.mulVecLin) (blockSpan (m := m) I₀) : ℝ) ≤
        ∑ i, min (x i) (m - x i) := by
  set f : (Fin s → ℝ) → (Fin s → ℝ) → ℝ := fun p x => pairing m w p x with hf
  have hcont : Continuous fun z : (Fin s → ℝ) × (Fin s → ℝ) => f z.1 z.2 := continuous_pairing
  have hcont1 : ∀ x, Continuous fun p => f p x := fun x =>
    hcont.comp (continuous_id.prodMk continuous_const)
  have hcont2 : ∀ p, Continuous fun x => f p x := fun p =>
    hcont.comp (continuous_const.prodMk continuous_id)
  have cX : Convex ℝ (unitCube s) := convex_pi fun _ _ => convex_Icc 0 1
  have cY : Convex ℝ (convexHull ℝ (validCounts M)) := convex_convexHull ℝ _
  obtain ⟨p₀, hp₀, x₀, hx₀, hsad⟩ := Sion.exists_isSaddlePointOn (f := f)
    (ne_X := ⟨0, fun i _ => ⟨le_rfl, zero_le_one⟩⟩) (cX := cX)
    (kX := isCompact_univ_pi fun _ => isCompact_Icc)
    (hfy := fun x _ => (hcont1 x).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hfy' := fun x _ => ConvexOn.quasiconvexOn
      ⟨cX, fun p _ q _ a b _ _ hab => le_of_eq (by
        simp only [hf, smul_eq_mul]
        exact pairing_smul_add_left p q x a b hab)⟩)
    (cY := cY) (ne_Y := (validCounts_nonempty M hM).mono (subset_convexHull ℝ _))
    (kY := (validCounts_finite M).isCompact_convexHull ℝ)
    (hfx := fun p _ => (hcont2 p).upperSemicontinuous.upperSemicontinuousOn _)
    (hfx' := fun p _ => ConcaveOn.quasiconcaveOn
      ⟨cY, fun x _ y _ a b _ _ hab => le_of_eq (by
        simp only [hf, smul_eq_mul]
        exact (pairing_smul_add_right p x y a b hab).symm)⟩)
  have hp₀' : ∀ i, 0 ≤ p₀ i ∧ p₀ i ≤ 1 := fun i => hp₀ i (Set.mem_univ i)
  obtain ⟨e, he, hge⟩ := exists_valid_pairing_ge M hM p₀ hp₀' I₀ hI₀
  set p₁ : Fin s → ℝ := fun i => if (m : ℝ) - 2 * x₀ i < 0 then 1 else 0 with hp₁
  have hp₁X : p₁ ∈ unitCube s := by
    intro i _
    simp only [hp₁]
    split_ifs <;> simp
  have h1 := hsad p₁ hp₁X (countVec (univ.map e)) (subset_convexHull ℝ _ ⟨e, he, rfl⟩)
  obtain ⟨hsum, -⟩ := convexHull_validCounts_subset M hM ∅ hx₀
  have h2 : f p₁ x₀ = ∑ i, min (x₀ i) (m - x₀ i) := by
    simp only [hf, pairing, hp₁]
    rw [sum_congr rfl fun i _ => min_eq_add_min (x₀ i) m, sum_add_distrib, hsum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [one_mul, min_eq_right h.le]
    · rw [zero_mul, min_eq_left (not_lt.mp h)]
  refine ⟨x₀, hx₀, ?_⟩
  rw [← h2]
  exact hge.trans h1

end

end B0174
