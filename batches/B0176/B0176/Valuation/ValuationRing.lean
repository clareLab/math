module

public import B0176.Valuation.Incoherence

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

theorem exists_mul_eq_of_le {x y : integer v} (hy : y ≠ 0) (h : v (y : K) ≤ v (x : K)) :
    ∃ s : integer v, s * y = x := by
  have hy0 : (y : K) ≠ 0 := fun h0 => hy (Subtype.ext h0)
  refine ⟨⟨(x : K) / (y : K), ?_⟩, Subtype.ext ?_⟩
  · show 0 ≤ v ((x : K) / (y : K))
    refine nonneg_of_le_mul v (y := (y : K)) ((v.ne_top_iff).mpr hy0) ?_
    rw [div_mul_cancel₀ _ hy0]
    exact h
  · show (x : K) / (y : K) * (y : K) = (x : K)
    exact div_mul_cancel₀ _ hy0

theorem exists_min_ne_zero {m : ℕ} (r : Fin m → integer v) (h : ∃ j, r j ≠ 0) :
    ∃ j₀, r j₀ ≠ 0 ∧ ∀ j, v (r j₀ : K) ≤ v (r j : K) := by
  obtain ⟨j₁, hj₁⟩ := h
  obtain ⟨j₀, -, hj₀⟩ := exists_min_image (univ : Finset (Fin m)) (fun j => v (r j : K))
    ⟨j₁, mem_univ _⟩
  refine ⟨j₀, fun h0 => hj₁ ?_, fun j => hj₀ j (mem_univ _)⟩
  have h1 := hj₀ j₁ (mem_univ _)
  rw [h0] at h1
  have h2 : v (r j₁ : K) = ⊤ := by simpa using h1
  exact Subtype.ext ((v.top_iff).mp h2)

theorem exists_factor_single {b m : ℕ} (Z : Mat (integer v) b m) (r : Mat (integer v) m 1)
    (h : Z * r = 0) : ∃ D : Mat (integer v) m m, Z * D = Z ∧ D * r = 0 := by
  by_cases hr : ∃ j, r j 0 ≠ 0
  · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_ne_zero v (fun j => r j 0) hr
    choose s hs using fun j => exists_mul_eq_of_le v hj₀ (hmin j)
    have hZs : ∀ i, ∑ j, Z i j * s j = 0 := by
      intro i
      have h1 : (Z * r) i 0 = 0 := by rw [h, Matrix.zero_apply]
      rw [Matrix.mul_apply] at h1
      have h2 : (∑ j, Z i j * s j) * r j₀ 0 = 0 := by
        rw [Finset.sum_mul]
        simp_rw [mul_assoc, hs]
        exact h1
      exact (mul_eq_zero.mp h2).resolve_right hj₀
    let M : Mat (integer v) m m := Matrix.of fun j k => if k = j₀ then s j else 0
    refine ⟨1 - M, ?_, ?_⟩
    · have hZM : Z * M = 0 := by
        refine Matrix.ext fun i k => ?_
        rw [Matrix.mul_apply, Matrix.zero_apply]
        by_cases hk : k = j₀
        · simpa [M, hk] using hZs i
        · simp [M, hk]
      rw [Matrix.mul_sub, Matrix.mul_one, hZM, sub_zero]
    · have hMr : M * r = r := by
        refine Matrix.ext fun j k => ?_
        rw [Subsingleton.elim k 0, Matrix.mul_apply, Finset.sum_eq_single j₀]
        · show (if j₀ = j₀ then s j else 0) * r j₀ 0 = r j 0
          rw [ite_eq_left rfl, hs j]
        · intro k _ hk
          simp [M, hk]
        · intro h
          exact absurd (mem_univ _) h
      rw [Matrix.sub_mul, Matrix.one_mul, hMr, sub_self]
  · simp only [not_exists, not_not] at hr
    refine ⟨1, Matrix.mul_one Z, ?_⟩
    rw [Matrix.one_mul]
    exact Matrix.ext fun j k => by rw [Subsingleton.elim k 0]; simp [hr]

theorem exists_factor {b m : ℕ} (Z : Mat (integer v) b m) :
    ∀ {n : ℕ} (R : Mat (integer v) m n), Z * R = 0 →
      ∃ D : Mat (integer v) m m, Z * D = Z ∧ D * R = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ => ⟨1, Matrix.mul_one Z, Matrix.ext fun _ j => j.elim0⟩
  | succ n ih =>
    intro R h
    let R' : Mat (integer v) m n := Matrix.of fun i j => R i (Fin.castSucc j)
    let r : Mat (integer v) m 1 := Matrix.of fun i _ => R i (Fin.last n)
    have hR' : Z * R' = 0 := Matrix.ext fun i j => by
      have := congrFun (congrFun h i) (Fin.castSucc j)
      exact this
    have hr : Z * r = 0 := Matrix.ext fun i j => by
      have := congrFun (congrFun h i) (Fin.last n)
      exact this
    obtain ⟨D₁, hD₁, hD₁r⟩ := exists_factor_single v Z r hr
    obtain ⟨D₂, hD₂, hD₂R⟩ := ih (D₁ * R') (by rw [← Matrix.mul_assoc, hD₁, hR'])
    refine ⟨D₂ * D₁, by rw [← Matrix.mul_assoc, hD₂, hD₁], ?_⟩
    refine Matrix.ext fun i j => ?_
    induction j using Fin.lastCases with
    | last =>
      show (D₂ * D₁ * r) i 0 = 0
      rw [Matrix.mul_assoc, hD₁r, Matrix.mul_zero, Matrix.zero_apply]
    | cast j =>
      show (D₂ * D₁ * R') i j = 0
      rw [Matrix.mul_assoc, hD₂R, Matrix.zero_apply]

theorem weakDimensionLEOne_integer : WeakDimensionLEOne (integer v) := by
  intro a b A m n Z R h
  obtain ⟨D, hD, hDR⟩ := exists_factor v (A * Z) R h
  exact ⟨m, Z, D, hD.symm, hDR⟩

theorem weakDimensionLETwo_integer : WeakDimensionLETwo (integer v) := by
  intro a b A m n Z R hAZ hZR
  obtain ⟨D, hD, hDR⟩ := exists_factor v Z R hZR
  exact ⟨m, Z, D, hAZ, hD.symm, hDR⟩

theorem not_weakDimensionLEZero_integer {t : K} (ht : 0 < v t) (ht' : v t ≠ ⊤) :
    ¬ WeakDimensionLEZero (integer v) := by
  intro h
  have htV : t ∈ integer v := ht.le
  obtain ⟨D, hD⟩ := h (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => (⟨t, htV⟩ : integer v))
  have h00 : (⟨t, htV⟩ : integer v) * D 0 0 * ⟨t, htV⟩ = ⟨t, htV⟩ := by
    have := congrFun (congrFun hD 0) 0
    simpa [Matrix.mul_apply] using this
  have hK : t * (D 0 0 : K) * t = t := congrArg Subtype.val h00
  have ht0 : t ≠ 0 := (v.ne_top_iff).mp ht'
  have h1 : t * (D 0 0 : K) = 1 := mul_right_cancel₀ ht0 (by rw [one_mul]; exact hK)
  have h2 := congrArg v h1
  rw [v.map_mul, v.map_one] at h2
  have h3 : 0 < v t + v (D 0 0 : K) := lt_of_lt_of_le ht (le_add_of_nonneg_right (D 0 0).2)
  rw [h2] at h3
  exact lt_irrefl _ h3

theorem hasWeakGlobalDimension_integer {t : K} (ht : 0 < v t) (ht' : v t ≠ ⊤) :
    HasWeakGlobalDimension (integer v) 1 :=
  Or.inr (Or.inl ⟨rfl, weakDimensionLEOne_integer v, not_weakDimensionLEZero_integer v ht ht'⟩)

theorem exists_spansKernel_row {b : ℕ} (row : Mat (integer v) 1 b) :
    ∃ U : Mat (integer v) b b, SpansKernel row U := by
  by_cases hr : ∃ j, row 0 j ≠ 0
  · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_ne_zero v (fun j => row 0 j) hr
    choose s hs using fun k => exists_mul_eq_of_le v hj₀ (hmin k)
    let M : Mat (integer v) b b := Matrix.of fun j k => if j = j₀ then s k else 0
    have hrowM : row * M = row := by
      refine Matrix.ext fun i k => ?_
      rw [Subsingleton.elim i 0, Matrix.mul_apply, Finset.sum_eq_single j₀]
      · show row 0 j₀ * (if j₀ = j₀ then s k else 0) = row 0 k
        rw [ite_eq_left rfl, mul_comm, hs k]
      · intro j _ hj
        simp [M, hj]
      · intro h
        exact absurd (mem_univ _) h
    refine ⟨1 - M, ?_, fun y hy => ⟨y, ?_⟩⟩
    · rw [Matrix.mul_sub, Matrix.mul_one, hrowM, sub_self]
    · have hsy : ∑ k, s k * y k 0 = 0 := by
        have h1 : (row * y) 0 0 = 0 := by rw [hy, Matrix.zero_apply]
        rw [Matrix.mul_apply] at h1
        have h2 : (∑ k, s k * y k 0) * row 0 j₀ = 0 := by
          rw [Finset.sum_mul]
          simp_rw [mul_right_comm _ _ (row 0 j₀), hs]
          exact h1
        exact (mul_eq_zero.mp h2).resolve_right hj₀
      have hMy : M * y = 0 := by
        refine Matrix.ext fun j k => ?_
        rw [Subsingleton.elim k 0, Matrix.mul_apply, Matrix.zero_apply]
        by_cases hj : j = j₀
        · simpa [M, hj] using hsy
        · simp [M, hj]
      rw [Matrix.sub_mul, Matrix.one_mul, hMy, sub_zero]
  · simp only [not_exists, not_not] at hr
    refine ⟨1, ?_, fun y _ => ⟨y, (Matrix.one_mul y).symm⟩⟩
    rw [Matrix.mul_one]
    exact Matrix.ext fun i j => by rw [Subsingleton.elim i 0]; simp [hr]

theorem isRightCoherent_integer : IsRightCoherent (integer v) := by
  intro a b A
  induction a with
  | zero => exact ⟨b, 1, Matrix.ext fun i => i.elim0, fun y _ => ⟨y, (Matrix.one_mul y).symm⟩⟩
  | succ a ih =>
    let A' : Mat (integer v) a b := Matrix.of fun i j => A (Fin.castSucc i) j
    let row : Mat (integer v) 1 b := Matrix.of fun _ j => A (Fin.last a) j
    obtain ⟨l', U', hU'0, hU'⟩ := ih A'
    obtain ⟨U'', hU''0, hU''⟩ := exists_spansKernel_row v (row * U')
    refine ⟨l', U' * U'', ?_, fun y hy => ?_⟩
    · refine Matrix.ext fun i k => ?_
      induction i using Fin.lastCases with
      | last =>
        show (row * (U' * U'')) 0 k = 0
        rw [← Matrix.mul_assoc, hU''0, Matrix.zero_apply]
      | cast i =>
        show (A' * (U' * U'')) i k = 0
        rw [← Matrix.mul_assoc, hU'0, Matrix.zero_mul, Matrix.zero_apply]
    · have hA'y : A' * y = 0 := Matrix.ext fun i k => by
        have := congrFun (congrFun hy (Fin.castSucc i)) k
        exact this
      have hrowy : row * y = 0 := Matrix.ext fun i k => by
        have := congrFun (congrFun hy (Fin.last a)) k
        rw [Subsingleton.elim i 0]
        exact this
      obtain ⟨d', hd'⟩ := hU' y hA'y
      obtain ⟨d'', hd''⟩ := hU'' d' (by rw [Matrix.mul_assoc, ← hd', hrowy])
      exact ⟨d'', by rw [hd', hd'', ← Matrix.mul_assoc]⟩

end B0176
