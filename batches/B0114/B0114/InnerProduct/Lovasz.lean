module

public import B0114.InnerProduct.Character
public import B0114.InnerProduct.Flags
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace B0114

open Finset Matrix

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem sum_sum_ite_fibre {K : Type*} [Fintype K] [DecidableEq K] (κ : V → K) (τ g : V → ℝ)
    (ε : ℝ) :
    ∑ v, ∑ w, (if κ v = κ w then (1 + ε * (τ v * τ w)) * (g v * g w) else 0) =
      ∑ k, ((∑ v, if κ v = k then g v else 0) ^ 2 +
        ε * (∑ v, if κ v = k then τ v * g v else 0) ^ 2) := by
  have hpt : ∀ k v w, (if κ v = k then g v else 0) * (if κ w = k then g w else 0) +
      ε * ((if κ v = k then τ v * g v else 0) * (if κ w = k then τ w * g w else 0)) =
      if κ v = k then (if κ w = k then (1 + ε * (τ v * τ w)) * (g v * g w) else 0)
        else 0 := by
    intro k v w
    split_ifs <;> ring
  symm
  calc ∑ k, ((∑ v, if κ v = k then g v else 0) ^ 2 +
        ε * (∑ v, if κ v = k then τ v * g v else 0) ^ 2) =
      ∑ k, ∑ v, ∑ w, (if κ v = k then
        (if κ w = k then (1 + ε * (τ v * τ w)) * (g v * g w) else 0) else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => hpt k v w
    _ = ∑ v, ∑ w, ∑ k, (if κ v = k then
        (if κ w = k then (1 + ε * (τ v * τ w)) * (g v * g w) else 0) else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ite_true]
        by_cases hk : κ v = κ w
        · rw [ite_eq_left hk.symm, ite_eq_left hk]
        · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk]

omit [DecidableEq V] in
theorem sum_ite_eq_sum_sum {K L : Type*} [Fintype K] [DecidableEq K] [Fintype L]
    [DecidableEq L] (κ : V → K) (μ : V → L) (f : V → ℝ) (k : K) :
    ∑ v, (if κ v = k then f v else 0) =
      ∑ l, ∑ v, (if (κ v, μ v) = (k, l) then f v else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : κ v = k
  · simp only [hv, ite_true, Prod.mk.injEq, true_and]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hv]

theorem sum_mul_nonneg_of_posSemidef {B : Matrix V V ℝ} (hB : B.PosSemidef) (M : Matrix V V ℝ)
    (hM : ∀ x : V → ℝ, 0 ≤ ∑ v, ∑ w, M v w * x v * x w) :
    0 ≤ ∑ v, ∑ w, M v w * B v w := by
  set U : Matrix V V ℝ := (hB.1.eigenvectorUnitary : Matrix V V ℝ) with hU
  have hentry : ∀ v w, B v w = ∑ k, hB.1.eigenvalues k * (U v k * U w k) := by
    intro v w
    conv_lhs => rw [hB.1.spectral_theorem]
    simp [hU, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hrw : ∑ v, ∑ w, M v w * B v w =
      ∑ k, hB.1.eigenvalues k * ∑ v, ∑ w, M v w * U v k * U w k := by
    calc ∑ v, ∑ w, M v w * B v w
        = ∑ v, ∑ k, ∑ w, hB.1.eigenvalues k * (M v w * U v k * U w k) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp_rw [hentry, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ k, ∑ v, ∑ w, hB.1.eigenvalues k * (M v w * U v k * U w k) := Finset.sum_comm
      _ = _ := by simp_rw [Finset.mul_sum]
  rw [hrw]
  exact Finset.sum_nonneg fun k _ =>
    mul_nonneg (hB.eigenvalues_nonneg k) (hM fun v => U v k)

theorem sum_identity_sub_one_mul (n : ℝ) (x : V → ℝ) :
    ∑ v, ∑ w, (n * (if v = w then 1 else 0) - 1) * x v * x w =
      n * ∑ v, x v ^ 2 - (∑ v, x v) ^ 2 := by
  have hrow : ∀ v, ∑ w, (n * (if v = w then 1 else 0) - 1) * x v * x w =
      n * x v ^ 2 - x v * ∑ w, x w := by
    intro v
    have e1 : ∀ w, (n * (if v = w then 1 else 0) - 1) * x v * x w =
        (if v = w then n * x v * x w else 0) - x v * x w := by
      intro w
      split_ifs <;> ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum]
    ring
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem sum_le_card_mul_trace {B : Matrix V V ℝ} (hB : B.PosSemidef) :
    ∑ v, ∑ w, B v w ≤ Fintype.card V * B.trace := by
  have h := sum_mul_nonneg_of_posSemidef hB
    (fun v w => (Fintype.card V : ℝ) * (if v = w then 1 else 0) - 1) (fun x => by
      rw [sum_identity_sub_one_mul]
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      rw [Finset.card_univ] at hcs
      linarith)
  have hrow : ∀ v, ∑ w, ((Fintype.card V : ℝ) * (if v = w then 1 else 0) - 1) * B v w =
      (Fintype.card V : ℝ) * B v v - ∑ w, B v w := by
    intro v
    have e1 : ∀ w, ((Fintype.card V : ℝ) * (if v = w then 1 else 0) - 1) * B v w =
        (if v = w then (Fintype.card V : ℝ) * B v w else 0) - B v w := by
      intro w
      split_ifs <;> ring
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  linarith

end General

section InnerProductGraph

variable {h : ℕ}

theorem signValue_mul_eq (x y : ℤˣ) : signValue x * signValue y = if x = y then 1 else -1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp [signValue]

theorem units_eq_of_ne_of_ne : ∀ {a b c : ℤˣ}, a ≠ b → a ≠ c → b = c := by
  decide

theorem SignVertex.eq_of_r_s_a {R S : Type*} {D : R → S → ℤˣ} {v w : SignVertex D}
    (hr : v.r = w.r) (hs : v.s = w.s) (ha : v.a = w.a) : v = w := by
  have hb : v.b = w.b := by
    have h1 : v.b = v.a⁻¹ * D v.r v.s := eq_inv_mul_of_mul_eq v.mul_eq
    have h2 : w.b = w.a⁻¹ * D w.r w.s := eq_inv_mul_of_mul_eq w.mul_eq
    rw [h1, h2, hr, hs, ha]
  exact SignVertex.ext hr hs ha hb

theorem SignVertex.eq_of_r_s_b {R S : Type*} {D : R → S → ℤˣ} {v w : SignVertex D}
    (hr : v.r = w.r) (hs : v.s = w.s) (hb : v.b = w.b) : v = w := by
  have ha : v.a = w.a := by
    have h1 : v.a = D v.r v.s * v.b⁻¹ := eq_mul_inv_of_mul_eq v.mul_eq
    have h2 : w.a = D w.r w.s * w.b⁻¹ := eq_mul_inv_of_mul_eq w.mul_eq
    rw [h1, h2, hr, hs, hb]
  exact SignVertex.ext hr hs ha hb

theorem not_conflict_of_row {R S : Type*} {D : R → S → ℤˣ} {v w : SignVertex D}
    (hr : v.r = w.r) (ha : v.a = w.a) : ¬ v.Conflict w := by
  rintro (⟨_, h⟩ | ⟨hs, hb⟩)
  · exact h ha
  · exact hb (congrArg SignVertex.b (SignVertex.eq_of_r_s_a hr hs ha))

theorem not_conflict_of_column {R S : Type*} {D : R → S → ℤˣ} {v w : SignVertex D}
    (hs : v.s = w.s) (hb : v.b = w.b) : ¬ v.Conflict w := by
  rintro (⟨hr, h⟩ | ⟨_, h⟩)
  · exact h (congrArg SignVertex.a (SignVertex.eq_of_r_s_b hr hs hb))
  · exact h hb

theorem no_conflict_triangle {R S : Type*} {D : R → S → ℤˣ} {v₁ v₂ v₃ : SignVertex D}
    (h₁₂ : v₁.Conflict v₂) (h₁₃ : v₁.Conflict v₃) (h₂₃ : v₂.Conflict v₃) : False := by
  rcases id h₁₂ with ⟨r₁₂, a₁₂⟩ | ⟨s₁₂, b₁₂⟩ <;> rcases id h₁₃ with ⟨r₁₃, a₁₃⟩ | ⟨s₁₃, b₁₃⟩
  · exact not_conflict_of_row (r₁₂.symm.trans r₁₃) (units_eq_of_ne_of_ne a₁₂ a₁₃) h₂₃
  · rcases id h₂₃ with ⟨r₂₃, a₂₃⟩ | ⟨s₂₃, b₂₃⟩
    · exact not_conflict_of_row (r₁₂.trans r₂₃)
        (units_eq_of_ne_of_ne (Ne.symm a₁₂) a₂₃) h₁₃
    · exact not_conflict_of_column (s₁₃.trans s₂₃.symm)
        (units_eq_of_ne_of_ne (Ne.symm b₁₃) (Ne.symm b₂₃)) h₁₂
  · rcases id h₂₃ with ⟨r₂₃, a₂₃⟩ | ⟨s₂₃, b₂₃⟩
    · exact not_conflict_of_row (r₁₃.trans r₂₃.symm)
        (units_eq_of_ne_of_ne (Ne.symm a₁₃) (Ne.symm a₂₃)) h₁₂
    · exact not_conflict_of_column (s₁₂.trans s₂₃)
        (units_eq_of_ne_of_ne (Ne.symm b₁₂) b₂₃) h₁₃
  · exact not_conflict_of_column (s₁₂.symm.trans s₁₃) (units_eq_of_ne_of_ne b₁₂ b₁₃) h₂₃

theorem conflict_comm {R S : Type*} {D : R → S → ℤˣ} {v w : SignVertex D} :
    v.Conflict w ↔ w.Conflict v :=
  ⟨fun h => (conflictGraph D).adj_symm (u := v) (v := w) h,
    fun h => (conflictGraph D).adj_symm (u := w) (v := v) h⟩

noncomputable def cellVertex (h : ℕ) (r s : Fin h → ZMod 2) (a : ℤˣ) :
    SignVertex (innerProductSign h) :=
  ⟨r, s, a, a⁻¹ * innerProductSign h r s, mul_inv_cancel_left _ _⟩

theorem indepNum_compl_conflictGraph (h : ℕ) :
    (conflictGraph (innerProductSign h))ᶜ.indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (conflictGraph (innerProductSign h))ᶜ.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    by_contra hlt
    push Not at hlt
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlt
    have hconf : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Conflict y := by
      intro x hx y hy hxy
      by_contra hn
      exact hs.isIndepSet hx hy hxy ((SimpleGraph.compl_adj _ _ _).mpr ⟨hxy, hn⟩)
    exact no_conflict_triangle (hconf a ha b hb hab) (hconf a ha c hc hac) (hconf b hb c hc hbc)
  · have hvw : cellVertex h 0 0 1 ≠ cellVertex h 0 0 (-1) := fun e =>
      (show (1 : ℤˣ) ≠ -1 by decide) (congrArg SignVertex.a e)
    have hconf : (cellVertex h 0 0 1).Conflict (cellVertex h 0 0 (-1)) :=
      Or.inl ⟨rfl, show (1 : ℤˣ) ≠ -1 by decide⟩
    have hind : (conflictGraph (innerProductSign h))ᶜ.IsIndepSet
        ({cellVertex h 0 0 1, cellVertex h 0 0 (-1)} : Finset _) := by
      intro x hx y hy hxy hadj
      rw [SimpleGraph.compl_adj] at hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hadj.2 hconf
      · exact hadj.2 (conflict_comm.mp hconf)
      · exact hxy rfl
    have := hind.card_le_indepNum
    rwa [Finset.card_pair hvw] at this

noncomputable def cellSwapMatrix (h : ℕ) :
    Matrix (SignVertex (innerProductSign h)) (SignVertex (innerProductSign h)) ℝ :=
  fun v w => if v.r = w.r ∧ v.s = w.s ∧ v.a ≠ w.a then 1 else 0

noncomputable def rowSwapMatrix (h : ℕ) :
    Matrix (SignVertex (innerProductSign h)) (SignVertex (innerProductSign h)) ℝ :=
  fun v w => if v.r = w.r ∧ v.a ≠ w.a then 1 else 0

noncomputable def columnSwapMatrix (h : ℕ) :
    Matrix (SignVertex (innerProductSign h)) (SignVertex (innerProductSign h)) ℝ :=
  fun v w => if v.s = w.s ∧ v.b ≠ w.b then 1 else 0

noncomputable def cellSum (g : SignVertex (innerProductSign h) → ℝ)
    (r s : Fin h → ZMod 2) : ℝ :=
  ∑ v, if (v.r, v.s) = (r, s) then g v else 0

noncomputable def cellSignSum (g : SignVertex (innerProductSign h) → ℝ)
    (r s : Fin h → ZMod 2) : ℝ :=
  ∑ v, if (v.r, v.s) = (r, s) then signValue v.a * g v else 0

theorem quad_rowSwap (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, ∑ w, rowSwapMatrix h v w * g v * g w =
      (1 / 2) * ∑ r, ((∑ s, cellSum g r s) ^ 2 - (∑ s, cellSignSum g r s) ^ 2) := by
  have hpt : ∀ v w : SignVertex (innerProductSign h), rowSwapMatrix h v w * g v * g w =
      (1 / 2) * (if v.r = w.r then (1 + (-1) * (signValue v.a * signValue w.a)) *
        (g v * g w) else 0) := by
    intro v w
    simp only [rowSwapMatrix, signValue_mul_eq]
    by_cases hr : v.r = w.r <;> by_cases ha : v.a = w.a <;> simp [hr, ha]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [sum_sum_ite_fibre (fun v => v.r) (fun v => signValue v.a) g (-1)]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_ite_eq_sum_sum (fun v => v.r) (fun v => v.s) g r,
    sum_ite_eq_sum_sum (fun v => v.r) (fun v => v.s) (fun v => signValue v.a * g v) r]
  simp only [cellSum, cellSignSum]
  ring

theorem signValue_b (v : SignVertex (innerProductSign h)) :
    signValue v.b = character v.r v.s * signValue v.a := by
  have h1 : signValue v.a * signValue v.b = character v.r v.s := by
    show signValue v.a * signValue v.b = signValue (innerProductSign h v.r v.s)
    rw [← signValue_mul, v.mul_eq]
  calc signValue v.b = (signValue v.a * signValue v.a) * signValue v.b := by
        rw [signValue_mul_self, one_mul]
    _ = signValue v.a * (signValue v.a * signValue v.b) := by ring
    _ = character v.r v.s * signValue v.a := by rw [h1]; ring

theorem quad_columnSwap (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, ∑ w, columnSwapMatrix h v w * g v * g w =
      (1 / 2) * ∑ s, ((∑ r, cellSum g r s) ^ 2 -
        (∑ r, character r s * cellSignSum g r s) ^ 2) := by
  have hpt : ∀ v w : SignVertex (innerProductSign h), columnSwapMatrix h v w * g v * g w =
      (1 / 2) * (if v.s = w.s then (1 + (-1) * (signValue v.b * signValue w.b)) *
        (g v * g w) else 0) := by
    intro v w
    simp only [columnSwapMatrix, signValue_mul_eq]
    by_cases hs : v.s = w.s <;> by_cases hb : v.b = w.b <;> simp [hs, hb]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [sum_sum_ite_fibre (fun v => v.s) (fun v => signValue v.b) g (-1)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_ite_eq_sum_sum (fun v => v.s) (fun v => v.r) g s,
    sum_ite_eq_sum_sum (fun v => v.s) (fun v => v.r) (fun v => signValue v.b * g v) s]
  have hcell : ∀ r, ∑ v : SignVertex (innerProductSign h),
      (if (v.s, v.r) = (s, r) then signValue v.b * g v else 0) =
        character r s * cellSignSum g r s := by
    intro r
    rw [cellSignSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.r = r ∧ v.s = s
    · obtain ⟨hr, hs⟩ := hv
      rw [ite_eq_left (show (v.s, v.r) = (s, r) from Prod.ext hs hr),
        ite_eq_left (show (v.r, v.s) = (r, s) from Prod.ext hr hs), signValue_b, hr, hs]
      ring
    · have h1 : ¬ (v.s, v.r) = (s, r) := fun e => hv ⟨(Prod.mk.inj e).2, (Prod.mk.inj e).1⟩
      have h2 : ¬ (v.r, v.s) = (r, s) := fun e => hv ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  have hcell' : ∀ r, ∑ v : SignVertex (innerProductSign h),
      (if (v.s, v.r) = (s, r) then g v else 0) = cellSum g r s := by
    intro r
    refine Finset.sum_congr rfl fun v _ => ?_
    have : ((v.s, v.r) = (s, r)) ↔ ((v.r, v.s) = (r, s)) := by
      simp only [Prod.mk.injEq]
      exact and_comm
    simp only [this]
  simp only [hcell, hcell']
  ring

theorem quad_cellSwap (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, ∑ w, cellSwapMatrix h v w * g v * g w =
      (1 / 2) * ∑ r, ∑ s, (cellSum g r s ^ 2 - cellSignSum g r s ^ 2) := by
  have hpt : ∀ v w : SignVertex (innerProductSign h), cellSwapMatrix h v w * g v * g w =
      (1 / 2) * (if (v.r, v.s) = (w.r, w.s) then
        (1 + (-1) * (signValue v.a * signValue w.a)) * (g v * g w) else 0) := by
    intro v w
    simp only [cellSwapMatrix, signValue_mul_eq, Prod.mk.injEq]
    by_cases hr : v.r = w.r <;> by_cases hs : v.s = w.s <;> by_cases ha : v.a = w.a <;>
      simp [hr, hs, ha]; ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [sum_sum_ite_fibre (fun v => (v.r, v.s)) (fun v => signValue v.a) g (-1),
    Fintype.sum_prod_type]
  simp only [cellSum, cellSignSum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem sum_sq_eq_cell (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, g v ^ 2 = (1 / 2) * ∑ r, ∑ s, (cellSum g r s ^ 2 + cellSignSum g r s ^ 2) := by
  have hpt : ∀ v w : SignVertex (innerProductSign h),
      (if (v.r, v.s) = (w.r, w.s) then (1 + 1 * (signValue v.a * signValue w.a)) *
        (g v * g w) else 0) = if v = w then 2 * g v ^ 2 else 0 := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true, signValue_mul_self]
      ring
    · rw [ite_eq_right hvw]
      by_cases hc : (v.r, v.s) = (w.r, w.s)
      · rw [ite_eq_left hc]
        obtain ⟨hr, hs⟩ := Prod.mk.inj hc
        have ha : v.a ≠ w.a := fun ha => hvw (SignVertex.eq_of_r_s_a hr hs ha)
        rw [signValue_mul_eq, ite_eq_right ha]
        ring
      · rw [ite_eq_right hc]
  have h1 := sum_sum_ite_fibre (fun v : SignVertex (innerProductSign h) => (v.r, v.s))
    (fun v => signValue v.a) g 1
  have h2 : ∑ v : SignVertex (innerProductSign h), ∑ w : SignVertex (innerProductSign h),
      (if (v.r, v.s) = (w.r, w.s) then (1 + 1 * (signValue v.a * signValue w.a)) *
        (g v * g w) else 0) = 2 * ∑ v, g v ^ 2 := by
    simp only [hpt, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  have h3 : ∑ k : (Fin h → ZMod 2) × (Fin h → ZMod 2),
      ((∑ v : SignVertex (innerProductSign h), if (v.r, v.s) = k then g v else 0) ^ 2 +
        1 * (∑ v : SignVertex (innerProductSign h),
          if (v.r, v.s) = k then signValue v.a * g v else 0) ^ 2) =
      ∑ r, ∑ s, (cellSum g r s ^ 2 + cellSignSum g r s ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [cellSum, cellSignSum, one_mul]
  linarith [h1, h2, h3]

theorem sum_eq_cell (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, g v = ∑ r, ∑ s, cellSum g r s := by
  have h1 : ∑ v, g v = ∑ r, ∑ v : SignVertex (innerProductSign h),
      (if v.r = r then g v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_ite_eq_sum_sum (fun v => v.r) (fun v => v.s) g r]
  rfl

noncomputable def thetaUpperMatrix (h : ℕ) :
    Matrix (SignVertex (innerProductSign h)) (SignVertex (innerProductSign h)) ℝ :=
  fun v w => 1 - 2 ^ h * rowSwapMatrix h v w - 2 ^ h * columnSwapMatrix h v w +
    (2 ^ h / 2 * (2 ^ h + Real.sqrt (2 ^ h))) * cellSwapMatrix h v w

theorem card_cells (h : ℕ) : (Fintype.card (Fin h → ZMod 2) : ℝ) = 2 ^ h := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  ring

theorem quad_thetaUpperMatrix_le (g : SignVertex (innerProductSign h) → ℝ) :
    ∑ v, ∑ w, thetaUpperMatrix h v w * g v * g w ≤
      (2 ^ h / 2 * (2 ^ h + Real.sqrt (2 ^ h))) * ∑ v, g v ^ 2 := by
  have hpt : ∀ v w, thetaUpperMatrix h v w * g v * g w = g v * g w -
      2 ^ h * (rowSwapMatrix h v w * g v * g w) -
      2 ^ h * (columnSwapMatrix h v w * g v * g w) +
      (2 ^ h / 2 * (2 ^ h + Real.sqrt (2 ^ h))) * (cellSwapMatrix h v w * g v * g w) := by
    intro v w
    simp only [thetaUpperMatrix]
    ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, quad_rowSwap, quad_columnSwap, quad_cellSwap, sum_sq_eq_cell,
    sum_eq_cell]
  have hkey := sum_sq_add_sum_sq_le (cellSignSum g)
  have hcs1 : (∑ r, ∑ s, cellSum g r s) ^ 2 ≤ 2 ^ h * ∑ r, (∑ s, cellSum g r s) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r => ∑ s, cellSum g r s)
    rwa [Finset.card_univ, card_cells] at this
  have hcs2 : (∑ r, ∑ s, cellSum g r s) ^ 2 ≤ 2 ^ h * ∑ s, (∑ r, cellSum g r s) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => ∑ r, cellSum g r s)
    rw [Finset.card_univ, card_cells] at this
    rwa [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  set A := ∑ r, ∑ s, cellSum g r s
  set P1 := ∑ r, (∑ s, cellSum g r s) ^ 2
  set Q1 := ∑ r, (∑ s, cellSignSum g r s) ^ 2
  set P2 := ∑ s, (∑ r, cellSum g r s) ^ 2
  set Q2 := ∑ s, (∑ r, character r s * cellSignSum g r s) ^ 2
  set PP := ∑ r, ∑ s, cellSum g r s ^ 2
  set QQ := ∑ r, ∑ s, cellSignSum g r s ^ 2
  set N : ℝ := 2 ^ h
  have hN : 0 ≤ N := by positivity
  have hfin : 0 ≤ (N / 2 * P1 + N / 2 * P2 - A * A) +
      N / 2 * ((N + Real.sqrt N) * QQ - (Q1 + Q2)) := by
    refine add_nonneg ?_ (mul_nonneg (by positivity) (by linarith))
    linarith [hcs1, hcs2]
  linarith [hfin]

end InnerProductGraph

end B0114
