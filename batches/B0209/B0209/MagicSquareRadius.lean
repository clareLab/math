module

public import B0209.PowerTraceWitness

@[expose] public section

noncomputable section

namespace B0209

open B0189 B0189.Statements B0189.MagicSquare Matrix
open scoped ComplexOrder

theorem rpow_inv_one_sub_lower {q x : ℝ} (hq : 0 < q) (hx1 : x < 1) :
    1 + q * x ≤ (1 - x)⁻¹ ^ q := by
  have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr (by linarith)
  rw [Real.rpow_def_of_pos hpos]
  have hlog : x ≤ Real.log (1 - x)⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)
    linarith
  have h1 := Real.add_one_le_exp (Real.log (1 - x)⁻¹ * q)
  nlinarith

theorem rpow_inv_one_sub_upper {q x : ℝ} (hq : 0 < q) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 40)
    (hqx : q * x ≤ 1 / 40) : (1 - x)⁻¹ ^ q ≤ 1 + 1600 / 1521 * (q * x) := by
  have h1 : 0 < 1 - x := by linarith
  have hpos : 0 < (1 - x)⁻¹ := inv_pos.mpr h1
  rw [Real.rpow_def_of_pos hpos]
  have hL0 : x ≤ Real.log (1 - x)⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_le_sub_one_of_pos h1
    linarith
  have hL : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos hpos
  have hinv : (1 - x)⁻¹ ≤ 1 + 40 / 39 * x := by
    rw [inv_eq_one_div, div_le_iff₀ h1]
    nlinarith
  have hu0 : 0 ≤ Real.log (1 - x)⁻¹ * q := mul_nonneg (by linarith) hq.le
  have hu : Real.log (1 - x)⁻¹ * q ≤ 40 / 39 * (q * x) := by nlinarith
  have hu1 : Real.log (1 - x)⁻¹ * q ≤ 1 / 39 := by linarith
  have hb := Real.abs_exp_sub_one_sub_id_le
    (show |Real.log (1 - x)⁻¹ * q| ≤ 1 by rw [abs_of_nonneg hu0]; linarith)
  have hb' := (abs_le.mp hb).2
  have hu2 : (Real.log (1 - x)⁻¹ * q) ^ 2 ≤ Real.log (1 - x)⁻¹ * q / 39 := by nlinarith
  linarith

theorem SquareWitness.congr {q κ κ' : ℝ} {β β' : SquareOutcome → ℝ} (h : SquareWitness q κ β)
    (hκ : κ = κ') (hb : ∀ s, β' s ≤ β s) : SquareWitness q κ' β' := by
  subst hκ
  exact h.mono hb

theorem sum_ite_const {n : ℕ} (K : Fin n → Bool) (w : ℝ) :
    (∑ i, if K i = true then w else 0) =
      ((Finset.univ.filter fun i => K i = true).card : ℝ) * w := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

def typeOneSet (i : Fin 8) (s : SquareOutcome) : Bool :=
  decide (s = (0, false, false)) ||
    decide (s = (if 4 ≤ i.val then 2 else 1, decide (2 ≤ i.val % 4), decide (i.val % 2 = 1))) ||
    decide (s = (3, false, decide (2 ≤ i.val % 4))) ||
    decide (s = (4, false, decide (i.val % 2 = 1))) ||
    decide (s = (5, false, if 4 ≤ i.val then !(xor (decide (2 ≤ i.val % 4))
      (decide (i.val % 2 = 1))) else xor (decide (2 ≤ i.val % 4)) (decide (i.val % 2 = 1))))

def typeTwoSet (i : Fin 12) (s : SquareOutcome) : Bool :=
  let σ := decide (2 ≤ i.val % 4)
  let τ := decide (i.val % 2 = 1)
  decide (s = (0, false, false)) ||
    (if i.val / 4 = 0 then
      decide (s = (1, xor σ τ, σ)) || decide (s = (2, xor σ (!τ), σ)) ||
        decide (s = (4, false, σ)) || decide (s = (5, false, τ))
    else if i.val / 4 = 1 then
      decide (s = (1, σ, xor σ τ)) || decide (s = (2, σ, xor σ (!τ))) ||
        decide (s = (3, false, σ)) || decide (s = (5, false, τ))
    else
      decide (s = (1, σ, τ)) || decide (s = (2, σ, τ)) ||
        decide (s = (3, false, σ)) || decide (s = (4, false, τ)))

theorem typeOne_compatible : ∀ (i : Fin 8) (s t : SquareOutcome), typeOneSet i s = true →
    typeOneSet i t = true → squareConfusable s t := by decide +kernel

theorem typeTwo_compatible : ∀ (i : Fin 12) (s t : SquareOutcome), typeTwoSet i s = true →
    typeTwoSet i t = true → squareConfusable s t := by decide +kernel

def oneCount (j : ℕ) : ℕ := if j = 4 then 8 else if j = 1 then 1 else if j = 2 then 4 else 0

def twoCount (j : ℕ) : ℕ := if j = 4 then 12 else if j = 1 then 3 else if j = 2 then 4 else 0

theorem typeOne_count : ∀ s : SquareOutcome,
    (Finset.univ.filter fun i => typeOneSet i s = true).card = oneCount (overlap s) := by
  decide +kernel

theorem typeTwo_count : ∀ s : SquareOutcome,
    (Finset.univ.filter fun i => typeTwoSet i s = true).card = twoCount (overlap s) := by
  decide +kernel

theorem overlap_cases : ∀ s : SquareOutcome,
    overlap s = 0 ∨ overlap s = 1 ∨ overlap s = 2 ∨ overlap s = 4 := by decide +kernel

theorem projection_isStarProjection (x : SquareCopy) : IsStarProjection (projection x) := by
  obtain ⟨s, i⟩ := x
  refine ⟨?_, (projection_positive _).isHermitian⟩
  change projection ⟨s, i⟩ * projection ⟨s, i⟩ = projection ⟨s, i⟩
  rw [projection_mul]
  simp

theorem magic_clone_membership {G : Graph} (hG : IsCloneGraph G squareMultiplicity) {q κ : ℝ}
    {V : SquareOutcome → ℝ} (hq : 0 < q) (hκ : 0 < κ) (hw : SquareWitness q κ V)
    (hV : ∀ s, (squareMultiplicity s : ℝ) ≤ V s) : κ ∈ powerTraceValues q G.rel := by
  refine clone_witness hG (N := size) (by decide) projection projection_isStarProjection
    (fun s k l hkl => by rw [projection_mul]; simp [hkl]) (fun x => ?_) hq hκ hκ.le hw
    (fun s _ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hV s) hκ.le)
  rw [projection_trace, Complex.natCast_re, ← size_eq x.1]
  push_cast
  ring

theorem min_eq_forty_mul {q : ℝ} (hq : 0 < q) : min 1 q = 40 * (q * (min 1 q⁻¹ / 40)) := by
  rcases le_total q 1 with h | h
  · rw [min_eq_right h, min_eq_left (one_le_inv₀ hq |>.mpr h)]
    ring
  · rw [min_eq_left h, min_eq_right (inv_le_one_of_one_le₀ h)]
    field_simp

theorem magic_radius_upper {G : Graph} (hG : IsCloneGraph G squareMultiplicity) {a : ℝ}
    (ha : 1 < a) : petzRenyiRadius a G ≤ 241 - min 1 (a - 1)⁻¹ / 4 := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨q, hqd⟩ : ∃ q, q = (a - 1)⁻¹ := ⟨_, rfl⟩
  rw [← hqd] at hq ⊢
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = min 1 q⁻¹ / 40 := ⟨_, rfl⟩
  have hmin : min 1 q = 40 * (q * δ) := by rw [hδd]; exact min_eq_forty_mul hq
  have hδ0 : 0 < δ := by rw [hδd]; exact div_pos (lt_min one_pos (inv_pos.mpr hq)) (by norm_num)
  have hδ1 : δ ≤ 1 / 40 := by rw [hδd]; linarith [min_le_left 1 q⁻¹]
  have hη1 : q * δ ≤ 1 / 40 := by
    have := min_le_left 1 q
    linarith
  have hη0 : 0 < q * δ := mul_pos hq hδ0
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ j, A j = (1 - (j : ℝ) * δ / 4)⁻¹ ^ q := ⟨_, fun _ => rfl⟩
  have hx : ∀ j : ℕ, j ≤ 4 → 0 ≤ (j : ℝ) * δ / 4 ∧ (j : ℝ) * δ / 4 ≤ δ := fun j hj => by
    have hj' : (j : ℝ) ≤ 4 := by exact_mod_cast hj
    constructor
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) hδ0.le) (by norm_num)
    · nlinarith
  have hlo : ∀ j : ℕ, j ≤ 4 → 1 + q * ((j : ℝ) * δ / 4) ≤ A j := fun j hj => by
    rw [hA]
    exact rpow_inv_one_sub_lower hq (by linarith [(hx j hj).2])
  have hhi : ∀ j : ℕ, j ≤ 4 → A j ≤ 1 + 1600 / 1521 * (q * ((j : ℝ) * δ / 4)) := fun j hj => by
    rw [hA]
    exact rpow_inv_one_sub_upper hq (hx j hj).1 (by linarith [(hx j hj).2])
      (le_trans (mul_le_mul_of_nonneg_left (hx j hj).2 hq.le) hη1)
  have hA0 : A 0 = 1 := by simp [hA]
  have l1 := hlo 1 (by norm_num)
  have u1 := hhi 1 (by norm_num)
  have l2 := hlo 2 (by norm_num)
  have u2 := hhi 2 (by norm_num)
  have l4 := hlo 4 (by norm_num)
  have u4 := hhi 4 (by norm_num)
  norm_num at l1 u1 l2 u2 l4 u4
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 3 * (61 - 59 * A 2) - 4 * (60 - 59 * A 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 6 * (60 - 59 * A 1) - 3 / 2 * (61 - 59 * A 2) := ⟨_, rfl⟩
  have hαp : 0 < α := by rw [hα]; nlinarith
  have hβp : 0 < β := by rw [hβ]; nlinarith
  have hA4 : (1 - δ)⁻¹ ^ q = A 4 := by
    rw [hA]
    congr 2
    push_cast
    ring
  have hW := ((tilted_witness hδ0.le (by linarith) hq).smul hq (by norm_num : (0 : ℝ) < 59)).add
    ((classical_witness hq (fun _ : Fin 8 => α / 8) (fun _ => div_pos hαp (by norm_num))
      typeOneSet typeOne_compatible).add
    (classical_witness hq (fun _ : Fin 12 => β / 12) (fun _ => div_pos hβp (by norm_num))
      typeTwoSet typeTwo_compatible))
  have hW' := hW.congr (κ' := 59 * (A 4 + 3) + α + β) (by
      rw [hA4]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring)
    (β' := fun s => 59 * A (overlap s) + (oneCount (overlap s) * (α / 8) +
      twoCount (overlap s) * (β / 12))) (fun s => by
      rw [sum_ite_const, sum_ite_const, typeOne_count, typeTwo_count, ← hA])
  have hκ : 0 < 59 * (A 4 + 3) + α + β := by linarith
  have hmem := magic_clone_membership hG hq hκ hW' (fun s => by
    rw [multiplicity_eq]
    push_cast
    rcases overlap_cases s with h | h | h | h <;> rw [h] <;>
      norm_num [oneCount, twoCount, hA0] <;> linarith)
  refine (radius_le_of_mem ha (by rw [← hqd]; exact hmem)).trans ?_
  rw [hmin]
  linarith

end B0209
