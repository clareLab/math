module

public import B0180.Lattice.HeightScan
public import B0180.Center.Coords
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def heightRadius (i : ℕ) := 2 ^ (i + 1) * cl Λ i

open Classical in
noncomputable def heightValue (i : ℕ) (w : Fin d → ℤ) : ℤ :=
  if w ∈ Hs Λ (i + 1) then scaledLam Λ i w else 0

noncomputable def heightNum (i : ℕ) := scaledLam Λ i (hv Λ i)

variable {Λ} {i : ℕ}

omit [NeZero d] in
theorem heightRadius_le {r : ℕ} (hi : i < lev Λ (2 * r)) :
    heightRadius Λ i ≤ kRho d * r := by
  have hd := hi.trans_le (lev_le_d Λ (2 * r))
  have h : 2 ^ d ≤ c0B d := by
    unfold c0B
    exact Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ 2 ^ d * (2 * r) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hd) (out_of_lt_lev Λ hi).2
    _ = 2 ^ d * 2 * r := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold kRho; omega)

theorem ht_eq_heightNum (ho : Out Λ (Wc Λ i)) :
    ht Λ i = (heightNum Λ i : ℚ) / (elimDen (cv Λ) i : ℚ) ^ 2 :=
  (hv_spec ho).2.1.symm.trans (lam_eq_scaledLam ho _)

theorem heightNum_pos (ho : Out Λ (Wc Λ i)) : 0 < heightNum Λ i := by
  have h := ht_pos ho
  have hD : (elimDen (cv Λ) i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero_of_out ho
  rw [ht_eq_heightNum ho] at h
  exact_mod_cast (div_pos_iff_of_pos_right (show (0 : ℚ) < (elimDen (cv Λ) i : ℚ) ^ 2 by
    positivity)).1 h

theorem heightValue_hv (ho : Out Λ (Wc Λ i)) :
    heightValue Λ i (hv Λ i) = heightNum Λ i := by
  unfold heightValue
  rw [ite_eq_left (hv_spec ho).1]
  rfl

theorem heightNum_eq_of_minimum (ho : Out Λ (Wc Λ i)) {a : ℤ}
    (h : ∀ z : ℤ, 0 < a ∧ a ≤ z ↔
      ∃ w ∈ box (heightRadius Λ i), 0 < heightValue Λ i w ∧ heightValue Λ i w ≤ z) :
    a = heightNum Λ i := by
  have ha := ((h (heightNum Λ i)).2
    ⟨hv Λ i, mem_box.2 (hv_spec ho).2.2, by rw [heightValue_hv ho]; exact heightNum_pos ho,
      (heightValue_hv ho).le⟩).1
  obtain ⟨w, hw, hp, hw'⟩ := (h a).1 ⟨ha, le_rfl⟩
  have hmem : w ∈ Hs Λ (i + 1) := by
    by_contra hn
    unfold heightValue at hp
    rw [ite_eq_right hn] at hp
    exact lt_irrefl _ hp
  unfold heightValue at hp hw'
  rw [ite_eq_left hmem] at hp hw'
  have hmin : ∀ u ∈ Hs Λ (i + 1), nrm u ≤ 2 ^ (i + 1) * cl Λ i →
      0 < scaledLam Λ i u → a ≤ scaledLam Λ i u := by
    intro u hu hn hs
    refine ((h _).2 ⟨u, mem_box.2 hn, ?_, ?_⟩).2
    · unfold heightValue
      rw [ite_eq_left hu]
      exact hs
    · unfold heightValue
      rw [ite_eq_left hu]
  have hht := ht_eq_of ho hmem hp fun u hu hn hs => hw'.trans (hmin u hu hn hs)
  have he := (ht_eq_heightNum ho).symm.trans hht
  have hD : (elimDen (cv Λ) i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero_of_out ho
  rw [div_left_inj₀ (pow_ne_zero 2 hD)] at he
  have he' : heightNum Λ i = scaledLam Λ i w := by exact_mod_cast he
  exact (le_antisymm (hmin w hmem (mem_box.1 hw) hp) hw').trans he'.symm

theorem hv_eq_min_heightValue (ho : Out Λ (Wc Λ i)) :
    hv Λ i = minNormLex (fun w => heightValue Λ i w = heightNum Λ i ∧
      nrm w ≤ heightRadius Λ i) := by
  refine (hv_eq_of (h₀ := hv Λ i) ho (ht_eq_heightNum ho)).trans ?_
  congr 1
  funext w
  apply propext
  change (w ∈ Hs Λ (i + 1) ∧ scaledLam Λ i w = heightNum Λ i ∧ nrm w ≤ heightRadius Λ i) ↔ _
  by_cases hw : w ∈ Hs Λ (i + 1)
  · simp [heightValue, hw]
  · simp [heightValue, hw, (heightNum_pos ho).ne]

end B0180
