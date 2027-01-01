module

public import B0199.Moment.Cube.TableDecides
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.List.GetD

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

theorem window_inl (m : ℕ) (i : Fin (m - 2)) (b : ℝ) :
    window m (.inl i) b =
      (b ^ (0.35 : ℝ) + i * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / (m - 2 : ℕ)),
        b ^ (0.35 : ℝ) + (i + 1) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / (m - 2 : ℕ))) := by
  simp [window, windowList, List.getD_eq_getElem?_getD, List.getElem?_append_left, i.2]

theorem window_posA (m : ℕ) (b : ℝ) : window m (posA m) b = (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ)) := by
  simp [window, windowList, posA, List.getD_eq_getElem?_getD]

theorem window_posB (m : ℕ) (b : ℝ) : window m (posB m) b = (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ)) := by
  simp [window, windowList, posB, List.getD_eq_getElem?_getD]

theorem window_mem (m : ℕ) (s : Position m) : window m s ∈ windowList m := by
  have hlen : (windowList m).length = m - 2 + 2 := by simp [windowList]
  unfold window
  rcases s with i | j
  · change (windowList m).getD (i : ℕ) (fun _ => (0, 0)) ∈ windowList m
    rw [List.getD_eq_getElem (l := windowList m) (hn := by rw [hlen]; omega)]
    exact List.getElem_mem _
  · change (windowList m).getD (m - 2 + (j : ℕ)) (fun _ => (0, 0)) ∈ windowList m
    rw [List.getD_eq_getElem (l := windowList m) (hn := by rw [hlen]; omega)]
    exact List.getElem_mem _

theorem one_lt_of_windows {m : ℕ} (hm : 3 ≤ m) {b : ℝ}
    (h0 : (window m (.inl ⟨0, by omega⟩) b).1 < (window m (.inl ⟨0, by omega⟩) b).2)
    (hA : (window m (posA m) b).1 < (window m (posA m) b).2) : 1 < b := by
  rw [window_inl] at h0
  rw [window_posA] at hA
  have hm2 : (0 : ℝ) < ((m - 2 : ℕ) : ℝ) := by
    have : 0 < m - 2 := by omega
    exact_mod_cast this
  have h1 : b ^ (0.35 : ℝ) < b ^ (0.45 : ℝ) := by
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at h0
    have h2 := lt_of_add_lt_add_left (a := b ^ (0.35 : ℝ)) (by linarith : b ^ (0.35 : ℝ) + 0 <
      b ^ (0.35 : ℝ) + (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ))
    have h3 := (div_pos_iff_of_pos_right hm2).mp h2
    linarith
  rcases lt_trichotomy b 0 with hb | hb | hb
  · exfalso
    rw [Real.rpow_def_of_neg hb, Real.rpow_def_of_neg hb] at h1 hA
    set L := Real.log b
    have hπ := Real.pi_pos
    have c1 : Real.cos ((0.45 : ℝ) * Real.pi) < Real.cos ((0.35 : ℝ) * Real.pi) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    have c2 : 0 < Real.cos ((0.45 : ℝ) * Real.pi) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
    have c3 : Real.cos ((0.76 : ℝ) * Real.pi) < Real.cos ((0.72 : ℝ) * Real.pi) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
    have c4 : Real.cos ((0.76 : ℝ) * Real.pi) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
    have hL : 0 < L := by
      by_contra hL
      replace hL := le_of_not_gt hL
      have e1 : Real.exp (L * 0.45) ≤ Real.exp (L * 0.35) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have e2 : 0 < Real.exp (L * 0.35) := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_right e1 c2.le]
    have e1 : Real.exp (L * 0.72) ≤ Real.exp (L * 0.76) := Real.exp_le_exp.mpr (by nlinarith)
    have e2 : 0 < Real.exp (L * 0.72) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonpos_right e1 c4.le]
  · subst hb
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)] at h1
    exact absurd h1 (lt_irrefl 0)
  · by_contra hb1
    replace hb1 := le_of_not_gt hb1
    have := Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num : (0.35 : ℝ) ≤ 0.45)
    linarith

theorem window_inr_zero (m : ℕ) (b : ℝ) :
    window m (.inr (⟨0, by norm_num⟩ : Fin 2)) b = (b ^ (0.72 : ℝ), b ^ (0.76 : ℝ)) :=
  window_posA m b

theorem window_inr_one (m : ℕ) (b : ℝ) :
    window m (.inr (⟨1, by norm_num⟩ : Fin 2)) b = (b ^ (0.84 : ℝ), b ^ (0.9 : ℝ)) :=
  window_posB m b

theorem window_inl_bounds {m : ℕ} {b : ℝ} (hb : 1 < b) (i : Fin (m - 2)) {t : ℝ}
    (h : (window m (.inl i) b).1 ≤ t ∧ t < (window m (.inl i) b).2) :
    b ^ (0.35 : ℝ) ≤ t ∧ t < b ^ (0.45 : ℝ) ∧
      (i : ℝ) * ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ)) ≤ t - b ^ (0.35 : ℝ) ∧
      t - b ^ (0.35 : ℝ) < ((i : ℝ) + 1) *
        ((b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ)) := by
  rw [window_inl] at h
  obtain ⟨h1, h2⟩ := h
  have a1 : b ^ (0.35 : ℝ) < b ^ (0.45 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have hpos : 0 < ((m - 2 : ℕ) : ℝ) := by
    have : 0 < m - 2 := lt_of_le_of_lt (Nat.zero_le _) i.2
    exact_mod_cast this
  have hi : ((i : ℕ) : ℝ) + 1 ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast i.2
  set δ := (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (by linarith) hpos.le
  have e : ((m - 2 : ℕ) : ℝ) * δ = b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ) := by
    rw [hδ]
    field_simp
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

theorem window_disjoint {m : ℕ} {b : ℝ} (hb : 1 < b) {s s' : Position m} {t : ℝ}
    (h : (window m s b).1 ≤ t ∧ t < (window m s b).2)
    (h' : (window m s' b).1 ≤ t ∧ t < (window m s' b).2) : s = s' := by
  have a2 : b ^ (0.45 : ℝ) < b ^ (0.72 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have a3 : b ^ (0.76 : ℝ) < b ^ (0.84 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  have a4 : b ^ (0.72 : ℝ) < b ^ (0.84 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
  rcases s with i | ⟨_ | _ | j, hj⟩ <;> rcases s' with i' | ⟨_ | _ | j', hj'⟩
  · congr 1
    obtain ⟨-, -, k1, k2⟩ := window_inl_bounds hb i h
    obtain ⟨-, -, k1', k2'⟩ := window_inl_bounds hb i' h'
    have hpos : 0 < ((m - 2 : ℕ) : ℝ) := by
      have : 0 < m - 2 := lt_of_le_of_lt (Nat.zero_le _) i.2
      exact_mod_cast this
    have a1 : b ^ (0.35 : ℝ) < b ^ (0.45 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num)
    have hδ : 0 < (b ^ (0.45 : ℝ) - b ^ (0.35 : ℝ)) / ((m - 2 : ℕ) : ℝ) :=
      div_pos (by linarith) hpos
    apply Fin.ext
    have c1 : ((i : ℕ) : ℝ) < ((i' : ℕ) : ℝ) + 1 := by
      by_contra hc
      have hc := le_of_not_gt hc
      nlinarith
    have c2 : ((i' : ℕ) : ℝ) < ((i : ℕ) : ℝ) + 1 := by
      by_contra hc
      have hc := le_of_not_gt hc
      nlinarith
    have c1' : (i : ℕ) < (i' : ℕ) + 1 := by exact_mod_cast c1
    have c2' : (i' : ℕ) < (i : ℕ) + 1 := by exact_mod_cast c2
    omega
  · exfalso
    obtain ⟨-, k, -, -⟩ := window_inl_bounds hb i h
    rw [window_inr_zero] at h'
    linarith [h'.1]
  · exfalso
    obtain ⟨-, k, -, -⟩ := window_inl_bounds hb i h
    rw [window_inr_one] at h'
    linarith [h'.1]
  · omega
  · exfalso
    obtain ⟨-, k, -, -⟩ := window_inl_bounds hb i' h'
    rw [window_inr_zero] at h
    linarith [h.1]
  · rfl
  · exfalso
    rw [window_inr_zero] at h
    rw [window_inr_one] at h'
    linarith [h.2, h'.1]
  · omega
  · exfalso
    obtain ⟨-, k, -, -⟩ := window_inl_bounds hb i' h'
    rw [window_inr_one] at h
    linarith [h.1]
  · exfalso
    rw [window_inr_one] at h
    rw [window_inr_zero] at h'
    linarith [h'.2, h.1]
  · rfl
  · omega
  · omega
  · omega
  · omega
  · omega

end B0199.Moment.Cube
