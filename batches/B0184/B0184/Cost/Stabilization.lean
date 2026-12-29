module

public import B0184.Cost.Power
public import Mathlib.Analysis.Subadditive

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

variable {A B : Type}

theorem rate_nonneg (P : Table A B) (n : ℕ) : 0 ≤ rate P n :=
  div_nonneg (T_nonneg _) (Nat.cast_nonneg n)

theorem bddBelow_rate (P : Table A B) : BddBelow (Set.range fun n : ℕ => rate P (n + 1)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact rate_nonneg P _⟩

theorem Tinf_nonneg (P : Table A B) : 0 ≤ Tinf P :=
  le_ciInf fun n => rate_nonneg P (n + 1)

theorem Tinf_le_rate (P : Table A B) {n : ℕ} (hn : 0 < n) : Tinf P ≤ rate P n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add]
  exact ciInf_le (bddBelow_rate P) m

theorem le_Tinf (P : Table A B) {c : ℝ} (h : ∀ n : ℕ, 0 < n → c ≤ rate P n) : c ≤ Tinf P :=
  le_ciInf fun n => h (n + 1) n.succ_pos

theorem Tinf_le_T (P : Table A B) : Tinf P ≤ T P := by
  have h := Tinf_le_rate P one_pos
  rwa [rate, T_power_one, Nat.cast_one, div_one] at h

variable [Fintype A] [Fintype B]

theorem tendsto_rate {P : Table A B} (hP : IsLaw P) :
    Tendsto (rate P) atTop (𝓝 (Tinf P)) := by
  have hs : Subadditive (fun n => T (power P n)) := fun m n => T_power_add hP m n
  have hb : BddBelow (Set.range fun n => T (power P n) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact rate_nonneg P n⟩
  have h := hs.tendsto_lim hb
  have e : hs.lim = Tinf P := by
    rw [Subadditive.lim, Tinf, iInf]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m + 1, Nat.le_add_left 1 m, rfl⟩
  rw [e] at h
  exact h

theorem isLUB_deficitRate {P : Table A B} :
    IsLUB (Set.range fun n : ℕ => deficitRate P (n + 1)) (deficitLimit P) := by
  constructor
  · rintro _ ⟨n, rfl⟩
    have := Tinf_le_rate P n.succ_pos
    simp only [deficitRate, deficitLimit]
    linarith
  · intro b hb
    have h : M P - b ≤ Tinf P := le_Tinf P fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have := hb ⟨m, rfl⟩
      simp only [deficitRate] at this
      linarith
    simp only [deficitLimit]
    linarith

theorem M_le_E_add_Tinf {P : Table A B} (hP : IsLaw P) : M P ≤ E P + Tinf P := by
  have h : M P - E P ≤ Tinf P := le_Tinf P fun n hn => by
    have h1 := E_add_T_power hP n
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [rate, le_div_iff₀ hn']
    linarith
  linarith

end B0184
