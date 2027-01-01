module

public import B0184.Length.Lower
public import B0184.Region.Fiber

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem E_le_conditional {A B : Type} [Fintype A] [Fintype B] {P : Table A B} (hP : IsLaw P) :
    E P ≤ entropy P id - hY P := by
  let r := Extension.ofRecords P P hP Prod.fst Prod.snd Prod.fst (fun _ => ()) (law_pair_self P)
  refine (E_le r).trans ?_
  unfold r
  rw [Extension.ofRecords_costE, costEOf,
    condMutualInfo_eq_zero_of_left hP.1 Prod.fst Prod.snd Prod.fst (fun _ _ h => h),
    condMutualInfo, hY]
  rw [entropy_congr hP.1 (f := fun z => (z.1, z.1, z.2)) (g := id)
    (fun z w _ _ => by simp [Prod.ext_iff])]
  change 0 + (entropy P id + entropy P id - entropy P Prod.snd - entropy P id) + 0 ≤ _
  linarith

theorem entropy_bounds (he : 0 < ε) (h1 : ε < 1) :
    E (erasure ε) ≤ entropy (erasure ε) id - hY (erasure ε) ∧
    entropy (erasure ε) id - hY (erasure ε) ≤ binEntropy ε ∧
    binEntropy ε ≤ ε * (logScale ε + 1) := by
  have hp := isLaw_erasure he.le h1.le
  let F : Bool × Bool → Bool := fun z => z.1 == z.2
  have e : entropy (erasure ε) F = binEntropy ε := by
    rw [Alphabet.H_law, Alphabet.H, Fintype.sum_bool,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have e1 : law (erasure ε) F true = ε := by
      simp [law_def, sum_filter, Fintype.sum_prod_type, F, erasure]
    have e0 : law (erasure ε) F false = 1 - ε := by
      simp [law_def, sum_filter, Fintype.sum_prod_type, F, erasure]
    rw [e1, e0]
  have h := entropy_pair_le hp F Prod.snd
  rw [e, entropy_congr hp.1 (f := fun z => (F z, z.2)) (g := id)
    (fun ⟨x, y⟩ ⟨u, v⟩ _ _ => by
      cases x <;> cases y <;> cases u <;> cases v <;> simp [F])] at h
  have hu := E_le_conditional hp
  refine ⟨hu, ?_, ?_⟩
  · unfold hY
    linarith
  unfold hY at hu
  unfold logScale
  linarith [binEntropy_le h1]

theorem E_le_binary (he : 0 < ε) (h1 : ε < 1) :
    E (erasure ε) ≤ ε * (logScale ε + 1) := by
  obtain ⟨h, h', h''⟩ := entropy_bounds he h1
  exact h.trans (h'.trans h'')

theorem deficit_nonneg (he : 0 < ε) (h1 : ε < 1) : 0 ≤ erasureDeficit ε 1 := by
  obtain ⟨r, _, _, hr⟩ := Alphabet.exists_zero he h1
  exact hr.ge.trans (deficit_le_one he h1 r)

theorem T_repeat (he : 0 < ε) (h1 : ε < 1) (k n : ℕ) :
    T (power (erasure ε) (n * k)) ≤ n * T (power (erasure ε) k) := by
  have hp := isLaw_erasure he.le h1.le
  induction n with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    refine le_trans (congrArg (fun n => T (power (erasure ε) n)) (Nat.zero_mul k)).le ?_
    have h := T_le (Extension.base _ (isLaw_power hp 0))
    rw [Extension.base, Extension.ofRecords_costT] at h
    simp only [costTOf, mutualInfo, condMutualInfo,
      entropy_subsingleton (isLaw_power hp 0)] at h
    linarith
  | succ n ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    exact (T_power_add hp _ _).trans (add_le_add_left ih _)

theorem single_le (he : 0 < ε) (h1 : ε < 1) (hm : 0 < m) :
    erasureDeficit ε 1 ≤ erasureDeficit ε m := by
  have ht := T_repeat he h1 1 m
  rw [Nat.mul_one, T_power_one] at ht
  rw [erasureDeficit_one, erasureDeficit, deficitRate, rate]
  exact sub_le_sub_left ((div_le_iff₀' (Nat.cast_pos.mpr hm)).mpr ht) _

theorem short_bounds (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hr : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    max (log (logScale ε) - 15) (log (m : ℝ) - 30 * (1 + √(log (2 * (m : ℝ))))) ≤
      erasureDeficit ε m / ε ∧
    erasureDeficit ε m / ε ≤ log (m : ℝ) + log (logScale ε) + 16 := by
  refine ⟨max_le ?_ (short_lower h hm hr), short_upper h hm hr⟩
  have hs := (abs_le.mp (Alphabet.single_bounds (scale_odds h))).1
  exact le_trans (by linarith) (div_le_div_of_nonneg_right (single_le h.1 h.2.1 hm) h.1.le)

theorem rate_upper (he : 0 < ε) (h1 : ε < 1) (hm : 0 < m) :
    erasureDeficit ε m / ε ≤ logScale ε + 1 := by
  have hi := M_le_E_add_Tinf (isLaw_erasure he.le h1.le)
  rw [div_le_iff₀' he, erasureDeficit, deficitRate]
  linarith [Tinf_le_rate (erasure ε) hm, E_le_binary he h1]

end Length

end B0184
