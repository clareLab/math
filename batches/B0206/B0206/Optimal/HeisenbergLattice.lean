module

public import B0206.Optimal.LowerBound
public import B0206.Optimal.Renorming
public import B0206.Base.Main.Lattice

@[expose] public section

namespace B0206.Optimal

open B0206.Base B0206.Statements HeisenbergAlgebra

theorem one_le_carnotCaratheodoryDist_ofDiscrete {g h : DiscreteHeisenberg} (hgh : g ≠ h) :
    1 ≤ carnotCaratheodoryDist HeisenbergAlgebra.stratification (ofDiscrete g) (ofDiscrete h) := by
  have hq : bchProduct 2 (-ofDiscrete g) (ofDiscrete h) = ofDiscrete (g⁻¹ * h) := by
    rw [← ofDiscrete_inv, ← ofDiscrete_mul]
  refine le_trans ?_ (le_carnotCaratheodoryDist_of_eq hq)
  set k := g⁻¹ * h with hk
  have hk1 : k ≠ 1 := by
    intro h1
    apply hgh
    rw [← mul_inv_cancel_left g h, ← hk, h1, mul_one]
  have hx : (ofDiscrete k).x = k.p := rfl
  have hy : (ofDiscrete k).y = k.q := rfl
  have ht : (ofDiscrete k).t = k.r - k.p * k.q / 2 := rfl
  rw [hx, hy, ht]
  by_cases hp : k.p = 0
  · by_cases hq' : k.q = 0
    · have hr : k.r ≠ 0 := by
        intro hr
        exact hk1 (DiscreteHeisenberg.ext hp hq' hr)
      have hr1 : (1 : ℝ) ≤ |(k.r : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hr
      refine le_max_of_le_right (le_max_of_le_right ?_)
      rw [hp, hq']
      simp only [Int.cast_zero, zero_mul, zero_div, sub_zero]
      exact Real.one_le_sqrt.2 hr1
    · refine le_max_of_le_right (le_max_of_le_left ?_)
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hq'
  · refine le_max_of_le_left ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hp

theorem wordDistR_le_twenty_mul (g h : DiscreteHeisenberg) :
    wordDistR g h ≤
      20 * carnotCaratheodoryDist HeisenbergAlgebra.stratification (ofDiscrete g)
        (ofDiscrete h) := by
  by_cases hgh : g = h
  · subst hgh
    rw [wordDistR, DiscreteHeisenberg.wordDist_self, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Stratification.carnotCaratheodoryDist_nonneg _ _ _)
  · have h1 := one_le_carnotCaratheodoryDist_ofDiscrete hgh
    have h2 := wordDist_le_carnotCaratheodoryDist g h
    rw [wordDistR]
    linarith

theorem heisenbergBallsUniform_of_containsHeisenberg {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (h : ContainsHeisenberg X) : ∃ C, HeisenbergBallsUniform X C := by
  obtain ⟨f, c, C, hc, hf⟩ := h
  refine ⟨20 * max C 0 / c, fun N => ⟨fun g => f (ofDiscrete g), c / 20, by positivity,
    fun x _ y _ => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hf (ofDiscrete x) (ofDiscrete y)
  have hW := wordDistR_le_twenty_mul x y
  have hd := carnotCaratheodoryDist_ofDiscrete_le x y
  have hd0 := Stratification.carnotCaratheodoryDist_nonneg HeisenbergAlgebra.stratification
    (ofDiscrete x) (ofDiscrete y)
  have hC : C ≤ max C 0 := le_max_left C 0
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  constructor
  · dsimp only
    nlinarith
  · dsimp only
    have h3 : 20 * max C 0 / c * (c / 20) = max C 0 := by
      field_simp
    rw [h3]
    calc ‖f (ofDiscrete x) - f (ofDiscrete y)‖ ≤ C * _ := h2
      _ ≤ max C 0 * _ := mul_le_mul_of_nonneg_right hC hd0
      _ ≤ max C 0 * wordDistR x y := mul_le_mul_of_nonneg_left hd hC0

theorem heisenbergForcesLogDistortion : Statements.HeisenbergForcesLogDistortion := by
  intro hI X _ _ _ hX n hn D hD
  obtain ⟨C, hC⟩ : ∃ C, HeisenbergBallsUniform X C :=
    hX.elim id heisenbergBallsUniform_of_containsHeisenberg
  exact nonSuperReflexiveLogLowerBound.2 X (heisenbergBallsNotSuperReflexive hI X C hC) n hn D
    (lt_of_lt_of_le hD (log_succ_div_five_le n hn))

end B0206.Optimal
