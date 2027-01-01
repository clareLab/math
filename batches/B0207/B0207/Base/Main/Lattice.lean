module

public import B0207.Base.Main.Propositions
public import B0207.Base.Heisenberg.CarnotCaratheodory
public import B0207.Base.Heisenberg.WordMetric
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

namespace B0207

open Filter Statements

namespace HeisenbergAlgebra

noncomputable def ofDiscrete (g : DiscreteHeisenberg) : HeisenbergAlgebra :=
  ⟨g.p, g.q, g.r - g.p * g.q / 2⟩

theorem ofDiscrete_mul (g h : DiscreteHeisenberg) :
    ofDiscrete (g * h) = bchProduct 2 (ofDiscrete g) (ofDiscrete h) := by
  ext <;> simp only [ofDiscrete, bchProduct_two_x, bchProduct_two_y, bchProduct_two_t,
    DiscreteHeisenberg.mul_p, DiscreteHeisenberg.mul_q, DiscreteHeisenberg.mul_r] <;> push_cast <;>
    ring

theorem ofDiscrete_inv (g : DiscreteHeisenberg) : ofDiscrete g⁻¹ = -ofDiscrete g := by
  ext <;> simp only [ofDiscrete, neg_x, neg_y, neg_t, DiscreteHeisenberg.inv_p,
    DiscreteHeisenberg.inv_q, DiscreteHeisenberg.inv_r] <;> push_cast <;> ring

def generatorVector : Fin 4 → horizontal :=
  ![horizontalVector 1 0, horizontalVector (-1) 0, horizontalVector 0 1, horizontalVector 0 (-1)]

theorem coe_generatorVector :
    ∀ i, (generatorVector i : HeisenbergAlgebra) = ofDiscrete (DiscreteHeisenberg.generator i) :=
  DiscreteHeisenberg.forall_fin_four
    (by
      ext <;> simp [generatorVector, ofDiscrete, DiscreteHeisenberg.generator_zero,
        DiscreteHeisenberg.a_p, DiscreteHeisenberg.a_q, DiscreteHeisenberg.a_r])
    (by
      ext <;> simp [generatorVector, ofDiscrete, DiscreteHeisenberg.generator_one,
        DiscreteHeisenberg.inv_p, DiscreteHeisenberg.inv_q, DiscreteHeisenberg.inv_r,
        DiscreteHeisenberg.a_p, DiscreteHeisenberg.a_q, DiscreteHeisenberg.a_r])
    (by
      ext <;> simp [generatorVector, ofDiscrete, DiscreteHeisenberg.generator_two,
        DiscreteHeisenberg.b_p, DiscreteHeisenberg.b_q, DiscreteHeisenberg.b_r])
    (by
      ext <;> simp [generatorVector, ofDiscrete, DiscreteHeisenberg.generator_three,
        DiscreteHeisenberg.inv_p, DiscreteHeisenberg.inv_q, DiscreteHeisenberg.inv_r,
        DiscreteHeisenberg.b_p, DiscreteHeisenberg.b_q, DiscreteHeisenberg.b_r])

theorem sqrt_horizontalInner_generatorVector :
    ∀ i, Real.sqrt (horizontalInner (generatorVector i) (generatorVector i)) = 1 :=
  DiscreteHeisenberg.forall_fin_four
    (by simp [generatorVector, sqrt_horizontalInner_horizontalVector])
    (by simp [generatorVector, sqrt_horizontalInner_horizontalVector])
    (by simp [generatorVector, sqrt_horizontalInner_horizontalVector])
    (by simp [generatorVector, sqrt_horizontalInner_horizontalVector])

theorem foldl_generatorVector (w : List (Fin 4)) (g : DiscreteHeisenberg) :
    ((w.map generatorVector).map Subtype.val).foldl (bchProduct 2) (ofDiscrete g) =
      ofDiscrete (g * (w.map DiscreteHeisenberg.generator).prod) := by
  induction w generalizing g with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.foldl_cons, List.prod_cons]
    rw [coe_generatorVector, ← ofDiscrete_mul, ih, mul_assoc]

theorem polygonLength_generatorVector (w : List (Fin 4)) :
    polygonLength (w.map generatorVector) = w.length := by
  induction w with
  | nil => simp [polygonLength]
  | cons i w ih =>
    rw [List.map_cons, polygonLength_cons, ih, sqrt_horizontalInner_generatorVector,
      List.length_cons]
    push_cast
    ring

theorem carnotCaratheodoryDist_ofDiscrete_le (g h : DiscreteHeisenberg) :
    carnotCaratheodoryDist stratification (ofDiscrete g) (ofDiscrete h) ≤
      DiscreteHeisenberg.wordDist g h := by
  obtain ⟨w, hw, hgh⟩ := DiscreteHeisenberg.wordDist_spec g h
  calc carnotCaratheodoryDist stratification (ofDiscrete g) (ofDiscrete h)
      ≤ polygonLength (w.map generatorVector) :=
        carnotCaratheodoryDist_le _ (by rw [foldl_generatorVector, hgh])
    _ = DiscreteHeisenberg.wordDist g h := by rw [polygonLength_generatorVector, hw]

theorem wordDist_le_carnotCaratheodoryDist (g h : DiscreteHeisenberg) :
    (DiscreteHeisenberg.wordDist g h : ℝ) ≤
      14 * carnotCaratheodoryDist stratification (ofDiscrete g) (ofDiscrete h) + 6 := by
  have key : ((DiscreteHeisenberg.wordDist g h : ℝ) - 6) / 14 ≤
      carnotCaratheodoryDist stratification (ofDiscrete g) (ofDiscrete h) :=
    le_carnotCaratheodoryDist (exists_foldl_eq _ _) fun l hl => by
      have hP : (l.map Subtype.val).foldl (bchProduct 2) 0 = ofDiscrete (g⁻¹ * h) := by
        rw [(foldl_eq_iff _ _ _).1 hl, ← ofDiscrete_inv, ← ofDiscrete_mul]
      obtain ⟨h1, h2, h3⟩ := abs_foldl_le l
      rw [hP] at h1 h2 h3
      simp only [ofDiscrete] at h1 h2 h3
      have hL := polygonLength_nonneg l
      rw [DiscreteHeisenberg.wordDist_eq_one]
      generalize g⁻¹ * h = k at h1 h2 h3 ⊢
      generalize polygonLength l = L at h1 h2 h3 hL ⊢
      have hK1 : 2 * L ≤ (⌈2 * L⌉₊ : ℝ) := Nat.le_ceil _
      have hK2 : (⌈2 * L⌉₊ : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by linarith)
      have hKK : (2 * L) * (2 * L) ≤ (⌈2 * L⌉₊ : ℝ) * ⌈2 * L⌉₊ :=
        mul_le_mul hK1 hK1 (by linarith) (Nat.cast_nonneg _)
      have hpq : |(k.p : ℝ) * k.q| ≤ L ^ 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (k.p : ℝ), abs_nonneg (k.q : ℝ)]
      have hr : |(k.r : ℝ) - k.p * k.q| ≤ (⌈2 * L⌉₊ : ℝ) ^ 2 := by
        calc |(k.r : ℝ) - k.p * k.q| = |((k.r : ℝ) - k.p * k.q / 2) + -((k.p : ℝ) * k.q / 2)| := by
              congr 1
              ring
          _ ≤ |(k.r : ℝ) - k.p * k.q / 2| + |-((k.p : ℝ) * k.q / 2)| := abs_add_le _ _
          _ = |(k.r : ℝ) - k.p * k.q / 2| + |(k.p : ℝ) * k.q| / 2 := by
              rw [abs_neg, abs_div, abs_two]
          _ ≤ (⌈2 * L⌉₊ : ℝ) ^ 2 := by nlinarith [hKK]
      have hrZ : |k.r - k.p * k.q| ≤ ((⌈2 * L⌉₊ : ℕ) : ℤ) ^ 2 := by exact_mod_cast hr
      have hw := DiscreteHeisenberg.wordDist_one_le k _ hrZ
      have hw' : (DiscreteHeisenberg.wordDist 1 k : ℝ) ≤
          |(k.p : ℝ)| + |(k.q : ℝ)| + 6 * (⌈2 * L⌉₊ : ℝ) := by
        have h' := (Nat.cast_le (α := ℝ)).2 hw
        push_cast [Nat.cast_natAbs, Int.cast_abs] at h'
        exact h'
      rw [div_le_iff₀ (by norm_num)]
      linarith
  linarith

theorem exists_ofDiscrete_near (p : HeisenbergAlgebra) :
    ∃ g : DiscreteHeisenberg, carnotCaratheodoryDist stratification (ofDiscrete g) p ≤ 6 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊p.x⌋ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊p.y⌋ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = ⌊p.t + m * n / 2 + (n * p.x - m * p.y) / 2 -
      (p.x - m) * (p.y - n) / 2⌋ := ⟨_, rfl⟩
  refine ⟨⟨m, n, r⟩, (carnotCaratheodoryDist_le_of_eq (q := ⟨p.x - m, p.y - n,
    p.t + m * n / 2 + (n * p.x - m * p.y) / 2 - r⟩) ?_).trans ?_⟩
  · ext <;> simp only [ofDiscrete, bchProduct_two_x, bchProduct_two_y, bchProduct_two_t, neg_x,
      neg_y, neg_t] <;> ring
  · dsimp only
    have hx0 : (m : ℝ) ≤ p.x := by
      rw [hm]
      exact Int.floor_le _
    have hx1 : p.x < m + 1 := by
      rw [hm]
      exact Int.lt_floor_add_one _
    have hy0 : (n : ℝ) ≤ p.y := by
      rw [hn]
      exact Int.floor_le _
    have hy1 : p.y < n + 1 := by
      rw [hn]
      exact Int.lt_floor_add_one _
    have ht0 : (r : ℝ) ≤ p.t + m * n / 2 + (n * p.x - m * p.y) / 2 -
        (p.x - m) * (p.y - n) / 2 := by
      rw [hr]
      exact Int.floor_le _
    have ht1 : p.t + m * n / 2 + (n * p.x - m * p.y) / 2 - (p.x - m) * (p.y - n) / 2 <
        r + 1 := by
      rw [hr]
      exact Int.lt_floor_add_one _
    have hw0 : 0 ≤ p.t + m * n / 2 + (n * p.x - m * p.y) / 2 - r - (p.x - m) * (p.y - n) / 2 := by
      linarith
    have hw1 : p.t + m * n / 2 + (n * p.x - m * p.y) / 2 - r - (p.x - m) * (p.y - n) / 2 ≤ 1 := by
      linarith
    have hs : Real.sqrt |p.t + m * n / 2 + (n * p.x - m * p.y) / 2 - r -
        (p.x - m) * (p.y - n) / 2| ≤ 1 :=
      (Real.sqrt_le_sqrt (by rw [abs_of_nonneg hw0]; exact hw1)).trans_eq Real.sqrt_one
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.x - m),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ p.y - n)]
    linarith

end HeisenbergAlgebra

def HeisenbergFiniteObstruction : Prop :=
  ∀ D : ℝ, ∃ E : Finset HeisenbergAlgebra, ∀ (A : Type) [NonUnitalCStarAlgebra A]
    (f : HeisenbergAlgebra → StrongDual ℂ A),
    ¬ HasDistortionLE (carnotCaratheodoryDist HeisenbergAlgebra.stratification) (‖·‖)
      (E : Set HeisenbergAlgebra) f D

open HeisenbergAlgebra in
theorem heisenbergBallsDualDistortion_of_heisenbergFiniteObstruction
    (h : HeisenbergFiniteObstruction) : HeisenbergBallsDualDistortion := by
  intro D
  obtain ⟨E, hE⟩ := h (30 * |D|)
  have hpair : ∀ xy ∈ E ×ˢ E, ∀ᶠ n : ℕ in atTop, xy.1 ≠ xy.2 →
      174 ≤ n * carnotCaratheodoryDist stratification xy.1 xy.2 := by
    rintro ⟨x, y⟩ -
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ h => absurd hxy h
    · have hpos := carnotCaratheodoryDist_pos hxy
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
        (174 / carnotCaratheodoryDist stratification x y)] with n hn _
      exact (div_le_iff₀ hpos).1 hn
  obtain ⟨n, hn, hn0⟩ := (((eventually_all_finset _).2 hpair).and (eventually_gt_atTop 0)).exists
  choose γ hγ using fun x : HeisenbergAlgebra => exists_ofDiscrete_near (dilation n x)
  have hball : ∀ x ∈ E, γ x ∈ DiscreteHeisenberg.wordBall
      (E.sup fun x => DiscreteHeisenberg.wordDist 1 (γ x)) :=
    fun x hx => Finset.le_sup (f := fun x => DiscreteHeisenberg.wordDist 1 (γ x)) hx
  refine ⟨E.sup fun x => DiscreteHeisenberg.wordDist 1 (γ x), fun A _ f hf =>
    hE A (fun x => f (γ x)) ?_⟩
  obtain ⟨c, hc, hcf⟩ := hf
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine ⟨c * n / 2, div_pos (mul_pos hc hn0') two_pos, fun x hx y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hcf (γ x) (hball x hx) (γ y) (hball y hy)
  beta_reduce at h1 h2 ⊢
  by_cases hxy : x = y
  · subst hxy
    simp [carnotCaratheodoryDist_self]
  have hT : 174 ≤ (n : ℝ) * carnotCaratheodoryDist stratification x y :=
    hn (x, y) (Finset.mk_mem_product hx hy) hxy
  have hdil := carnotCaratheodoryDist_dilation hn0' x y
  have hγx := hγ x
  have hγy := hγ y
  have hγx' := carnotCaratheodoryDist_comm (ofDiscrete (γ x)) (dilation n x)
  have hγy' := carnotCaratheodoryDist_comm (ofDiscrete (γ y)) (dilation n y)
  have t1 := carnotCaratheodoryDist_triangle (dilation n x) (ofDiscrete (γ x)) (dilation n y)
  have t2 := carnotCaratheodoryDist_triangle (ofDiscrete (γ x)) (ofDiscrete (γ y))
    (dilation n y)
  have t3 := carnotCaratheodoryDist_ofDiscrete_le (γ x) (γ y)
  have t4 := carnotCaratheodoryDist_triangle (ofDiscrete (γ x)) (dilation n x)
    (ofDiscrete (γ y))
  have t5 := carnotCaratheodoryDist_triangle (dilation n x) (dilation n y) (ofDiscrete (γ y))
  have t6 := wordDist_le_carnotCaratheodoryDist (γ x) (γ y)
  set δ := carnotCaratheodoryDist stratification x y
  set W : ℝ := ((DiscreteHeisenberg.wordDist (γ x) (γ y) : ℕ) : ℝ)
  have hlow : n * δ ≤ 12 + W := by linarith
  have hup : W ≤ 14 * (12 + n * δ) + 6 := by linarith
  have hW0 : 0 ≤ W := Nat.cast_nonneg _
  constructor
  · calc c * n / 2 * δ = c * (n * δ / 2) := by ring
      _ ≤ c * W := mul_le_mul_of_nonneg_left (by linarith) hc.le
      _ ≤ _ := h1
  · calc _ ≤ D * c * W := h2
      _ ≤ |D| * c * W :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D) hc.le) hW0
      _ ≤ |D| * c * (15 * (n * δ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg D) hc.le)
      _ = 30 * |D| * (c * n / 2) * δ := by ring

end B0207
