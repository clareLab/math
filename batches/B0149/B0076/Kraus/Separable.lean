module

public import B0076.Kraus.Polarization
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace B0076

open Matrix Statements Finset Filter
open scoped Kronecker ComplexOrder
open B0059

theorem ad_single_apply {V W : Type} [Fintype V] [DecidableEq V] (M : Matrix W V ℂ)
    (p' q' : V) (p q : W) : Ad M (single p' q' 1) p q = M p p' * star (M q q') := by
  rw [Ad, Matrix.mul_apply, Finset.sum_eq_single q', mul_single_apply_same, mul_one,
    conjTranspose_apply]
  · intro y _ hy
    rw [mul_single_apply_of_ne (hbj := hy), zero_mul]
  · intro h
    exact absurd (mem_univ q') h

theorem norm_mul_norm_le_trace_gram {V W : Type} [Fintype V] [Fintype W] (M : Matrix W V ℂ)
    (x x' : W) (y y' : V) : ‖M x y‖ * ‖M x' y'‖ ≤ (trace (Mᴴ * M)).re := by
  have h : ∀ x y, ‖M x y‖ ^ 2 ≤ (trace (Mᴴ * M)).re := by
    intro x y
    rw [trace_gram_re]
    exact (single_le_sum (f := fun y => ‖M x y‖ ^ 2) (fun y _ => sq_nonneg _) (mem_univ y)).trans
      (single_le_sum (f := fun x => ∑ y, ‖M x y‖ ^ 2)
        (fun x _ => sum_nonneg fun y _ => sq_nonneg _) (mem_univ x))
  nlinarith [h x y, h x' y', sq_nonneg (‖M x y‖ - ‖M x' y'‖)]

theorem map_add_of_hasSum {ι κ : Type} {F : ℕ → Map ι κ} {T : Map ι κ}
    (hT : ∀ X, HasSum (fun i => F i X) (T X)) (hF : ∀ i X Y, F i (X + Y) = F i X + F i Y)
    (X Y : Matrix ι ι ℂ) : T (X + Y) = T X + T Y :=
  (hT (X + Y)).unique (by simp only [hF]; exact (hT X).add (hT Y))

theorem map_smul_of_hasSum {ι κ : Type} {F : ℕ → Map ι κ} {T : Map ι κ}
    (hT : ∀ X, HasSum (fun i => F i X) (T X)) (hF : ∀ i (z : ℂ) X, F i (z • X) = z • F i X)
    (z : ℂ) (X : Matrix ι ι ℂ) : T (z • X) = z • T X :=
  (hT (z • X)).unique (by simp only [hF]; exact (hT X).const_smul z)

theorem map_conjTranspose_of_hasSum {ι κ : Type} {F : ℕ → Map ι κ} {T : Map ι κ}
    (hT : ∀ X, HasSum (fun i => F i X) (T X)) (hF : ∀ i X, F i Xᴴ = (F i X)ᴴ)
    (X : Matrix ι ι ℂ) : T Xᴴ = (T X)ᴴ :=
  (hT Xᴴ).unique (by simp only [hF]; exact (hT X).star)

theorem smul_sum_ad_add {V W : Type} [Fintype V] {r : ℕ} (c : ℂ) (M : Fin r → Matrix W V ℂ)
    (X Y : Matrix V V ℂ) : c • ∑ l, Ad (M l) (X + Y) =
      c • ∑ l, Ad (M l) X + c • ∑ l, Ad (M l) Y := by
  rw [← smul_add, ← sum_add_distrib]
  simp only [ad_add]

theorem smul_sum_ad_smul {V W : Type} [Fintype V] {r : ℕ} (c : ℂ) (M : Fin r → Matrix W V ℂ)
    (z : ℂ) (X : Matrix V V ℂ) : c • ∑ l, Ad (M l) (z • X) = z • c • ∑ l, Ad (M l) X := by
  simp only [ad_smul, ← smul_sum]
  rw [smul_comm]

theorem smul_sum_ad_conjTranspose {V W : Type} [Fintype V] {r : ℕ} (c : ℝ)
    (M : Fin r → Matrix W V ℂ) (X : Matrix V V ℂ) :
    (c : ℂ) • ∑ l, Ad (M l) Xᴴ = ((c : ℂ) • ∑ l, Ad (M l) X)ᴴ := by
  rw [conjTranspose_smul, conjTranspose_sum, star_ofReal']
  simp only [ad_conjTranspose]

variable {A B A' B' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

omit [DecidableEq A'] [DecidableEq B'] in
theorem hasSum_trace_weights {r : ℕ} {P : ℕ → Fin r → Matrix A' A ℂ}
    {Q : ℕ → Fin r → Matrix B' B ℂ}
    (h1 : HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1) :
    HasSum (fun i => ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re)
      ((Fintype.card A : ℝ) * Fintype.card B) := by
  have h := h1.matrix_trace
  have e : ∀ i, trace (∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) =
      ((∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re : ℝ) : ℂ) := by
    intro i
    rw [trace_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [trace_kronecker, Complex.ofReal_mul, ← trace_gram_eq_ofReal (P i l),
      ← trace_gram_eq_ofReal (Q i l)]
  have e1 : trace (1 : Matrix (A × B) (A × B) ℂ) =
      (((Fintype.card A : ℝ) * Fintype.card B : ℝ) : ℂ) := by
    rw [trace_one, Fintype.card_prod]
    push_cast
    ring
  simp only [e, e1] at h
  exact Complex.hasSum_ofReal.mp h

theorem exists_tail_decomposition [Nonempty A'] [Nonempty B'] {r : ℕ}
    {P : ℕ → Fin r → Matrix A' A ℂ} {Q : ℕ → Fin r → Matrix B' B ℂ} {s : ℕ → ℝ}
    (hs : ∀ i, |s i| ≤ 1)
    (h1 : HasSum (fun i => ∑ l, ((P i l)ᴴ * P i l) ⊗ₖ ((Q i l)ᴴ * Q i l)) 1)
    {G : Map (A × B) (A' × B')}
    (hG : ∀ X, HasSum (fun i => (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X) (G X))
    {η : ℝ} (hη : 0 < η) : ∃ N₀ : ℕ,
      ∑ i ∈ range N₀, ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re ≤
        Fintype.card A * Fintype.card B ∧
      HasDecomposition IsSignedLO
        (fun X => G X - ∑ i ∈ range N₀, (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X) η := by
  have hw := hasSum_trace_weights h1
  have hw0 : ∀ i, 0 ≤ ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re :=
    fun i => sum_nonneg fun l _ => mul_nonneg (trace_gram_re_nonneg _) (trace_gram_re_nonneg _)
  have hD : (0 : ℝ) ≤ (Fintype.card (A × B) : ℝ) * Fintype.card (A × B) *
      Fintype.card (A' × B') * Fintype.card (A' × B') := by positivity
  set D : ℝ := (Fintype.card (A × B) : ℝ) * Fintype.card (A × B) *
      Fintype.card (A' × B') * Fintype.card (A' × B') with hDdef
  have hε : 0 < η / (16 * D + 1) := div_pos hη (by linarith)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 hw.tendsto_sum_nat).1 _ (sub_lt_self _ hε))
  refine ⟨N₀, sum_le_hasSum _ (fun i _ => hw0 i) hw, ?_⟩
  have hN := hN₀ N₀ le_rfl
  have hτ := (hasSum_nat_add_iff' N₀).mpr hw
  have hT : ∀ X, HasSum (fun i => (s (i + N₀) : ℂ) • ∑ l, Ad (P (i + N₀) l ⊗ₖ Q (i + N₀) l) X)
      (G X - ∑ i ∈ range N₀, (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X) :=
    fun X => (hasSum_nat_add_iff' N₀).mpr (hG X)
  have hadd := map_add_of_hasSum hT fun i X Y => smul_sum_ad_add _ _ X Y
  have hsmul := map_smul_of_hasSum hT fun i z X => smul_sum_ad_smul _ _ z X
  have hherm := map_conjTranspose_of_hasSum hT fun i X => smul_sum_ad_conjTranspose _ _ X
  refine (hasDecomposition_of_linear hadd hsmul hherm).mono ?_
  have hentry : ∀ (p' q' : A × B) (p q : A' × B'),
      ‖(G (single p' q' 1) - ∑ i ∈ range N₀, (s i : ℂ) •
        ∑ l, Ad (P i l ⊗ₖ Q i l) (single p' q' 1)) p q‖ ≤
      (Fintype.card A : ℝ) * Fintype.card B - ∑ i ∈ range N₀,
        ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re := by
    intro p' q' p q
    refine HasSum.norm_le_of_bounded (hasSum_apply (hT (single p' q' 1)) p q) hτ fun i => ?_
    show ‖((s (i + N₀) : ℂ) • ∑ l, Ad (P (i + N₀) l ⊗ₖ Q (i + N₀) l) (single p' q' 1)) p q‖ ≤
      ∑ l, (trace ((P (i + N₀) l)ᴴ * P (i + N₀) l)).re *
        (trace ((Q (i + N₀) l)ᴴ * Q (i + N₀) l)).re
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hs _)).trans ?_
    refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
    rw [ad_single_apply, norm_mul, norm_star, ← trace_gram_kronecker_re]
    exact norm_mul_norm_le_trace_gram _ p q p' q'
  have hτ0 : 0 ≤ (Fintype.card A : ℝ) * Fintype.card B - ∑ i ∈ range N₀,
      ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re :=
    hτ.nonneg fun i => hw0 _
  calc 16 * ∑ p' : A × B, ∑ q' : A × B, ∑ p : A' × B', ∑ q : A' × B',
        ‖(G (single p' q' 1) - ∑ i ∈ range N₀, (s i : ℂ) •
          ∑ l, Ad (P i l ⊗ₖ Q i l) (single p' q' 1)) p q‖
      ≤ 16 * ∑ p' : A × B, ∑ q' : A × B, ∑ p : A' × B', ∑ q : A' × B',
        ((Fintype.card A : ℝ) * Fintype.card B - ∑ i ∈ range N₀,
          ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun p' _ => sum_le_sum fun q' _ =>
          sum_le_sum fun p _ => sum_le_sum fun q _ => hentry p' q' p q) (by norm_num)
    _ = 16 * D * ((Fintype.card A : ℝ) * Fintype.card B - ∑ i ∈ range N₀,
          ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, hDdef]
        ring
    _ ≤ 16 * D * (η / (16 * D + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem hasDecomposition_head [Nonempty A'] [Nonempty B'] {r : ℕ}
    (P : ℕ → Fin r → Matrix A' A ℂ) (Q : ℕ → Fin r → Matrix B' B ℂ) {s : ℕ → ℝ}
    (hs : ∀ i, |s i| ≤ 1) (N₀ : ℕ) :
    HasDecomposition IsSignedLO
      (fun X => ∑ i ∈ range N₀, (s i : ℂ) • ∑ l, Ad (P i l ⊗ₖ Q i l) X)
      (∑ i ∈ range N₀, ∑ l, (trace ((P i l)ᴴ * P i l)).re * (trace ((Q i l)ᴴ * Q i l)).re) :=
  HasDecomposition.sum _ fun i _ => (HasDecomposition.sum univ fun l _ =>
    hasDecomposition_ad (s i) (hs i) (P i l) (Q i l)).congr fun _ => smul_sum

theorem hasDecomposition_of_isSEPStar [Nonempty A'] [Nonempty B']
    {G : Map (A × B) (A' × B')} (hG : IsSEPStar G) {η : ℝ} (hη : 0 < η) :
    HasDecomposition IsSignedLO G (Fintype.card A * Fintype.card B + η) := by
  obtain ⟨r, P, Q, s, hs, h1, hG⟩ := hG
  obtain ⟨N₀, hN₀, hT⟩ := exists_tail_decomposition hs h1 hG hη
  exact (((hasDecomposition_head P Q hs N₀).add hT).congr fun X => by simp).mono
    (add_le_add hN₀ le_rfl)

end B0076
