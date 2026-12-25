module

public import B0039.Comparison.Rounding
public import Mathlib.Algebra.Order.Star.Int

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

theorem step_poincare {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) (Gh : RegMultigraph (2 * d))
    (m : Gh.V → Gh.V → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card G.V) {s : ℕ} (hs : 1 ≤ s)
    (hR : ∀ u v, cesaro (walkK Gh) (2 * s) u v ≤ 2 * (m u v : ℝ) / Fintype.card G.V)
    (X : HadamardSpace) {β b γ : ℝ} (hβ : PoincareBound G X β) (hb1 : 1 ≤ b) (hbβ : β ≤ b)
    (hγ0 : 0 ≤ γ) (hγ : PoincareBound Gh X γ) :
    PoincareBound (stepGraph G Gh m hm hrow) X (6924 * b * (1 + γ / (2 * s))) := by
  intro x
  have hN : (0 : ℝ) < Fintype.card Gh.V := Nat.cast_pos.2 Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card G.V := Nat.cast_pos.2 Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hz : ∀ u, ∃ j, ∀ j', ∑ i, dist (x (u, j)) (x (u, i)) ^ 2 ≤
      ∑ i, dist (x (u, j')) (x (u, i)) ^ 2 := by
    intro u
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j => ∑ i, dist (x (u, j)) (x (u, i)) ^ 2)
    refine ⟨j, fun j' => ?_⟩
    rw [← hj]
    exact Finset.inf'_le _ (Finset.mem_univ j')
  choose jz hjz using hz
  let z : Gh.V → X := fun u => x (u, jz u)
  have hcopy : (d : ℝ) * ∑ p : Gh.V × G.V, dist (x p) (z p.1) ^ 2 ≤
      β * ∑ u, ∑ i, ∑ j, (G.adj i j : ℝ) * dist (x (u, i)) (x (u, j)) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    exact min_row_le hd G hβ (fun i => x (u, i)) (jz u) (hjz u)
  have hAin0 : 0 ≤ ∑ u, ∑ i, ∑ j, (G.adj i j : ℝ) * dist (x (u, i)) (x (u, j)) ^ 2 := by
    positivity
  have hAm0 : 0 ≤ ∑ p : Gh.V × G.V, dist (x p) (x (matchPerm m hm hrow p)) ^ 2 := by
    positivity
  have hcopy' := hcopy.trans (mul_le_mul_of_nonneg_right hbβ hAin0)
  have hmatch := match_bound m hm hrow x z
  have htotal := total_bound x z
  have hS := smoothing_graph (by omega : 0 < 2 * d) Gh hγ0 hγ hs z
  have hC : ∑ u, ∑ v, cesaro (walkK Gh) (2 * s) u v * dist (z u) (z v) ^ 2 ≤
      2 * (∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2) / Fintype.card G.V := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ => ?_
    calc cesaro (walkK Gh) (2 * s) u v * dist (z u) (z v) ^ 2
        ≤ 2 * (m u v : ℝ) / Fintype.card G.V * dist (z u) (z v) ^ 2 :=
          mul_le_mul_of_nonneg_right (hR u v) (sq_nonneg _)
      _ = 2 * ((m u v : ℝ) * dist (z u) (z v) ^ 2) / Fintype.card G.V := by ring
  have hτ0 : (0 : ℝ) ≤ γ / (2 * s) := div_nonneg hγ0 (by positivity)
  have hτ : (0 : ℝ) ≤ 1 + γ / (2 * s) := by linarith
  have hsmooth : (Fintype.card G.V : ℝ) * ∑ u, ∑ v, dist (z u) (z v) ^ 2 ≤
      192 * (1 + γ / (2 * s)) * Fintype.card Gh.V *
        ∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hN.le)
      (by linarith : (0 : ℝ) ≤ 96 * (1 + γ / (2 * s)))
    have h2 := mul_le_mul_of_nonneg_left (hS.trans h1) hn.le
    have hinv : (Fintype.card G.V : ℝ) * (Fintype.card G.V : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
    refine h2.trans (le_of_eq ?_)
    calc (Fintype.card G.V : ℝ) * (96 * (1 + γ / (2 * s)) * ((Fintype.card Gh.V : ℝ) *
          (2 * (∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2) / Fintype.card G.V)))
        = 192 * (1 + γ / (2 * s)) * Fintype.card Gh.V *
            (∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2) *
            ((Fintype.card G.V : ℝ) * (Fintype.card G.V : ℝ)⁻¹) := by ring
      _ = _ := by rw [hinv, mul_one]
  have hfin := step_arith hN hn hd' hb1 (by linarith : (0 : ℝ) ≤ 192 * (1 + γ / (2 * s))) hAm0
    hcopy' hmatch htotal hsmooth
  have hcard : (Fintype.card (stepGraph G Gh m hm hrow).V : ℝ) =
      Fintype.card Gh.V * Fintype.card G.V := by
    rw [show Fintype.card (stepGraph G Gh m hm hrow).V = Fintype.card (Gh.V × G.V) from rfl,
      Fintype.card_prod, Nat.cast_mul]
  have hSx : (∑ u : (stepGraph G Gh m hm hrow).V, ∑ v, dist (x u) (x v) ^ 2) =
      ∑ p : Gh.V × G.V, ∑ q : Gh.V × G.V, dist (x p) (x q) ^ 2 := rfl
  have hE : (∑ u : (stepGraph G Gh m hm hrow).V, ∑ v,
      ((stepGraph G Gh m hm hrow).adj u v : ℝ) * dist (x u) (x v) ^ 2) =
      ∑ u, ∑ i, ∑ j, (G.adj i j : ℝ) * dist (x (u, i)) (x (u, j)) ^ 2 +
        d * ∑ p : Gh.V × G.V, dist (x p) (x (matchPerm m hm hrow p)) ^ 2 :=
    stepAdj_energy G (matchPerm m hm hrow) x
  rw [hcard, hSx, hE, Nat.cast_mul, Nat.cast_ofNat,
    div_le_div_iff₀ (pow_pos (mul_pos hN hn) 2) (mul_pos (mul_pos hN hn) (by linarith))]
  have hτ1 : 1 ≤ 1 + γ / (2 * (s : ℝ)) := by linarith
  have hk' := mul_le_mul_of_nonneg_right hτ1 (by linarith : (0 : ℝ) ≤ b)
  have hk : (6 + 18 * (192 * (1 + γ / (2 * s)))) * b ≤ 3462 * (1 + γ / (2 * s)) * b := by
    linarith
  have hE0 : 0 ≤ ∑ u, ∑ i, ∑ j, (G.adj i j : ℝ) * dist (x (u, i)) (x (u, j)) ^ 2 +
      d * ∑ p : Gh.V × G.V, dist (x p) (x (matchPerm m hm hrow p)) ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ Fintype.card Gh.V * Fintype.card G.V))
    hE0
  have h2 := mul_le_mul_of_nonneg_left (hfin.trans h1)
    (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card Gh.V * Fintype.card G.V))
  calc (∑ p : Gh.V × G.V, ∑ q : Gh.V × G.V, dist (x p) (x q) ^ 2) *
        ((Fintype.card Gh.V : ℝ) * Fintype.card G.V * (2 * d))
      = 2 * ((Fintype.card Gh.V : ℝ) * Fintype.card G.V) *
          (d * ∑ p : Gh.V × G.V, ∑ q : Gh.V × G.V, dist (x p) (x q) ^ 2) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

theorem exists_step {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) (Gh : RegMultigraph (2 * d))
    {s : ℕ} (hs : 1 ≤ s) (hadm : 2 * (2 * d + 1) ^ (2 * s) ≤ Fintype.card G.V) :
    ∃ G' : RegMultigraph (2 * d), Fintype.card G'.V = Fintype.card Gh.V * Fintype.card G.V ∧
      ∀ (X : HadamardSpace) (β b γ : ℝ), PoincareBound G X β → 1 ≤ b → β ≤ b → 0 ≤ γ →
        PoincareBound Gh X γ → PoincareBound G' X (6924 * b * (1 + γ / (2 * s))) := by
  have h2d : 0 < 2 * d := by omega
  have hS : IsStoch (cesaro (walkK Gh) (2 * s)) :=
    isStoch_cesaro (isStoch_walkK h2d Gh) (by omega)
  have hsupp : ∀ u, (Finset.univ.filter fun v => 0 < cesaro (walkK Gh) (2 * s) u v).card ≤
      (2 * d + 1) ^ (2 * s) := fun u => card_support_cesaro h2d Gh (2 * s) u
  have hrow' : ∀ u, ∑ v, roundUp (Fintype.card G.V) (cesaro (walkK Gh) (2 * s)) u v ≤
      Fintype.card G.V := roundUp_rowsum hS hsupp hadm
  have hsym : ∀ u v, cesaro (walkK Gh) (2 * s) u v = cesaro (walkK Gh) (2 * s) v u :=
    cesaro_symm (fun a b => by rw [walkK_apply, walkK_apply, Gh.symm]) (2 * s)
  refine ⟨stepGraph G Gh (roundM (Fintype.card G.V) (cesaro (walkK Gh) (2 * s)))
    (roundM_symm hsym) (roundM_rowsum hrow'), ?_, ?_⟩
  · show Fintype.card (Gh.V × G.V) = _
    exact Fintype.card_prod _ _
  · intro X β b γ hβ hb1 hbβ hγ0 hγ
    exact step_poincare hd G Gh _ _ _ hs (fun u v => le_two_roundM Fintype.card_pos hrow' u v) X
      hβ hb1 hbβ hγ0 hγ

def loopGraph (r : ℕ) : RegMultigraph r where
  V := Unit
  adj _ _ := r
  symm _ _ := rfl
  row_sum _ := by simp

theorem card_loopGraph (r : ℕ) : Fintype.card (loopGraph r).V = 1 := by
  show Fintype.card Unit = 1
  exact Fintype.card_unit

theorem poincare_loopGraph (r : ℕ) (X : Type*) [PseudoMetricSpace X] :
    PoincareBound (loopGraph r) X 0 := by
  intro f
  have h : (∑ u : (loopGraph r).V, ∑ v : (loopGraph r).V, dist (f u) (f v) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    have huv : u = v := Subsingleton.elim (α := Unit) u v
    rw [huv, dist_self]
    ring
  rw [h, zero_div, zero_mul, zero_div]

theorem admissible_lt (hH : NoHadamardExpanders) {d : ℕ} (hd : 0 < d) (G : RegMultigraph d)
    (hn : 2 ≤ Fintype.card G.V) {b : ℝ} (hb1 : 1 ≤ b)
    (hG : ∀ X : HadamardSpace, PoincareBound G X b) {s : ℕ} (hs : 1 ≤ s)
    (hadm : 2 * (2 * d + 1) ^ (2 * s) ≤ Fintype.card G.V) : (s : ℝ) < 6924 * b := by
  by_contra hcon
  push Not at hcon
  choose F hFcard hFp using fun Gh : RegMultigraph (2 * d) => exists_step hd G Gh hs hadm
  let seq : ℕ → RegMultigraph (2 * d) := fun k =>
    Nat.rec (motive := fun _ => RegMultigraph (2 * d)) (loopGraph (2 * d)) (fun _ Gh => F Gh) k
  have hseq_succ : ∀ k, seq (k + 1) = F (seq k) := fun k => rfl
  have hcard : ∀ k, Fintype.card (seq k).V = Fintype.card G.V ^ k := by
    intro k
    induction k with
    | zero => exact card_loopGraph (2 * d)
    | succ k ih => rw [hseq_succ, hFcard, ih, pow_succ]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hP : ∀ k (X : HadamardSpace), PoincareBound (seq k) X (2 * 6924 * b) := by
    intro k
    induction k with
    | zero =>
      intro X
      exact poincareBound_mono _ (poincare_loopGraph _ X) (by linarith)
    | succ k ih =>
      intro X
      rw [hseq_succ]
      have h := hFp (seq k) X b b (2 * 6924 * b) (hG X) hb1 le_rfl (by linarith) (ih X)
      refine poincareBound_mono _ h ?_
      have ht : 2 * 6924 * b / (2 * (s : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hb0 : 0 ≤ 6924 * b := by linarith
      nlinarith
  have hfamily : HasUniformPoincareFamily := by
    refine ⟨2 * d, 2 * 6924 * b, seq, by omega, fun N => ⟨N, ?_⟩, fun X k => hP k X⟩
    rw [hcard N]
    exact (Nat.lt_pow_self (by omega : 1 < Fintype.card G.V)).le
  exact not_hasUniformPoincareFamily_of_noHadamardExpanders hH hfamily

theorem log_obstruction (hH : NoHadamardExpanders) {d : ℕ} (hd : 0 < d) (G : RegMultigraph d)
    (hn : 2 ≤ Fintype.card G.V) {b : ℝ} (hb1 : 1 ≤ b)
    (hG : ∀ X : HadamardSpace, PoincareBound G X b) :
    Real.logb 2 (Fintype.card G.V) ≤ 27701 * b * Real.logb 2 (d + 1) := by
  have hS1 : 1 ≤ ⌈6924 * b⌉₊ := Nat.ceil_pos.2 (by linarith)
  have hSge : 6924 * b ≤ (⌈6924 * b⌉₊ : ℝ) := Nat.le_ceil _
  have hSle : (⌈6924 * b⌉₊ : ℝ) < 6924 * b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hnot : ¬ (2 * (2 * d + 1) ^ (2 * ⌈6924 * b⌉₊) ≤ Fintype.card G.V) := by
    intro hadm
    have := admissible_lt hH hd G hn hb1 hG hS1 hadm
    linarith
  push Not at hnot
  have hpow : 2 * (2 * d + 1) ^ (2 * ⌈6924 * b⌉₊) ≤ (d + 1) ^ (4 * ⌈6924 * b⌉₊ + 1) := by
    have h1 : 2 * d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    have h2 : (2 * d + 1) ^ (2 * ⌈6924 * b⌉₊) ≤ ((d + 1) ^ 2) ^ (2 * ⌈6924 * b⌉₊) :=
      Nat.pow_le_pow_left h1 _
    rw [← pow_mul] at h2
    have h3 : 2 ≤ d + 1 := by omega
    calc 2 * (2 * d + 1) ^ (2 * ⌈6924 * b⌉₊)
        ≤ (d + 1) * (d + 1) ^ (2 * (2 * ⌈6924 * b⌉₊)) := Nat.mul_le_mul h3 h2
      _ = (d + 1) ^ (4 * ⌈6924 * b⌉₊ + 1) := by ring
  have hreal : (Fintype.card G.V : ℝ) ≤ ((d : ℝ) + 1) ^ (4 * ⌈6924 * b⌉₊ + 1) := by
    exact_mod_cast (lt_of_lt_of_le hnot hpow).le
  have hpos : (0 : ℝ) < Fintype.card G.V := Nat.cast_pos.2 Fintype.card_pos
  have hlog : Real.logb 2 (Fintype.card G.V) ≤
      ((4 * ⌈6924 * b⌉₊ + 1 : ℕ) : ℝ) * Real.logb 2 ((d : ℝ) + 1) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hpos hreal
  have hL0 : 0 ≤ Real.logb 2 ((d : ℝ) + 1) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hcoef : ((4 * ⌈6924 * b⌉₊ + 1 : ℕ) : ℝ) ≤ 27701 * b := by
    push_cast
    linarith
  exact hlog.trans (mul_le_mul_of_nonneg_right hcoef hL0)

def kernelGraph {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (P : Matrix W W ℝ)
    (hPs : ∀ i j, P i j = P j i) (d : ℕ) (hrow : ∀ u, ∑ v, roundUp (2 * d) P u v ≤ 2 * d) :
    RegMultigraph (2 * d) where
  V := W
  adj := roundM (2 * d) P
  symm := roundM_symm hPs
  row_sum := roundM_rowsum hrow

theorem sparse_kernel (hH : NoHadamardExpanders) {W : Type} [Fintype W] [DecidableEq W]
    [Nonempty W] (hn : 2 ≤ Fintype.card W) {P : Matrix W W ℝ} (hP : IsStoch P)
    (hPs : ∀ i j, P i j = P j i) {d : ℕ} (hd : 0 < d)
    (hsupp : ∀ i, (Finset.univ.filter fun j => 0 < P i j).card ≤ d) {b : ℝ} (hb1 : 1 ≤ b)
    (hβ : ∀ (X : HadamardSpace) (f : W → X),
      (∑ i, ∑ j, dist (f i) (f j) ^ 2) / (Fintype.card W : ℝ) ^ 2 ≤
        b * (∑ i, ∑ j, P i j * dist (f i) (f j) ^ 2) / Fintype.card W) :
    Real.logb 2 (Fintype.card W) ≤ 110804 * b * Real.logb 2 (d + 1) := by
  have hrow : ∀ u, ∑ v, roundUp (2 * d) P u v ≤ 2 * d := roundUp_rowsum hP hsupp le_rfl
  have h2d : 0 < 2 * d := by omega
  have hd2 : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast h2d
  have hn' : (0 : ℝ) < Fintype.card W := Nat.cast_pos.2 Fintype.card_pos
  have hG : ∀ X : HadamardSpace, PoincareBound (kernelGraph P hPs d hrow) X (2 * b) := by
    intro X f
    have h1 := hβ X f
    have h2 : ∑ i, ∑ j, P i j * dist (f i) (f j) ^ 2 ≤
        2 * (∑ i, ∑ j, (roundM (2 * d) P i j : ℝ) * dist (f i) (f j) ^ 2) / ((2 * d : ℕ) : ℝ) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      calc P i j * dist (f i) (f j) ^ 2
          ≤ 2 * (roundM (2 * d) P i j : ℝ) / ((2 * d : ℕ) : ℝ) * dist (f i) (f j) ^ 2 :=
            mul_le_mul_of_nonneg_right (le_two_roundM h2d hrow i j) (sq_nonneg _)
        _ = 2 * ((roundM (2 * d) P i j : ℝ) * dist (f i) (f j) ^ 2) / ((2 * d : ℕ) : ℝ) := by
            ring
    have hb0 : (0 : ℝ) ≤ b := by linarith
    have h4 : b * (∑ i, ∑ j, P i j * dist (f i) (f j) ^ 2) / Fintype.card W ≤
        2 * b * (∑ i, ∑ j, (roundM (2 * d) P i j : ℝ) * dist (f i) (f j) ^ 2) /
          (Fintype.card W * ((2 * d : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ hn' (mul_pos hn' hd2)]
      rw [le_div_iff₀ hd2] at h2
      have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hb0 hn'.le)
      linarith
    exact h1.trans h4
  have hlog := log_obstruction hH h2d (kernelGraph P hPs d hrow) hn (by linarith) hG
  have hL : Real.logb 2 (((2 * d : ℕ) : ℝ) + 1) ≤ 2 * Real.logb 2 ((d : ℝ) + 1) := by
    have h1 : ((2 * d : ℕ) : ℝ) + 1 ≤ ((d : ℝ) + 1) ^ 2 := by
      push_cast
      nlinarith [sq_nonneg (d : ℝ)]
    have h2 : 0 < ((2 * d : ℕ) : ℝ) + 1 := by positivity
    calc Real.logb 2 (((2 * d : ℕ) : ℝ) + 1) ≤ Real.logb 2 (((d : ℝ) + 1) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) h2 h1
      _ = 2 * Real.logb 2 ((d : ℝ) + 1) := by rw [Real.logb_pow, Nat.cast_ofNat]
  have hL0 : 0 ≤ Real.logb 2 ((d : ℝ) + 1) := by
    refine Real.logb_nonneg (by norm_num) ?_
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hb0 : (0 : ℝ) ≤ 27701 * (2 * b) := by linarith
  calc Real.logb 2 (Fintype.card W) = Real.logb 2 (Fintype.card (kernelGraph P hPs d hrow).V) := rfl
    _ ≤ 27701 * (2 * b) * Real.logb 2 (((2 * d : ℕ) : ℝ) + 1) := hlog
    _ ≤ 27701 * (2 * b) * (2 * Real.logb 2 ((d : ℝ) + 1)) := mul_le_mul_of_nonneg_left hL hb0
    _ = 110804 * b * Real.logb 2 ((d : ℝ) + 1) := by ring

end

end B0039
