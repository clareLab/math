module

public import B0039.Comparison.Smoothing
public import B0039.Expander

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

section Support

variable {U : Type*} [Fintype U] [DecidableEq U]

def lazyNat (A : U → U → ℕ) : Matrix U U ℕ := fun i j => (if i = j then 1 else 0) + A i j

omit [Fintype U] in
theorem lazyNat_apply (A : U → U → ℕ) (i j : U) :
    lazyNat A i j = (if i = j then 1 else 0) + A i j := rfl

theorem lazyNat_rowsum (A : U → U → ℕ) {r : ℕ} (hA : ∀ i, ∑ j, A i j = r) (i : U) :
    ∑ j, lazyNat A i j = r + 1 := by
  simp only [lazyNat_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    hA]
  omega

theorem lazyNat_pow_rowsum (A : U → U → ℕ) {r : ℕ} (hA : ∀ i, ∑ j, A i j = r) (h : ℕ) (i : U) :
    ∑ j, (lazyNat A ^ h) i j = (r + 1) ^ h := by
  induction h with
  | zero => simp [Matrix.one_apply]
  | succ h ih =>
    simp only [pow_succ (lazyNat A) h, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, lazyNat_rowsum A hA, ← Finset.sum_mul, ih]
    ring

theorem lazyNat_pow_mono (A : U → U → ℕ) (h : ℕ) (i j : U) :
    (lazyNat A ^ h) i j ≤ (lazyNat A ^ (h + 1)) i j := by
  rw [pow_succ (lazyNat A) h, Matrix.mul_apply]
  have hjj : 1 ≤ lazyNat A j j := by
    rw [lazyNat_apply, ite_eq_left rfl]
    omega
  calc (lazyNat A ^ h) i j = (lazyNat A ^ h) i j * 1 := (mul_one _).symm
    _ ≤ (lazyNat A ^ h) i j * lazyNat A j j := Nat.mul_le_mul le_rfl hjj
    _ ≤ ∑ k, (lazyNat A ^ h) i k * lazyNat A k j :=
        Finset.single_le_sum (f := fun k => (lazyNat A ^ h) i k * lazyNat A k j)
          (fun k _ => Nat.zero_le _) (Finset.mem_univ j)

theorem pos_pow_of_pos {Q : Matrix U U ℝ} (hQ : IsStoch Q) {B : Matrix U U ℕ}
    (hQB : ∀ i j, 0 < Q i j → 0 < B i j) (h : ℕ) :
    ∀ i j, 0 < (Q ^ h) i j → 0 < (B ^ h) i j := by
  induction h with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply] at hij
    rw [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · rw [ite_eq_left h]
      exact Nat.one_pos
    · rw [ite_eq_right h] at hij
      exact absurd hij (lt_irrefl 0)
  | succ h ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij
    rw [pow_succ, Matrix.mul_apply]
    obtain ⟨k, -, hk⟩ : ∃ k ∈ Finset.univ, 0 < (Q ^ h) i k * Q k j := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos hcon
      linarith
    have h0 := (isStoch_pow hQ h).1 i k
    have h1 : 0 < (Q ^ h) i k := lt_of_le_of_ne h0 fun e => by
      rw [← e, zero_mul] at hk
      exact lt_irrefl 0 hk
    have h2 : 0 < Q k j := lt_of_le_of_ne (hQ.1 k j) fun e => by
      rw [← e, mul_zero] at hk
      exact lt_irrefl 0 hk
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨k, Finset.mem_univ k, mul_pos (ih i k h1) (hQB k j h2)⟩

omit [DecidableEq U] in
theorem card_pos_le_sum (f : U → ℕ) : (Finset.univ.filter fun j => 0 < f j).card ≤ ∑ j, f j := by
  calc (Finset.univ.filter fun j => 0 < f j).card
      = ∑ j ∈ Finset.univ.filter (fun j => 0 < f j), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => 0 < f j), f j :=
        Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2
    _ ≤ ∑ j, f j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => Nat.zero_le _

end Support

section Walk

def walkK {r : ℕ} (G : RegMultigraph r) : Matrix G.V G.V ℝ := fun a b => (G.adj a b : ℝ) / r

theorem walkK_apply {r : ℕ} (G : RegMultigraph r) (a b : G.V) :
    walkK G a b = (G.adj a b : ℝ) / r := rfl

theorem isStoch_walkK {r : ℕ} (hr : 0 < r) (G : RegMultigraph r) : IsStoch (walkK G) := by
  refine ⟨fun a b => by rw [walkK_apply]; positivity, fun a => ?_⟩
  simp only [walkK_apply]
  rw [← Finset.sum_div, ← Nat.cast_sum, G.row_sum a]
  exact div_self (Nat.cast_ne_zero.2 hr.ne')

theorem isStat_walkK {r : ℕ} (hr : 0 < r) (G : RegMultigraph r) :
    IsStat (fun _ => 1 / (Fintype.card G.V : ℝ)) (walkK G) := by
  intro j
  have e : ∑ i, G.adj i j = r := by
    rw [Finset.sum_congr rfl fun i _ => G.symm i j]
    exact G.row_sum j
  have e' : ∑ i, (G.adj i j : ℝ) = r := by exact_mod_cast e
  simp only [walkK_apply]
  rw [← Finset.mul_sum, ← Finset.sum_div, e', div_self (Nat.cast_ne_zero.2 hr.ne'), mul_one]

theorem energy_le_of_poincare {r : ℕ} (G : RegMultigraph r) {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} (hγ : PoincareBound G X γ) (y : G.V → X) :
    energy (fun _ => 1 / (Fintype.card G.V : ℝ) ^ 2) y ≤
      γ * kEnergy (fun _ => 1 / (Fintype.card G.V : ℝ)) (walkK G) y := by
  have h := hγ y
  have e1 : energy (fun _ => 1 / (Fintype.card G.V : ℝ) ^ 2) y =
      (∑ u, ∑ v, dist (y u) (y v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2 := by
    simp only [energy]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have e2 : kEnergy (fun _ => 1 / (Fintype.card G.V : ℝ)) (walkK G) y =
      (∑ u, ∑ v, (G.adj u v : ℝ) * dist (y u) (y v) ^ 2) / ((Fintype.card G.V : ℝ) * r) := by
    simp only [kEnergy, walkK_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [e1, e2, ← mul_div_assoc]
  exact h

theorem card_support_cesaro {r : ℕ} (hr : 0 < r) (G : RegMultigraph r) (t : ℕ) (i : G.V) :
    (Finset.univ.filter fun j => 0 < cesaro (walkK G) t i j).card ≤ (r + 1) ^ t := by
  have hP := isStoch_walkK hr G
  have hQB : ∀ a b, 0 < lazyK (walkK G) a b → 0 < lazyNat G.adj a b := by
    intro a b hab
    rw [lazyK_apply, walkK_apply] at hab
    rw [lazyNat_apply]
    by_cases hij : a = b
    · rw [ite_eq_left hij]
      omega
    · rw [ite_eq_right hij] at hab
      rw [ite_eq_right hij, zero_add]
      by_contra h0
      have h1 : G.adj a b = 0 := by omega
      rw [h1] at hab
      simp at hab
  have hpos : ∀ j, 0 < cesaro (walkK G) t i j → 0 < (lazyNat G.adj ^ t) i j := by
    intro j hj
    rw [cesaro_apply] at hj
    have hsum : 0 < ∑ h ∈ Finset.range t, (lazyK (walkK G) ^ (h + 1)) i j := by
      by_contra hcon
      push Not at hcon
      have : (∑ h ∈ Finset.range t, (lazyK (walkK G) ^ (h + 1)) i j) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hcon (Nat.cast_nonneg _)
      linarith
    obtain ⟨h, hh, hpos⟩ : ∃ h ∈ Finset.range t, 0 < (lazyK (walkK G) ^ (h + 1)) i j := by
      by_contra hcon
      push Not at hcon
      have := Finset.sum_nonpos hcon
      linarith
    have h1 : 0 < (lazyNat G.adj ^ (h + 1)) i j :=
      pos_pow_of_pos (isStoch_lazyK hP) hQB (h + 1) i j hpos
    have hmono : Monotone fun k => (lazyNat G.adj ^ k) i j :=
      monotone_nat_of_le_succ fun k => lazyNat_pow_mono G.adj k i j
    exact lt_of_lt_of_le h1 (hmono (Nat.succ_le_of_lt (Finset.mem_range.1 hh)))
  calc (Finset.univ.filter fun j => 0 < cesaro (walkK G) t i j).card
      ≤ (Finset.univ.filter fun j => 0 < (lazyNat G.adj ^ t) i j).card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j,
          hpos j (Finset.mem_filter.1 hj).2⟩
    _ ≤ ∑ j, (lazyNat G.adj ^ t) i j := card_pos_le_sum _
    _ = (r + 1) ^ t := lazyNat_pow_rowsum G.adj G.row_sum t i

end Walk

section Rounding

variable {U : Type*} [Fintype U] [DecidableEq U]

def roundUp (n : ℕ) (S : Matrix U U ℝ) (u v : U) : ℕ := ⌈(n : ℝ) * S u v / 2⌉₊

def roundM (n : ℕ) (S : Matrix U U ℝ) (u v : U) : ℕ :=
  if u = v then n - ∑ v' ∈ Finset.univ.erase u, roundUp n S u v' else roundUp n S u v

omit [DecidableEq U] in
theorem roundUp_le (n : ℕ) {S : Matrix U U ℝ} (hS : IsStoch S) (u v : U) :
    (roundUp n S u v : ℝ) ≤ n * S u v / 2 + if 0 < S u v then 1 else 0 := by
  unfold roundUp
  split_ifs with h
  · have h0 : 0 ≤ (n : ℝ) * S u v / 2 := by
      have := hS.1 u v
      positivity
    exact (Nat.ceil_lt_add_one h0).le
  · have h1 : S u v = 0 := le_antisymm (not_lt.1 h) (hS.1 u v)
    rw [h1, mul_zero, zero_div, Nat.ceil_zero, Nat.cast_zero, add_zero]

omit [DecidableEq U] in
theorem roundUp_rowsum {n : ℕ} {S : Matrix U U ℝ} (hS : IsStoch S) {K : ℕ}
    (hsupp : ∀ u, (Finset.univ.filter fun v => 0 < S u v).card ≤ K) (hK : 2 * K ≤ n) (u : U) :
    ∑ v, roundUp n S u v ≤ n := by
  have h1 : ∑ v, (roundUp n S u v : ℝ) ≤ n := by
    calc ∑ v, (roundUp n S u v : ℝ)
        ≤ ∑ v, ((n : ℝ) * S u v / 2 + if 0 < S u v then 1 else 0) :=
          Finset.sum_le_sum fun v _ => roundUp_le n hS u v
      _ = (n : ℝ) / 2 * ∑ v, S u v + (Finset.univ.filter fun v => 0 < S u v).card := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ n := by
          rw [hS.2 u, mul_one]
          have h2 : ((Finset.univ.filter fun v => 0 < S u v).card : ℝ) ≤ K := by
            exact_mod_cast hsupp u
          have h3 : (2 * K : ℝ) ≤ n := by exact_mod_cast hK
          linarith
  exact_mod_cast h1

theorem roundM_rowsum {n : ℕ} {S : Matrix U U ℝ} (hrow : ∀ u, ∑ v, roundUp n S u v ≤ n)
    (u : U) : ∑ v, roundM n S u v = n := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have h1 : ∑ v ∈ Finset.univ.erase u, roundM n S u v =
      ∑ v ∈ Finset.univ.erase u, roundUp n S u v :=
    Finset.sum_congr rfl fun v hv => by
      unfold roundM
      rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hv))]
  rw [h1]
  unfold roundM
  rw [ite_eq_left rfl]
  have h2 := hrow u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h2
  omega

theorem roundUp_le_roundM {n : ℕ} {S : Matrix U U ℝ} (hrow : ∀ u, ∑ v, roundUp n S u v ≤ n)
    (u v : U) : roundUp n S u v ≤ roundM n S u v := by
  unfold roundM
  split_ifs with h
  · rw [← h]
    have h2 := hrow u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h2
    omega
  · exact le_rfl

theorem roundM_symm {n : ℕ} {S : Matrix U U ℝ} (hS : ∀ u v, S u v = S v u) (u v : U) :
    roundM n S u v = roundM n S v u := by
  unfold roundM
  by_cases h : u = v
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    unfold roundUp
    rw [hS u v]

theorem le_two_roundM {n : ℕ} (hn : 0 < n) {S : Matrix U U ℝ}
    (hrow : ∀ u, ∑ v, roundUp n S u v ≤ n) (u v : U) :
    S u v ≤ 2 * (roundM n S u v : ℝ) / n := by
  have h1 : (n : ℝ) * S u v / 2 ≤ roundUp n S u v := Nat.le_ceil _
  have h2 : (roundUp n S u v : ℝ) ≤ roundM n S u v := by
    exact_mod_cast roundUp_le_roundM hrow u v
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  linarith

end Rounding

section Matching

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

def blockEquiv (m : U → U → ℕ) (hrow : ∀ u, ∑ v, m u v = Fintype.card W) (u : U) :
    W ≃ Σ v : U, Fin (m u v) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sigma]; simp [hrow u])

omit [DecidableEq U] [Fintype U] in
def halfSwap (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u) :
    Equiv.Perm (Σ u : U, Σ v : U, Fin (m u v)) where
  toFun t := ⟨t.2.1, t.1, Fin.cast (hm _ _) t.2.2⟩
  invFun t := ⟨t.2.1, t.1, Fin.cast (hm _ _) t.2.2⟩
  left_inv t := by
    rcases t with ⟨u, v, k⟩
    simp
  right_inv t := by
    rcases t with ⟨u, v, k⟩
    simp

omit [DecidableEq U] [Fintype U] in
theorem halfSwap_invol (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (t : Σ u : U, Σ v : U, Fin (m u v)) : halfSwap m hm (halfSwap m hm t) = t :=
  (halfSwap m hm).right_inv t

def blockE (m : U → U → ℕ) (hrow : ∀ u, ∑ v, m u v = Fintype.card W) :
    U × W ≃ Σ u : U, Σ v : U, Fin (m u v) :=
  (Equiv.sigmaEquivProd U W).symm.trans (Equiv.sigmaCongrRight (blockEquiv m hrow))

def matchPerm (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card W) : Equiv.Perm (U × W) :=
  (blockE m hrow).trans ((halfSwap m hm).trans (blockE m hrow).symm)

theorem conj_invol {α β : Type*} (E : α ≃ β) (σ : Equiv.Perm β) (hσ : ∀ t, σ (σ t) = t)
    (p : α) : (E.trans (σ.trans E.symm)) ((E.trans (σ.trans E.symm)) p) = p := by
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, hσ, Equiv.symm_apply_apply]

omit [DecidableEq U] [DecidableEq W] in
theorem matchPerm_invol (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card W) (p : U × W) :
    matchPerm m hm hrow (matchPerm m hm hrow p) = p :=
  conj_invol (blockE m hrow) (halfSwap m hm) (halfSwap_invol m hm) p

omit [DecidableEq U] [DecidableEq W] in
theorem matchPerm_fst (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card W) (u : U) (i : W) :
    (matchPerm m hm hrow (u, i)).1 = (blockEquiv m hrow u i).1 := rfl

omit [DecidableEq U] [DecidableEq W] in
theorem sum_matchPerm_fst (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card W) (u : U) (F : U → ℝ) :
    ∑ i, F (matchPerm m hm hrow (u, i)).1 = ∑ v, (m u v : ℝ) * F v := by
  simp only [matchPerm_fst]
  rw [Equiv.sum_comp (blockEquiv m hrow u) (fun a => F a.1), Fintype.sum_sigma]
  simp

omit [DecidableEq U] [DecidableEq W] in
theorem match_bound (m : U → U → ℕ) (hm : ∀ u v, m u v = m v u)
    (hrow : ∀ u, ∑ v, m u v = Fintype.card W) {X : Type*} [PseudoMetricSpace X]
    (x : U × W → X) (z : U → X) :
    ∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2 ≤
      3 * (2 * ∑ p, dist (x p) (z p.1) ^ 2 + ∑ p, dist (x p) (x (matchPerm m hm hrow p)) ^ 2) := by
  have e1 : ∑ u, ∑ v, (m u v : ℝ) * dist (z u) (z v) ^ 2 =
      ∑ p, dist (z p.1) (z (matchPerm m hm hrow p).1) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (sum_matchPerm_fst m hm hrow u (fun v => dist (z u) (z v) ^ 2)).symm
  have e2 : ∑ p, dist (x (matchPerm m hm hrow p)) (z (matchPerm m hm hrow p).1) ^ 2 =
      ∑ p, dist (x p) (z p.1) ^ 2 :=
    Equiv.sum_comp (matchPerm m hm hrow) (fun p => dist (x p) (z p.1) ^ 2)
  have h : ∀ p, dist (z p.1) (z (matchPerm m hm hrow p).1) ^ 2 ≤
      3 * (dist (x p) (z p.1) ^ 2 + dist (x p) (x (matchPerm m hm hrow p)) ^ 2 +
        dist (x (matchPerm m hm hrow p)) (z (matchPerm m hm hrow p).1) ^ 2) := by
    intro p
    have h1 := sq_dist_le_three (z p.1) (x p) (x (matchPerm m hm hrow p))
      (z (matchPerm m hm hrow p).1)
    rw [dist_comm (z p.1) (x p)] at h1
    exact h1
  rw [e1]
  calc ∑ p, dist (z p.1) (z (matchPerm m hm hrow p).1) ^ 2
      ≤ ∑ p, 3 * (dist (x p) (z p.1) ^ 2 + dist (x p) (x (matchPerm m hm hrow p)) ^ 2 +
        dist (x (matchPerm m hm hrow p)) (z (matchPerm m hm hrow p).1) ^ 2) :=
        Finset.sum_le_sum fun p _ => h p
    _ = 3 * (2 * ∑ p, dist (x p) (z p.1) ^ 2 +
          ∑ p, dist (x p) (x (matchPerm m hm hrow p)) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e2]
        ring

end Matching

section Graph

variable {d : ℕ}

def stepAdj (G : RegMultigraph d) {U : Type*} [DecidableEq U] (ι : U × G.V → U × G.V)
    (p q : U × G.V) : ℕ :=
  (if p.1 = q.1 then G.adj p.2 q.2 else 0) + (if ι p = q then d else 0)

theorem stepAdj_symm (G : RegMultigraph d) {U : Type*} [DecidableEq U] (ι : U × G.V → U × G.V)
    (hι : ∀ p, ι (ι p) = p) (p q : U × G.V) : stepAdj G ι p q = stepAdj G ι q p := by
  unfold stepAdj
  congr 1
  · by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h.symm, G.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · have hiff : ι p = q ↔ ι q = p :=
      ⟨fun h => by rw [← h, hι], fun h => by rw [← h, hι]⟩
    by_cases h : ι p = q
    · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (hiff.2 h')]

theorem stepAdj_row_sum (G : RegMultigraph d) {U : Type*} [Fintype U] [DecidableEq U]
    (ι : U × G.V → U × G.V) (p : U × G.V) : ∑ q, stepAdj G ι p q = 2 * d := by
  have h1 : ∑ q : U × G.V, (if p.1 = q.1 then G.adj p.2 q.2 else 0) = d := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_eq_single p.1]
    · have e : ∀ y, (if p.1 = p.1 then G.adj p.2 y else 0) = G.adj p.2 y := fun y =>
        ite_eq_left rfl
      rw [Finset.sum_congr rfl fun y _ => e y]
      exact G.row_sum p.2
    · intro v _ hv
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Ne.symm hv)
    · intro h
      exact absurd (Finset.mem_univ _) h
  unfold stepAdj
  rw [Finset.sum_add_distrib, h1, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  ring

theorem stepAdj_energy (G : RegMultigraph d) {U : Type*} [Fintype U] [DecidableEq U]
    (ι : U × G.V → U × G.V) {X : Type*} [PseudoMetricSpace X] (x : U × G.V → X) :
    ∑ p, ∑ q, (stepAdj G ι p q : ℝ) * dist (x p) (x q) ^ 2 =
      ∑ u, ∑ i, ∑ j, (G.adj i j : ℝ) * dist (x (u, i)) (x (u, j)) ^ 2 +
        d * ∑ p, dist (x p) (x (ι p)) ^ 2 := by
  have e : ∀ p q, (stepAdj G ι p q : ℝ) * dist (x p) (x q) ^ 2 =
      (if p.1 = q.1 then (G.adj p.2 q.2 : ℝ) * dist (x p) (x q) ^ 2 else 0) +
        (if ι p = q then (d : ℝ) * dist (x p) (x q) ^ 2 else 0) := by
    intro p q
    unfold stepAdj
    push_cast
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_eq_single u]
    · exact Finset.sum_congr rfl fun j _ => ite_eq_left rfl
    · intro v _ hv
      exact Finset.sum_eq_zero fun j _ => ite_eq_right (Ne.symm hv)
    · intro h
      exact absurd (Finset.mem_univ u) h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

def stepGraph (G : RegMultigraph d) (Gh : RegMultigraph (2 * d)) (m : Gh.V → Gh.V → ℕ)
    (hm : ∀ u v, m u v = m v u) (hrow : ∀ u, ∑ v, m u v = Fintype.card G.V) :
    RegMultigraph (2 * d) where
  V := Gh.V × G.V
  adj := stepAdj G (matchPerm m hm hrow)
  symm := stepAdj_symm G (matchPerm m hm hrow) (matchPerm_invol m hm hrow)
  row_sum := stepAdj_row_sum G (matchPerm m hm hrow)

end Graph

section Bounds

theorem min_row_le {d : ℕ} (hd : 0 < d) (G : RegMultigraph d) {X : Type*} [PseudoMetricSpace X]
    {β : ℝ} (hβ : PoincareBound G X β) (f : G.V → X) (j₀ : G.V)
    (hj₀ : ∀ j, ∑ i, dist (f j₀) (f i) ^ 2 ≤ ∑ i, dist (f j) (f i) ^ 2) :
    (d : ℝ) * ∑ i, dist (f i) (f j₀) ^ 2 ≤
      β * ∑ i, ∑ j, (G.adj i j : ℝ) * dist (f i) (f j) ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card G.V := Nat.cast_pos.2 Fintype.card_pos
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h1 := hβ f
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  have hsum : (Fintype.card G.V : ℝ) * ∑ i, dist (f j₀) (f i) ^ 2 ≤
      ∑ j, ∑ i, dist (f j) (f i) ^ 2 := by
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj₀ j
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact h2
  have hT : ∑ i, dist (f i) (f j₀) ^ 2 = ∑ i, dist (f j₀) (f i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [dist_comm]
  rw [hT]
  have h3 := mul_le_mul_of_nonneg_left hsum
    (by positivity : (0 : ℝ) ≤ (Fintype.card G.V : ℝ) * d)
  have h4 : (Fintype.card G.V : ℝ) ^ 2 * ((d : ℝ) * ∑ i, dist (f j₀) (f i) ^ 2) ≤
      (Fintype.card G.V : ℝ) ^ 2 * (β * ∑ i, ∑ j, (G.adj i j : ℝ) * dist (f i) (f j) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

theorem total_bound {U W : Type*} [Fintype U] [Fintype W] {X : Type*} [PseudoMetricSpace X]
    (x : U × W → X) (z : U → X) :
    ∑ p, ∑ q, dist (x p) (x q) ^ 2 ≤
      6 * ((Fintype.card U : ℝ) * Fintype.card W) * ∑ p, dist (x p) (z p.1) ^ 2 +
        3 * (Fintype.card W : ℝ) ^ 2 * ∑ u, ∑ v, dist (z u) (z v) ^ 2 := by
  have e1 : ∑ p : U × W, ∑ _q : U × W, dist (x p) (z p.1) ^ 2 =
      ((Fintype.card U : ℝ) * Fintype.card W) * ∑ p, dist (x p) (z p.1) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    rw [Finset.mul_sum]
  have e2 : ∑ _p : U × W, ∑ q : U × W, dist (z q.1) (x q) ^ 2 =
      ((Fintype.card U : ℝ) * Fintype.card W) * ∑ p, dist (x p) (z p.1) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [dist_comm]
  have e3 : ∑ p : U × W, ∑ q : U × W, dist (z p.1) (z q.1) ^ 2 =
      (Fintype.card W : ℝ) ^ 2 * ∑ u, ∑ v, dist (z u) (z v) ^ 2 := by
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have h : ∀ p q, dist (x p) (x q) ^ 2 ≤
      3 * (dist (x p) (z p.1) ^ 2 + dist (z p.1) (z q.1) ^ 2 + dist (z q.1) (x q) ^ 2) :=
    fun p q => sq_dist_le_three (x p) (z p.1) (z q.1) (x q)
  calc ∑ p, ∑ q, dist (x p) (x q) ^ 2
      ≤ ∑ p, ∑ q, 3 * (dist (x p) (z p.1) ^ 2 + dist (z p.1) (z q.1) ^ 2 +
          dist (z q.1) (x q) ^ 2) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h p q
    _ = 3 * (∑ p : U × W, ∑ _q : U × W, dist (x p) (z p.1) ^ 2 +
          ∑ p : U × W, ∑ q : U × W, dist (z p.1) (z q.1) ^ 2 +
          ∑ _p : U × W, ∑ q : U × W, dist (z q.1) (x q) ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = _ := by
        rw [e1, e2, e3]
        ring

theorem smoothing_graph {r : ℕ} (hr : 0 < r) (G : RegMultigraph r) {X : Type*} [MetricSpace X]
    [CompleteSpace X] [IsHadamard X] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : PoincareBound G X γ) {s : ℕ}
    (hs : 1 ≤ s) (z : G.V → X) :
    ∑ u, ∑ v, dist (z u) (z v) ^ 2 ≤ 96 * (1 + γ / (2 * s)) *
      ((Fintype.card G.V : ℝ) *
        ∑ u, ∑ v, cesaro (walkK G) (2 * s) u v * dist (z u) (z v) ^ 2) := by
  have : Nonempty X := ⟨z (Classical.arbitrary G.V)⟩
  have hN : (0 : ℝ) < Fintype.card G.V := Nat.cast_pos.2 Fintype.card_pos
  have hinv : (Fintype.card G.V : ℝ) * (Fintype.card G.V : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN.ne'
  have hmarg : ∀ i : G.V, ∑ _j : G.V, 1 / (Fintype.card G.V : ℝ) ^ 2 =
      1 / (Fintype.card G.V : ℝ) := by
    intro i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card G.V : ℝ) * (1 / (Fintype.card G.V : ℝ) ^ 2)
        = (Fintype.card G.V : ℝ) * (Fintype.card G.V : ℝ)⁻¹ * (1 / (Fintype.card G.V : ℝ)) := by
          ring
      _ = 1 / (Fintype.card G.V : ℝ) := by rw [hinv, one_mul]
  have h := smoothing_pair (isStoch_walkK hr G) (π := fun _ => 1 / (Fintype.card G.V : ℝ))
    (fun _ => by positivity) (isStat_walkK hr G) hs
    (D := fun _ => 1 / (Fintype.card G.V : ℝ) ^ 2) (fun _ => by positivity) hmarg hmarg hγ0
    (energy_le_of_poincare G hγ) z
  have e1 : energy (fun _ => 1 / (Fintype.card G.V : ℝ) ^ 2) z =
      (∑ u, ∑ v, dist (z u) (z v) ^ 2) / (Fintype.card G.V : ℝ) ^ 2 := by
    simp only [energy]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have e2 : kEnergy (fun _ => 1 / (Fintype.card G.V : ℝ)) (cesaro (walkK G) (2 * s)) z =
      (∑ u, ∑ v, cesaro (walkK G) (2 * s) u v * dist (z u) (z v) ^ 2) /
        (Fintype.card G.V : ℝ) := by
    simp only [kEnergy]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [e1, e2, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  calc 96 * (1 + γ / (2 * s)) *
        ((∑ u, ∑ v, cesaro (walkK G) (2 * s) u v * dist (z u) (z v) ^ 2) /
          (Fintype.card G.V : ℝ)) * (Fintype.card G.V : ℝ) ^ 2
      = 96 * (1 + γ / (2 * s)) * ((Fintype.card G.V : ℝ) *
          ∑ u, ∑ v, cesaro (walkK G) (2 * s) u v * dist (z u) (z v) ^ 2) *
          ((Fintype.card G.V : ℝ) * (Fintype.card G.V : ℝ)⁻¹) := by ring
    _ = _ := by rw [hinv, mul_one]

theorem step_arith {N n d b ρ Sx Sv Sz Rz Ain Am : ℝ} (hN : 0 < N) (hn : 0 < n) (hd : 0 < d)
    (hb : 1 ≤ b) (hρ : 0 ≤ ρ) (hAm : 0 ≤ Am) (h1 : d * Sv ≤ b * Ain)
    (h2 : Rz ≤ 3 * (2 * Sv + Am)) (h3 : Sx ≤ 6 * (N * n) * Sv + 3 * n ^ 2 * Sz)
    (h4 : n * Sz ≤ ρ * N * Rz) :
    d * Sx ≤ (N * n) * ((6 + 18 * ρ) * b) * (Ain + d * Am) := by
  have e1 : n * Sz ≤ ρ * N * (3 * (2 * Sv + Am)) :=
    h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have e1' := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 3 * n)
  have e2 : Sx ≤ (N * n) * ((6 + 18 * ρ) * Sv + 9 * ρ * Am) := by linarith
  have e3 := mul_le_mul_of_nonneg_left e2 hd.le
  have e4 : (N * n) * ((6 + 18 * ρ) * (d * Sv)) ≤ (N * n) * ((6 + 18 * ρ) * (b * Ain)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
  have e5' := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 6 + 18 * ρ)
  have e5 : 9 * ρ ≤ (6 + 18 * ρ) * b := by linarith
  have e6 : (N * n) * (9 * ρ * (d * Am)) ≤ (N * n) * ((6 + 18 * ρ) * b * (d * Am)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e5 (by positivity)) (by positivity)
  linarith

end Bounds

end

end B0039
