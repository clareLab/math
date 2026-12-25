module

public import B0118.Sparsification.PartialColouringBound
public import B0118.Colouring.PartialColouring

@[expose] public section

namespace B0118

open Finset Matrix

noncomputable section

variable {n : ℕ}

def pairSet (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)]
    (w : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1 < e.2 ∧ A e.1 e.2 ∧ w e.1 e.2 ≠ 0

theorem sum_sum_eq_two_mul_sum_lt (s : Fin n → Fin n → ℝ) (hs : ∀ i j, s j i = s i j)
    (hd : ∀ i, s i i = 0) :
    ∑ i, ∑ j, s i j = 2 * ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.1 < e.2), s e.1 e.2 := by
  have hf : ∀ i j, s i j = (if i < j then s i j else 0) + (if j < i then s j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_gt h), add_zero]
    · subst h
      simp [hd]
    · rw [ite_eq_right (not_lt_of_gt h), ite_eq_left h, zero_add, hs]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hf i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then s j i else 0)]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  ring

theorem dirichletEnergy_eq_sum_lt {u : Matrix (Fin n) (Fin n) ℝ} (hu : u.IsSymm)
    (f : Fin n → ℝ) :
    dirichletEnergy u f =
      ∑ e ∈ univ.filter (fun e : Fin n × Fin n => e.1 < e.2), u e.1 e.2 * (f e.1 - f e.2) ^ 2 := by
  unfold dirichletEnergy
  rw [sum_sum_eq_two_mul_sum_lt (fun i j => u i j * (f i - f j) ^ 2)
    (fun i j => by rw [hu.apply j i]; ring) (fun i => by simp)]
  ring

theorem restrictPairs_isSymm {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i) :
    (restrictPairs A w).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  rw [transpose_apply, restrictPairs_apply, restrictPairs_apply]
  by_cases h : A i j
  · rw [ite_eq_left (hA i j h), ite_eq_left h, hw.apply]
  · rw [ite_eq_right fun h' => h (hA j i h'), ite_eq_right h]

theorem dirichletEnergy_restrictPairs {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm)
    (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (f : Fin n → ℝ) :
    dirichletEnergy (restrictPairs A w) f =
      ∑ e : pairSet A w, w e.1.1 e.1.2 * (f e.1.1 - f e.1.2) ^ 2 := by
  rw [dirichletEnergy_eq_sum_lt (restrictPairs_isSymm hw A hA),
    Finset.sum_coe_sort (pairSet A w) (fun e => w e.1 e.2 * (f e.1 - f e.2) ^ 2), pairSet,
    Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [restrictPairs_apply]
  by_cases h1 : e.1 < e.2 <;> by_cases h2 : A e.1 e.2 <;> by_cases h3 : w e.1 e.2 = 0 <;>
    simp [h1, h2, h3]

theorem exists_sign_count {E : Type} [Fintype E] [DecidableEq E] {x : E → ℝ} {m : ℕ}
    (hx : 3 * m ≤ 4 * (univ.filter fun e => |x e| = 1).card) :
    ∃ σ : ℝ, |σ| = 1 ∧ 3 * m ≤ 8 * (univ.filter fun e => σ * x e = -1).card := by
  have hsub : (univ.filter fun e => |x e| = 1) ⊆
      (univ.filter fun e => x e = 1) ∪ (univ.filter fun e => x e = -1) := by
    intro e he
    rw [mem_filter] at he
    rw [mem_union, mem_filter, mem_filter]
    rcases (abs_eq zero_le_one).1 he.2 with h | h
    · exact Or.inl ⟨mem_univ _, h⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  by_cases hneg : 3 * m ≤ 8 * (univ.filter fun e => x e = -1).card
  · refine ⟨1, abs_one, ?_⟩
    simpa using hneg
  · refine ⟨-1, by simp, ?_⟩
    have e : (univ.filter fun e => -1 * x e = -1) = univ.filter fun e => x e = 1 := by
      ext e
      simp only [mem_filter, mem_univ, true_and, neg_one_mul, neg_inj]
    rw [e]
    omega

theorem eq_of_laplacian_eigenvalue_eq_zero {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    {U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (h1 : Uᵀ * U = 1)
    (hdec : laplacian (restrictPairs A w) = U * diagonal lam * Uᵀ) {k : Fin n}
    (hk : lam k = 0) (e : pairSet A w) : U e.1.1 k = U e.1.2 k := by
  set u : Fin n → ℝ := fun i => U i k
  have hUu : Uᵀ *ᵥ u = Pi.single k 1 := by
    funext l
    have := congrFun (congrFun h1 l) k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at this
    simp only [mulVec, dotProduct, transpose_apply, u, this, Pi.single_apply]
  have hE : dirichletEnergy (restrictPairs A w) u = 0 := by
    rw [← dotProduct_laplacian_mulVec _ (restrictPairs_isSymm hw.1 A hA), hdec,
      dotProduct_conj_mulVec, hUu, dotProduct_diagonal_mulVec]
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl])
      (fun h => absurd (mem_univ k) h)]
    simp [hk]
  rw [dirichletEnergy_restrictPairs hw.1 A hA] at hE
  have hnn : ∀ e' ∈ (univ : Finset (pairSet A w)),
      0 ≤ w e'.1.1 e'.1.2 * (u e'.1.1 - u e'.1.2) ^ 2 :=
    fun e' _ => mul_nonneg (hw.2.2 _ _) (sq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hE e (mem_univ _)
  have hwe : w e.1.1 e.1.2 ≠ 0 := (mem_filter.1 e.2).2.2.2
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h hwe
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    exact sub_eq_zero.1 this

theorem mem_pairSet {A : Fin n → Fin n → Prop} [∀ i j, Decidable (A i j)]
    {w : Matrix (Fin n) (Fin n) ℝ} {e : Fin n × Fin n} :
    e ∈ pairSet A w ↔ e.1 < e.2 ∧ A e.1 e.2 ∧ w e.1 e.2 ≠ 0 := by
  simp [pairSet]

theorem exists_spectral_colouring (hn : 0 < n) {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsWeight w)
    (A : Fin n → Fin n → Prop) [∀ i j, Decidable (A i j)] (hA : ∀ i j, A i j → A j i)
    (hm : 48 ≤ (pairSet A w).card) :
    ∃ h : Matrix (Fin n) (Fin n) ℝ, h.IsSymm ∧ (∀ i j, h i j ≠ 0 → A i j ∧ w i j ≠ 0) ∧
      (∀ i j, |h i j| ≤ w i j) ∧
      (∀ f, |dirichletEnergy h f| ≤ 1026 * Real.sqrt n / Real.sqrt (pairSet A w).card *
        dirichletEnergy (restrictPairs A w) f) ∧
      3 * (pairSet A w).card ≤
        8 * ((pairSet A w).filter fun e => h e.1 e.2 = -w e.1 e.2).card := by
  have hwAs := restrictPairs_isSymm hw.1 A hA
  have hwA0 : ∀ i j, 0 ≤ restrictPairs A w i j := fun i j => by
    rw [restrictPairs_apply]
    split_ifs
    · exact hw.2.2 i j
    · exact le_rfl
  have hL : (laplacian (restrictPairs A w)).PosSemidef :=
    posSemidef_laplacian hwAs fun g => dirichletEnergy_nonneg hwA0 g
  obtain ⟨U, lam, hlam, hU1, hU2, hdec⟩ := exists_orthogonal_spectral hL
  have hspec : ∀ g, dirichletEnergy (restrictPairs A w) g = ∑ k, lam k * (Uᵀ *ᵥ g) k ^ 2 := by
    intro g
    rw [← dotProduct_laplacian_mulVec _ hwAs, hdec, dotProduct_conj_mulVec,
      dotProduct_diagonal_mulVec]
  set r : Fin n → ℝ := fun k => (Real.sqrt (lam k))⁻¹ with hr
  set a : pairSet A w → Fin n → ℝ :=
    fun e k => r k * Real.sqrt (w e.1.1 e.1.2) * (U e.1.1 k - U e.1.2 k) with ha
  have hdot : ∀ (e : pairSet A w) (v : Fin n → ℝ), a e ⬝ᵥ v = Real.sqrt (w e.1.1 e.1.2) *
      ((U *ᵥ fun k => r k * v k) e.1.1 - (U *ᵥ fun k => r k * v k) e.1.2) := by
    intro e v
    simp only [ha, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hrl : ∀ k, lam k * r k ^ 2 ≤ 1 := by
    intro k
    by_cases h0 : lam k = 0
    · rw [h0, zero_mul]
      exact zero_le_one
    · simp only [hr]
      rw [inv_pow, Real.sq_sqrt (hlam k), mul_inv_cancel₀ h0]
  have hframe : ∀ v, ∑ e, (a e ⬝ᵥ v) ^ 2 ≤ v ⬝ᵥ v := by
    intro v
    have h1 : ∑ e, (a e ⬝ᵥ v) ^ 2 =
        dirichletEnergy (restrictPairs A w) (U *ᵥ fun k => r k * v k) := by
      rw [dirichletEnergy_restrictPairs hw.1 A hA]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hdot, mul_pow, Real.sq_sqrt (hw.2.2 _ _)]
    have hUg : Uᵀ *ᵥ (U *ᵥ fun k => r k * v k) = fun k => r k * v k := by
      rw [mulVec_mulVec, hU1, one_mulVec]
    rw [h1, hspec, hUg, dotProduct_self_eq_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_right (hrl k) (sq_nonneg (v k))
    calc lam k * (r k * v k) ^ 2 = lam k * r k ^ 2 * v k ^ 2 := by ring
      _ ≤ 1 * v k ^ 2 := this
      _ = v k ^ 2 := one_mul _
  obtain ⟨x, hx1, hcount, hbound⟩ := exists_partial_colouring hn hframe
    (by rw [Fintype.card_coe]; exact hm)
  obtain ⟨σ, hσ, hσc⟩ := exists_sign_count hcount
  set X : Fin n × Fin n → ℝ :=
    fun p => if hp : p ∈ pairSet A w then σ * x ⟨p, hp⟩ else 0 with hX
  have hX1 : ∀ p, |X p| ≤ 1 := by
    intro p
    simp only [hX]
    split_ifs with hp
    · rw [abs_mul, hσ, one_mul]
      exact hx1 _
    · simp
  have hXs : ∀ p, X p ≠ 0 → p ∈ pairSet A w := by
    intro p hp
    by_contra h
    exact hp (by simp only [hX, dite_eq_right h])
  set h : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => w i j * (if i < j then X (i, j) else X (j, i)) with hh
  have hhapply : ∀ i j, h i j = w i j * (if i < j then X (i, j) else X (j, i)) :=
    fun i j => rfl
  have hhs : h.IsSymm := by
    unfold Matrix.IsSymm
    ext i j
    rw [transpose_apply, hhapply, hhapply, hw.1.apply]
    rcases lt_trichotomy i j with hij | hij | hij
    · rw [ite_eq_right (not_lt_of_gt hij), ite_eq_left hij]
    · subst hij
      rfl
    · rw [ite_eq_left hij, ite_eq_right (not_lt_of_gt hij)]
  have hsupp : ∀ i j, h i j ≠ 0 → A i j ∧ w i j ≠ 0 := by
    intro i j hij
    rw [hhapply] at hij
    have hw0 : w i j ≠ 0 := left_ne_zero_of_mul hij
    have hX0 := right_ne_zero_of_mul hij
    refine ⟨?_, hw0⟩
    split_ifs at hX0 with hlt
    · exact (mem_pairSet.1 (hXs _ hX0)).2.1
    · exact hA j i (mem_pairSet.1 (hXs _ hX0)).2.1
  have habs : ∀ i j, |h i j| ≤ w i j := by
    intro i j
    rw [hhapply, abs_mul, abs_of_nonneg (hw.2.2 i j)]
    have : |if i < j then X (i, j) else X (j, i)| ≤ 1 := by
      split_ifs
      · exact hX1 _
      · exact hX1 _
    calc w i j * |if i < j then X (i, j) else X (j, i)| ≤ w i j * 1 :=
          mul_le_mul_of_nonneg_left this (hw.2.2 i j)
      _ = w i j := mul_one _
  have hsub : pairSet A w ⊆ univ.filter (fun e : Fin n × Fin n => e.1 < e.2) := by
    intro e he
    exact mem_filter.2 ⟨mem_univ _, (mem_pairSet.1 he).1⟩
  have henergy : ∀ f, dirichletEnergy h f =
      σ * ∑ e : pairSet A w, x e * (Real.sqrt (w e.1.1 e.1.2) * (f e.1.1 - f e.1.2)) ^ 2 := by
    intro f
    rw [dirichletEnergy_eq_sum_lt hhs, Finset.mul_sum]
    have hs := Finset.sum_subset hsub (f := fun e => h e.1 e.2 * (f e.1 - f e.2) ^ 2)
      (fun p hp hpE => by
        rw [hhapply, ite_eq_left (mem_filter.1 hp).2]
        simp only [hX, Prod.mk.eta, dite_eq_right hpE, mul_zero, zero_mul])
    rw [← hs, ← Finset.sum_coe_sort (pairSet A w)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hlt := (mem_pairSet.1 e.2).1
    rw [hhapply, ite_eq_left hlt]
    simp only [hX, Prod.mk.eta, dite_eq_left e.2, Subtype.coe_eta]
    rw [mul_pow, Real.sq_sqrt (hw.2.2 _ _)]
    ring
  refine ⟨h, hhs, hsupp, habs, fun f => ?_, ?_⟩
  · set g := Uᵀ *ᵥ f with hg
    set v : Fin n → ℝ := fun k => Real.sqrt (lam k) * g k with hv
    have hf : f = U *ᵥ g := by
      rw [hg, mulVec_mulVec, hU2, one_mulVec]
    have hav : ∀ e : pairSet A w, a e ⬝ᵥ v =
        Real.sqrt (w e.1.1 e.1.2) * (f e.1.1 - f e.1.2) := by
      intro e
      rw [hdot]
      congr 1
      have key : ∀ k, U e.1.1 k * (r k * v k) - U e.1.2 k * (r k * v k) =
          U e.1.1 k * g k - U e.1.2 k * g k := by
        intro k
        by_cases h0 : lam k = 0
        · rw [eq_of_laplacian_eigenvalue_eq_zero hw A hA hU1 hdec h0 e]
          ring
        · have hrv : r k * v k = g k := by
            simp only [hr, hv]
            rw [← mul_assoc, inv_mul_cancel₀
              (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hlam k) (Ne.symm h0))), one_mul]
          rw [hrv]
      conv_rhs => rw [hf]
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => key k
    have hvv : v ⬝ᵥ v = dirichletEnergy (restrictPairs A w) f := by
      rw [hspec, dotProduct_self_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hv]
      rw [mul_pow, Real.sq_sqrt (hlam k)]
    rw [henergy, abs_mul, hσ, one_mul, ← hvv]
    have hb := hbound v
    simp only [hav] at hb
    rw [Fintype.card_coe] at hb
    exact hb
  · have hmap : (univ.filter fun e : pairSet A w => σ * x e = -1).card ≤
        ((pairSet A w).filter fun e => h e.1 e.2 = -w e.1 e.2).card := by
      refine Finset.card_le_card_of_injOn (fun e : pairSet A w => e.1) ?_
        Subtype.val_injective.injOn
      intro e he
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at he ⊢
      refine ⟨e.2, ?_⟩
      rw [hhapply, ite_eq_left (mem_pairSet.1 e.2).1]
      simp only [hX, Prod.mk.eta, dite_eq_left e.2, Subtype.coe_eta, he]
      ring
    rw [Fintype.card_coe] at hσc
    omega

end

end B0118
