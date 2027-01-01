module

public import B0205.GroupRing.TwistedArray
public import B0194.Rank.RegularTwist
public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0205.GroupRing

open Matrix MonoidAlgebra B0194
open scoped Classical

variable {K E Q C : Type*} [Group K] [DivisionRing E] [Group Q] [Fintype Q] [Group C]
  [Fintype C] {m n : ℕ}

omit [Fintype Q] in
theorem permutationTwist_eq_zero (q : K →* Q) (B : Mat (MonoidAlgebra E K) m n) {i : Fin m}
    {j : Fin n} {x y : Q} (h : ∀ g ∈ (B i j).coeff.support, q g * y ≠ x) :
    permutationTwist q B (i, x) (j, y) = 0 := by
  simp only [permutationTwist, Finsupp.sum]
  exact Finset.sum_eq_zero fun g hg => ite_eq_right (h g hg)

def shiftEquiv (ι : Type*) (a : Q → C) : ι × (Q × C) ≃ (ι × Q) × C where
  toFun p := ((p.1, p.2.1), (a p.2.1)⁻¹ * p.2.2)
  invFun r := (r.1.1, (r.1.2, a r.1.2 * r.2))
  left_inv p := by simp
  right_inv r := by simp

omit [Group C] in
theorem rankOf_blockDiagonal_const {R : Type*} [Ring R] (s : SylvesterRank R) {ι κ : Type*}
    [Fintype ι] [Fintype κ] (M : Matrix ι κ R) :
    s.rankOf (blockDiagonal fun _ : C => M) = Fintype.card C * s.rankOf M := by
  let e := Fintype.equivFin C
  have he : (blockDiagonal fun _ : C => M).submatrix (Equiv.prodCongr (Equiv.refl ι) e.symm)
      (Equiv.prodCongr (Equiv.refl κ) e.symm) =
        blockDiagonal fun _ : Fin (Fintype.card C) => M := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp [blockDiagonal_apply, e.symm.injective.eq_iff]
  rw [← s.rankOf_submatrix_equiv _ (Equiv.prodCongr (Equiv.refl ι) e.symm)
    (Equiv.prodCongr (Equiv.refl κ) e.symm), he, s.rankOf_blockDiagonal]

theorem rowRestrictedRank_prod (s : SylvesterRank (MonoidAlgebra E K))
    (B : Mat (MonoidAlgebra E K) m n) (q : K →* Q) (χ : K →* Multiplicative ℤ)
    (t : Multiplicative ℤ →* C) (S : Finset Q) (b : Q → Multiplicative ℤ)
    (hh : ∀ i j g, g ∈ (B i j).coeff.support → ∀ x ∈ S,
      t (b ((q g)⁻¹ * x)) = (t (χ g))⁻¹ * t (b x)) :
    rowRestrictedRank s (permutationTwist (q.prod (t.comp χ)) B) (S ×ˢ Finset.univ) =
      Fintype.card C * rowRestrictedRank s (permutationTwist q B) S := by
  have hc (g : K) (x y : Q) (d d' : C) :
      (q.prod (t.comp χ)) g * (y, d) = (x, d') ↔ q g * y = x ∧ t (χ g) * d = d' := by
    simp [Prod.ext_iff]
  have he : (indicatorDiagonal (MonoidAlgebra E K) ((Finset.univ : Finset (Fin m)) ×ˢ
      (S ×ˢ (Finset.univ : Finset C))) * permutationTwist (q.prod (t.comp χ)) B).submatrix
        (shiftEquiv (Fin m) fun x => t (b x)).symm (shiftEquiv (Fin n) fun x => t (b x)).symm =
      blockDiagonal fun _ : C => indicatorDiagonal (MonoidAlgebra E K)
        ((Finset.univ : Finset (Fin m)) ×ˢ S) * permutationTwist q B := by
    refine Matrix.ext fun ⟨⟨i, x⟩, e⟩ ⟨⟨j, y⟩, e'⟩ => ?_
    simp only [submatrix_apply, shiftEquiv, Equiv.coe_fn_symm_mk, indicatorDiagonal_mul_apply,
      Finset.mem_product, Finset.mem_univ, true_and, and_true, blockDiagonal_apply]
    by_cases hx : x ∈ S
    · have key (g : K) (hg : g ∈ (B i j).coeff.support) (hq : q g * y = x) (d : C) :
          t (χ g) * (t (b y) * d) = t (b x) * d := by
        have hy : y = (q g)⁻¹ * x := by rw [← hq, inv_mul_cancel_left]
        rw [hy, hh i j g hg x hx]
        simp [mul_assoc]
      simp only [hx, ite_true, permutationTwist, Finsupp.sum, hc]
      by_cases hee : e = e'
      · subst hee
        rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun g hg => ?_
        by_cases hq : q g * y = x
        · rw [ite_eq_left ⟨hq, key g hg hq e⟩, ite_eq_left hq]
        · rw [ite_eq_right fun h => hq h.1, ite_eq_right hq]
      · rw [ite_eq_right hee]
        refine Finset.sum_eq_zero fun g hg => ite_eq_right fun h => hee ?_
        have h2 := h.2
        rw [key g hg h.1 e'] at h2
        exact (mul_left_cancel h2).symm
    · simp [hx]
  rw [rowRestrictedRank, rowRestrictedRank, ← s.rankOf_submatrix_equiv _
    (shiftEquiv (Fin m) fun x => t (b x)).symm (shiftEquiv (Fin n) fun x => t (b x)).symm, he,
    rankOf_blockDiagonal_const]

theorem permutationTwistRank_prod_bounds (s : SylvesterRank (MonoidAlgebra E K))
    (B : Mat (MonoidAlgebra E K) m n) (q : K →* Q) (χ : K →* Multiplicative ℤ)
    (t : Multiplicative ℤ →* C) (δ : ℝ) (h : HasLocalHeight q χ (inverseSupport B) δ) :
    permutationTwistRank s q B ≤ (1 + δ) * permutationTwistRank s (q.prod (t.comp χ)) B ∧
      permutationTwistRank s (q.prod (t.comp χ)) B ≤ (1 + δ) * permutationTwistRank s q B := by
  obtain ⟨S, U, b, hn, _, hu, hb⟩ := h
  have hh (i j g) (hg : g ∈ (B i j).coeff.support) (x) (hx : x ∈ S) :
      (q g)⁻¹ * x ∈ U ∧ t (b ((q g)⁻¹ * x)) = (t (χ g))⁻¹ * t (b x) := by
    have hm : g⁻¹ ∈ inverseSupport B := Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_image_of_mem Inv.inv hg⟩
    obtain ⟨h₁, h₂⟩ := hb _ hm x hx
    rw [map_inv] at h₁ h₂
    exact ⟨h₁, by rw [h₂, map_mul, map_inv, map_inv]⟩
  have hz : ∀ i j x y, x ∈ S → y ∉ U → permutationTwist q B (i, x) (j, y) = 0 := by
    intro i j x y hx hy
    refine permutationTwist_eq_zero q B fun g hg he => hy ?_
    have h1 := (hh i j g hg x hx).1
    rwa [← he, inv_mul_cancel_left] at h1
  have hz' : ∀ i j (x y : Q × C), x ∈ S ×ˢ Finset.univ → y ∉ U ×ˢ Finset.univ →
      permutationTwist (q.prod (t.comp χ)) B (i, x) (j, y) = 0 := by
    intro i j x y hx hy
    refine permutationTwist_eq_zero _ B fun g hg he => hy ?_
    have h1 : q g * y.1 = x.1 := congrArg Prod.fst he
    have h2 := (hh i j g hg x.1 (Finset.mem_product.mp hx).1).1
    rw [← h1, inv_mul_cancel_left] at h2
    exact Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩
  have w1 := window_bounds s (permutationTwist_mul_right q B) S U hz
  have w2 := window_bounds s (permutationTwist_mul_right (q.prod (t.comp χ)) B)
    (S ×ˢ Finset.univ) (U ×ˢ Finset.univ) hz'
  rw [rowRestrictedRank_prod s B q χ t S b (fun i j g hg x hx => (hh i j g hg x hx).2)] at w2
  have c1 : ((S ×ˢ (Finset.univ : Finset C)).card : ℝ) = S.card * Fintype.card C := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have c2 : ((U ×ˢ (Finset.univ : Finset C)).card : ℝ) = U.card * Fintype.card C := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have c3 : (Fintype.card (Q × C) : ℝ) = Fintype.card Q * Fintype.card C := by
    rw [Fintype.card_prod, Nat.cast_mul]
  rw [c1, c2, c3] at w2
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hn.card_pos
  have hr : permutationTwistRank s q B * Fintype.card Q = s.rankOf (permutationTwist q B) :=
    div_mul_cancel₀ _ hQ.ne'
  have hr' : permutationTwistRank s (q.prod (t.comp χ)) B * (Fintype.card Q * Fintype.card C) =
      s.rankOf (permutationTwist (q.prod (t.comp χ)) B) := by
    rw [permutationTwistRank, ← c3]
    exact div_mul_cancel₀ _ (by rw [c3]; positivity)
  set w := rowRestrictedRank s (permutationTwist q B) S
  set r := permutationTwistRank s q B
  set r' := permutationTwistRank s (q.prod (t.comp χ)) B
  set X := s.rankOf (permutationTwist q B)
  set X' := s.rankOf (permutationTwist (q.prod (t.comp χ)) B)
  set cQ : ℝ := (Fintype.card Q : ℝ)
  set cC : ℝ := (Fintype.card C : ℝ)
  have a1 : (S.card : ℝ) * r ≤ w := by
    refine le_of_mul_le_mul_left ?_ hQ
    calc cQ * (S.card * r) = S.card * X := by rw [← hr]; ring
      _ ≤ cQ * w := w1.1
  have a2 : w ≤ U.card * r := by
    refine le_of_mul_le_mul_left ?_ hQ
    calc cQ * w ≤ U.card * X := w1.2
      _ = cQ * (U.card * r) := by rw [← hr]; ring
  have a3 : (S.card : ℝ) * r' ≤ w := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < cQ * cC * cC)
    calc cQ * cC * cC * (S.card * r') = S.card * cC * X' := by rw [← hr']; ring
      _ ≤ cQ * cC * (cC * w) := w2.1
      _ = cQ * cC * cC * w := by ring
  have a4 : w ≤ U.card * r' := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < cQ * cC * cC)
    calc cQ * cC * cC * w = cQ * cC * (cC * w) := by ring
      _ ≤ U.card * cC * X' := w2.2
      _ = cQ * cC * cC * (U.card * r') := by rw [← hr']; ring
  exact ⟨window_comparison hS hu (permutationTwistRank_nonneg s _ B) a1 a4,
    window_comparison hS hu (permutationTwistRank_nonneg s q B) a3 a2⟩

theorem permutationTwistRank_prod_error (s : SylvesterRank (MonoidAlgebra E K))
    (B : Mat (MonoidAlgebra E K) m n) (q : K →* Q) (χ : K →* Multiplicative ℤ)
    (t : Multiplicative ℤ →* C) {δ : ℝ} (hd : 0 < δ)
    (h : HasLocalHeight q χ (inverseSupport B) δ) :
    |permutationTwistRank s (q.prod (t.comp χ)) B - permutationTwistRank s q B| ≤ δ * n := by
  obtain ⟨hl, hu⟩ := permutationTwistRank_prod_bounds s B q χ t δ h
  rw [abs_le]
  have h₁ := permutationTwistRank_le s (q.prod (t.comp χ)) B
  have h₂ := permutationTwistRank_le s q B
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ hd.le],
    by linarith [mul_le_mul_of_nonneg_left h₂ hd.le]⟩

end B0205.GroupRing
