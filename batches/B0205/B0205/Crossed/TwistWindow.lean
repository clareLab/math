module

public import B0205.Crossed.Twist
public import B0205.Crossed.Window
public import B0194.Rank.AbelianWindow
public import B0194.Rank.Twisting
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace B0205

open B0194 Matrix
open scoped Classical

variable {E : Type*} {G : Type*} {R : Type*} [DivisionRing E] [Group G] [Ring R]

def cyclicShift {H : Subgroup G} (χ : H →* Multiplicative ℤ) (N : ℕ) (g : G) :
    Equiv.Perm (Multiplicative (ZMod N)) :=
  if h : g ∈ H then Equiv.mulRight (Multiplicative.ofAdd (((χ ⟨g, h⟩).toAdd : ℤ) : ZMod N))
  else 1

def productShift {X Y : Type*} (f₁ : G → Equiv.Perm X) (f₂ : G → Equiv.Perm Y) (g : G) :
    Equiv.Perm (X × Y) :=
  (f₁ g).prodCongr (f₂ g)

theorem rankOf_blockDiagonal_const (s : SylvesterRank R) {ι κ o : Type*} [Fintype ι]
    [Fintype κ] [Fintype o] [DecidableEq o] (M : Matrix ι κ R) :
    s.rankOf (blockDiagonal fun _ : o => M) = Fintype.card o * s.rankOf M := by
  have h : (blockDiagonal fun _ : o => M) =
      (blockDiagonal fun _ : Fin (Fintype.card o) => M).submatrix
        (Equiv.prodCongr (Equiv.refl ι) (Fintype.equivFin o))
        (Equiv.prodCongr (Equiv.refl κ) (Fintype.equivFin o)) := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp [blockDiagonal_apply']
  rw [h, s.rankOf_submatrix_equiv, s.rankOf_blockDiagonal]

namespace CrossedProduct

variable (C : CrossedProduct E G R)

def twistFlat {X ι κ : Type*} (f : G → Equiv.Perm X) (A : Matrix ι κ R) :
    Matrix (ι × X) (κ × X) R :=
  fun p q => C.twistWith f (A p.1 q.1) p.2 q.2

theorem coeff_twistWith {X : Type*} (f : G → Equiv.Perm X) (x : R) (α β : X) :
    C.coeff (C.twistWith f x α β) = (C.coeff x).filter fun g => f g β = α := by
  refine C.coeff_eq_of_sum ?_
  simp only [twistWith, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with h
  · rw [Finsupp.filter_apply_pos (fun g => f g β = α) (C.coeff x) h]
  · rfl

theorem twistWith_twistWith {X Y : Type*} (f₁ : G → Equiv.Perm X) (f₂ : G → Equiv.Perm Y)
    (x : R) (α β : X) (γ δ : Y) :
    C.twistWith f₂ (C.twistWith f₁ x α β) γ δ =
      C.twistWith (productShift f₁ f₂) x (α, γ) (β, δ) := by
  rw [show C.twistWith f₂ (C.twistWith f₁ x α β) γ δ = (C.coeff (C.twistWith f₁ x α β)).sum
      (fun g a => if f₂ g δ = γ then C.ι a * C.u g else 0) from rfl, coeff_twistWith]
  simp only [twistWith, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h1 : f₁ g β = α
  · rw [ite_eq_left h1, Finsupp.filter_apply_pos (fun g => f₁ g β = α) (C.coeff x) h1]
    simp [productShift, h1]
  · simp [productShift, h1]

theorem twistFlat_twistFlat {X Y ι κ : Type*} (f₁ : G → Equiv.Perm X) (f₂ : G → Equiv.Perm Y)
    (A : Matrix ι κ R) :
    C.twistFlat f₂ (C.twistFlat f₁ A) =
      (C.twistFlat (productShift f₁ f₂) A).submatrix (Equiv.prodAssoc ι X Y)
        (Equiv.prodAssoc κ X Y) := by
  ext ⟨⟨i, α⟩, γ⟩ ⟨⟨j, β⟩, δ⟩
  exact C.twistWith_twistWith f₁ f₂ (A i j) α β γ δ

theorem twistFlat_invariant {Q ι κ : Type*} [Group Q] (f : G → Equiv.Perm Q)
    (hf : ∀ g y h, f g (y * h) = f g y * h) (A : Matrix ι κ R) (i : ι) (j : κ) (x y h : Q) :
    C.twistFlat f A (i, x * h) (j, y * h) = C.twistFlat f A (i, x) (j, y) := by
  simp only [twistFlat, twistWith, hf, mul_left_inj]

theorem twistRank_rankOf {X : Type*} [Fintype X] [Nonempty X] (s : SylvesterRank R)
    (ρ : G →* Equiv.Perm X) {ι κ : Type*} [Fintype ι] [Fintype κ] (B : Matrix ι κ R) :
    (C.twistRank s ρ).rankOf B = s.rankOf (C.twistFlat ρ B) / Fintype.card X := by
  rw [SylvesterRank.rankOf, twistRank_rank]
  have h : C.twistMatrix ρ (B.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin κ).symm) =
      (C.twistFlat ρ B).submatrix (Equiv.prodCongr (Fintype.equivFin ι).symm (Equiv.refl X))
        (Equiv.prodCongr (Fintype.equivFin κ).symm (Equiv.refl X)) :=
    rfl
  rw [h, s.rankOf_submatrix_equiv]

theorem leftAction_apply {Q : Type*} [Group Q] (π : G →* Q) (g : G) (y : Q) :
    leftAction π g y = π g * y :=
  rfl

theorem twist_window_estimate (s : SylvesterRank R) {H : Subgroup G} {Q : Type*} [Group Q]
    [Fintype Q] (π : G →* Q) (χ : H →* Multiplicative ℤ) (N : ℕ) [NeZero N] {m n : ℕ}
    (A : Mat R m n) (F : Finset H)
    (hF : ∀ i j, ∀ g ∈ (C.coeff (A i j)).support, ∃ hg : g ∈ H, (⟨g, hg⟩ : H)⁻¹ ∈ F) {δ : ℝ}
    (hh : HasLocalHeight (π.comp H.subtype) χ F δ) :
    (N : ℝ) * s.rankOf (C.twistFlat (leftAction π) A) ≤
        (1 + δ) * s.rankOf (C.twistFlat (productShift (cyclicShift χ N) (leftAction π)) A) ∧
      s.rankOf (C.twistFlat (productShift (cyclicShift χ N) (leftAction π)) A) ≤
        (1 + δ) * (N * s.rankOf (C.twistFlat (leftAction π) A)) := by
  obtain ⟨S, U, b, hS, _, hcard, hloc⟩ := hh
  set W := C.twistFlat (leftAction π) A
  set W' := C.twistFlat (productShift (cyclicShift χ N) (leftAction π)) A
  have heW : ∀ i j (x y h : Q), W (i, x * h) (j, y * h) = W (i, x) (j, y) :=
    C.twistFlat_invariant _ (fun g y h => by simp [leftAction_apply, mul_assoc]) A
  have heW' : ∀ i j (x y h : Multiplicative (ZMod N) × Q),
      W' (i, x * h) (j, y * h) = W' (i, x) (j, y) := by
    refine C.twistFlat_invariant _ (fun g y h => ?_) A
    simp only [productShift, Equiv.prodCongr_apply, Prod.map,
      leftAction_apply]
    refine Prod.ext ?_ (by simp [mul_assoc])
    unfold cyclicShift
    split_ifs
    · simp [mul_right_comm]
    · rfl
  have hinv : ∀ i j x y, ∀ g ∈ (C.coeff (A i j)).support, π g * y = x → x ∈ S →
      ∃ hg : g ∈ H, y ∈ U ∧ b y = (χ ⟨g, hg⟩)⁻¹ * b x := by
    intro i j x y g hg hgy hx
    obtain ⟨hgH, hgF⟩ := hF i j g hg
    have h1 := hloc _ hgF x hx
    have hy : (π.comp H.subtype) (⟨g, hgH⟩ : H)⁻¹ * x = y := by
      rw [← hgy]
      simp
    rw [hy, map_inv] at h1
    exact ⟨hgH, h1⟩
  have hzW : ∀ i j x y, x ∈ S → y ∉ U → W (i, x) (j, y) = 0 := by
    intro i j x y hx hy
    simp only [W, twistFlat, twistWith, Finsupp.sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [leftAction_apply]
    split_ifs with hgy
    · exact absurd (hinv i j x y g hg hgy hx).2.1 hy
    · rfl
  have hzW' : ∀ i j (x y : Multiplicative (ZMod N) × Q), x ∈ Finset.univ ×ˢ S →
      y ∉ Finset.univ ×ˢ U → W' (i, x) (j, y) = 0 := by
    intro i j x y hx hy
    simp only [W', twistFlat, twistWith, Finsupp.sum]
    refine Finset.sum_eq_zero fun g hg => ?_
    split_ifs with hgy
    · exfalso
      have h2 := congrArg Prod.snd hgy
      simp only [productShift, Equiv.prodCongr_apply, Prod.map, leftAction_apply] at h2
      refine hy (Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩)
      exact (hinv i j x.2 y.2 g hg h2 (Finset.mem_product.mp hx).2).2.1
    · rfl
  let b' : Q → Multiplicative (ZMod N) := fun x => Multiplicative.ofAdd (((b x).toAdd : ℤ) : ZMod N)
  let e₁ : Fin m × (Multiplicative (ZMod N) × Q) ≃ (Fin m × Q) × Multiplicative (ZMod N) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1 / b' p.2.2)
      invFun := fun p => (p.1.1, (p.2 * b' p.1.2, p.1.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let e₂ : Fin n × (Multiplicative (ZMod N) × Q) ≃ (Fin n × Q) × Multiplicative (ZMod N) :=
    { toFun := fun p => ((p.1, p.2.2), p.2.1 / b' p.2.2)
      invFun := fun p => (p.1.1, (p.2 * b' p.1.2, p.1.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hkey : ∀ (c d : Multiplicative (ZMod N)) (bx bz z : ZMod N), bz = -z + bx →
      (d * Multiplicative.ofAdd z = c ↔
        c / Multiplicative.ofAdd bx = d / Multiplicative.ofAdd bz) := by
    intro c d bx bz z hb
    rw [← Multiplicative.toAdd.apply_eq_iff_eq, ← Multiplicative.toAdd.apply_eq_iff_eq]
    simp only [toAdd_mul, toAdd_div, toAdd_ofAdd, hb]
    constructor <;> intro h <;> linear_combination -h
  have hrel : indicatorMatrix R (Finset.univ ×ˢ (Finset.univ ×ˢ S)) * W' =
      (blockDiagonal fun _ : Multiplicative (ZMod N) =>
        indicatorMatrix R (Finset.univ ×ˢ S) * W).submatrix e₁ e₂ := by
    ext ⟨i, c, x⟩ ⟨j, d, y⟩
    simp only [indicatorMatrix_mul_apply, submatrix_apply, blockDiagonal_apply, Finset.mem_product,
      Finset.mem_univ, true_and, e₁, e₂, Equiv.coe_fn_mk]
    have hcond : ∀ g ∈ (C.coeff (A i j)).support, π g * y = x → x ∈ S →
        (cyclicShift χ N g d = c ↔ c / b' x = d / b' y) := by
      intro g hg hgy hx
      obtain ⟨hgH, _, hb⟩ := hinv i j x y g hg hgy hx
      rw [cyclicShift, dite_eq_left hgH, Equiv.coe_mulRight]
      refine hkey c d _ _ _ ?_
      rw [hb, toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, W, W', twistFlat, twistWith, Finsupp.sum, productShift,
        Equiv.prodCongr_apply, Prod.map, Prod.mk.injEq, leftAction_apply]
      split_ifs with hc
      · refine Finset.sum_congr rfl fun g hg => ?_
        by_cases hgy : π g * y = x
        · have hc' := (hcond g hg hgy hx).mpr hc
          simp [hgy, hc']
        · simp [hgy]
      · refine Finset.sum_eq_zero fun g hg => ?_
        split_ifs with h
        · exact absurd ((hcond g hg h.2 hx).mp h.1) hc
        · rfl
    · simp [hx]
  have h5 : rowWindow s W' (Finset.univ ×ˢ S) = N * rowWindow s W S := by
    rw [rowWindow, hrel, s.rankOf_submatrix_equiv, rankOf_blockDiagonal_const,
      Fintype.card_multiplicative, ZMod.card, rowWindow]
  have h1 := window_lower_bound s heW S
  have h2 := window_upper_bound s heW S U hzW
  have h3 := window_lower_bound s heW' (Finset.univ ×ˢ S)
  have h4 := window_upper_bound s heW' (Finset.univ ×ˢ S) (Finset.univ ×ˢ U) hzW'
  simp only [h5, Finset.card_product, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
    Fintype.card_prod] at h3 h4
  push_cast at h3 h4
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hSpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have ha : 0 ≤ s.rankOf W := s.rank_nonneg _
  have ha' : 0 ≤ s.rankOf W' := s.rank_nonneg _
  have h4' : (Fintype.card Q : ℝ) * (N * rowWindow s W S) ≤ U.card * s.rankOf W' := by
    have h4'' : (N : ℝ) * (Fintype.card Q * (N * rowWindow s W S)) ≤
        N * (U.card * s.rankOf W') := by linarith
    exact le_of_mul_le_mul_left h4'' hN
  have h3' : (S.card : ℝ) * s.rankOf W' ≤ Fintype.card Q * (N * rowWindow s W S) := by
    have h3'' : (N : ℝ) * (S.card * s.rankOf W') ≤
        N * (Fintype.card Q * (N * rowWindow s W S)) := by linarith
    exact le_of_mul_le_mul_left h3'' hN
  constructor
  · have k1 : (S.card : ℝ) * (N * s.rankOf W) ≤ S.card * ((1 + δ) * s.rankOf W') := by
      have e1 := mul_le_mul_of_nonneg_left h1 hN.le
      have e2 := mul_le_mul_of_nonneg_right hcard ha'
      linarith
    exact le_of_mul_le_mul_left k1 hSpos
  · have k2 : (S.card : ℝ) * s.rankOf W' ≤ S.card * ((1 + δ) * (N * s.rankOf W)) := by
      have e1 := mul_le_mul_of_nonneg_left h2 hN.le
      have e2 := mul_le_mul_of_nonneg_right hcard (mul_nonneg hN.le ha)
      linarith
    exact le_of_mul_le_mul_left k2 hSpos

end CrossedProduct

end B0205
