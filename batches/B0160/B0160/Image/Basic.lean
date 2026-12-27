module

public import B0160.Statements.Main
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace B0160

open Matrix Statements Function

theorem natCard_range_comp {X Y Z V : Type*} (f : X → Y) {ι : Y → Z} (hι : Injective ι)
    {σ : V → X} (hσ : Surjective σ) :
    Nat.card (Set.range (ι ∘ f ∘ σ)) = Nat.card (Set.range f) := by
  rw [Set.range_comp, hσ.range_comp, Nat.card_image_of_injective hι]

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype n]

theorem natCard_range_mulVecLin (T : Matrix m n R) :
    Nat.card (LinearMap.range T.mulVecLin) = Nat.card (Set.range T.mulVec) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [LinearMap.mem_range, Set.mem_range])

theorem logImage_eq (T : Matrix m n R) : logImage T = Real.log (Nat.card (Set.range T.mulVec)) := by
  rw [logImage, natCard_range_mulVecLin]

theorem logImage_nonneg (T : Matrix m n R) : 0 ≤ logImage T :=
  Real.log_natCast_nonneg _

theorem logImage_zero : logImage (0 : Matrix m n R) = 0 := by
  have h : Set.range (0 : Matrix m n R).mulVec = {0} := by
    ext x
    simp [Matrix.zero_mulVec, eq_comm]
  rw [logImage_eq, h, Nat.card_unique, Nat.cast_one, Real.log_one]

theorem logImage_neg (T : Matrix m n R) : logImage (-T) = logImage T := by
  have h : Set.range (-T).mulVec = Set.range T.mulVec := by
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨-v, by rw [Matrix.neg_mulVec, Matrix.mulVec_neg]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨-v, by rw [Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]⟩
  rw [logImage_eq, logImage_eq, h]

variable [Finite R]

theorem natCard_range_pos (T : Matrix m n R) : 0 < Nat.card (Set.range T.mulVec) :=
  have : Nonempty (Set.range T.mulVec) := ⟨⟨T *ᵥ 0, 0, rfl⟩⟩
  Nat.card_pos

theorem natCard_range_add_le (X Y : Matrix m n R) :
    Nat.card (Set.range (X + Y).mulVec) ≤
      Nat.card (Set.range X.mulVec) * Nat.card (Set.range Y.mulVec) := by
  let g : Set.range X.mulVec × Set.range Y.mulVec → m → R := fun p => p.1 + p.2
  calc Nat.card (Set.range (X + Y).mulVec) ≤ Nat.card (Set.range g) := by
        refine Nat.card_mono (Set.toFinite _) ?_
        rintro _ ⟨v, rfl⟩
        exact ⟨(⟨X *ᵥ v, v, rfl⟩, ⟨Y *ᵥ v, v, rfl⟩), (Matrix.add_mulVec X Y v).symm⟩
    _ ≤ Nat.card (Set.range X.mulVec × Set.range Y.mulVec) := Finite.card_range_le g
    _ = Nat.card (Set.range X.mulVec) * Nat.card (Set.range Y.mulVec) := Nat.card_prod _ _

theorem logImage_add_le (X Y : Matrix m n R) : logImage (X + Y) ≤ logImage X + logImage Y := by
  have hX : (0 : ℝ) < Nat.card (Set.range X.mulVec) := by exact_mod_cast natCard_range_pos X
  have hY : (0 : ℝ) < Nat.card (Set.range Y.mulVec) := by exact_mod_cast natCard_range_pos Y
  rw [logImage_eq, logImage_eq, logImage_eq, ← Real.log_mul hX.ne' hY.ne']
  refine Real.log_le_log (by exact_mod_cast natCard_range_pos (X + Y)) ?_
  exact_mod_cast natCard_range_add_le X Y

theorem logImage_sub_le (X Y : Matrix m n R) : logImage (X - Y) ≤ logImage X + logImage Y := by
  rw [sub_eq_add_neg, ← logImage_neg Y]
  exact logImage_add_le X (-Y)

theorem logImage_sum_le {ι : Type*} (s : Finset ι) (X : ι → Matrix m n R) :
    logImage (∑ i ∈ s, X i) ≤ ∑ i ∈ s, logImage (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logImage_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (logImage_add_le _ _).trans (add_le_add le_rfl ih)

omit [Finite R] in
theorem logImage_eq_add_of_ringEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] [Finite R₁]
    [Finite R₂] (e : R ≃+* R₁ × R₂) (X : Matrix m n R) :
    logImage X = logImage (X.map fun r => (e r).1) + logImage (X.map fun r => (e r).2) := by
  set X₁ := X.map fun r => (e r).1
  set X₂ := X.map fun r => (e r).2
  let σ : (n → R) → (n → R₁) × (n → R₂) := fun v => (fun j => (e (v j)).1, fun j => (e (v j)).2)
  let ι : (m → R₁) × (m → R₂) → m → R := fun p i => e.symm (p.1 i, p.2 i)
  have hσ : Surjective σ := fun p => ⟨fun j => e.symm (p.1 j, p.2 j), by simp [σ]⟩
  have hι : Injective ι := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h' : ∀ i, (a i, b i) = (a' i, b' i) := fun i => e.symm.injective (congrFun h i)
    simp only [Prod.mk.injEq]
    exact ⟨funext fun i => (Prod.ext_iff.1 (h' i)).1, funext fun i => (Prod.ext_iff.1 (h' i)).2⟩
  have hX : X.mulVec = ι ∘ Prod.map X₁.mulVec X₂.mulVec ∘ σ := by
    funext v i
    apply e.injective
    simp only [Function.comp_apply, Prod.map, ι, σ, RingEquiv.apply_symm_apply]
    refine Prod.ext ?_ ?_ <;>
      simp [X₁, X₂, Matrix.mulVec, dotProduct, map_sum, Prod.fst_sum, Prod.snd_sum]
  have hc : Nat.card (Set.range X.mulVec) =
      Nat.card (Set.range X₁.mulVec) * Nat.card (Set.range X₂.mulVec) := by
    rw [hX, natCard_range_comp _ hι hσ, Set.range_prodMap, Nat.card_congr (Equiv.Set.prod _ _),
      Nat.card_prod]
  have h1 : (0 : ℝ) < Nat.card (Set.range X₁.mulVec) := by exact_mod_cast natCard_range_pos X₁
  have h2 : (0 : ℝ) < Nat.card (Set.range X₂.mulVec) := by exact_mod_cast natCard_range_pos X₂
  rw [logImage_eq, logImage_eq, logImage_eq, hc, Nat.cast_mul, Real.log_mul h1.ne' h2.ne']

end B0160
