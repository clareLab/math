module

public import B0192.SkewLaurent.Translation

@[expose] public section

noncomputable section

namespace B0192.SkewLaurentPolynomial

variable {D : Type*} [DivisionRing D]

def evalOne : SkewLaurentPolynomial D 1 →+* D :=
  lift (RingHom.id D) 1 (by
    intro x n
    rw [one_zpow, MonoidHom.one_apply, mul_one, one_mul]
    rfl)

theorem evalOne_single (e : D) (n : ℤ) : evalOne (single e n) = e := by
  rw [evalOne, lift_single, MonoidHom.one_apply, mul_one, RingHom.id_apply]

theorem translate_constantTerm (p : SkewLaurentPolynomial D 1) :
    (translate p).HasConstantTerm (evalOne p) := by
  induction p using induction with
  | h0 =>
    rw [map_zero, map_zero]
    exact ⟨fun _ _ => SkewLaurentSeries.coeff_zero _, SkewLaurentSeries.coeff_zero _⟩
  | hs e n =>
    rw [evalOne_single, translate_single]
    have h := (SkewLaurentSeries.HasConstantTerm.constant (σ := 1) e).mul
      (SkewLaurentSeries.oneAddX_constant.zpow one_ne_zero n)
    rwa [one_zpow, mul_one] at h
  | ha p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq

theorem columnRank_map_eq_of_injective {E F : Type*} [DivisionRing E] [DivisionRing F]
    {σ : RingAut D} {f : SkewLaurentPolynomial D σ →+* E}
    {g : SkewLaurentPolynomial D σ →+* F} (hf : Function.Injective f)
    (hg : Function.Injective g) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ (SkewLaurentPolynomial D σ)) :
    columnRank (A.map f) = columnRank (A.map g) := by
  let p := OreLocalization.universalHom f (nonZeroDivisorsUnitsHom f hf) fun _ => rfl
  let q := OreLocalization.universalHom g (nonZeroDivisorsUnitsHom g hg) fun _ => rfl
  let B := A.map (OreLocalization.numeratorHom (S := nonZeroDivisors
    (SkewLaurentPolynomial D σ)))
  have hp : B.map p = A.map f := by
    ext i j : 1
    exact OreLocalization.universalHom_commutes f (nonZeroDivisorsUnitsHom f hf) fun _ => rfl
  have hq : B.map q = A.map g := by
    ext i j : 1
    exact OreLocalization.universalHom_commutes g (nonZeroDivisorsUnitsHom g hg) fun _ => rfl
  rw [← hp, ← hq, columnRank_map, columnRank_map]

theorem columnRank_evalOne_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ (SkewLaurentPolynomial D 1)) :
    columnRank (A.map evalOne) ≤ columnRank (A.map toSeries) := by
  rw [columnRank_map_eq_of_injective toSeries_injective translate_injective]
  exact SkewLaurentSeries.columnRank_le_of_constantTerm fun i j =>
    translate_constantTerm (A i j)

end B0192.SkewLaurentPolynomial
