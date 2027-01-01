module

public import B0199.Moment.Algebra.BooleanSums

public section

namespace B0199.Moment.Algebra

open Finset Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {Z : Module.End ℚ_[p] (SpaceP p n)}
  {T : AddSubgroup (SpaceP p n)} {S : Type} [Fintype S] [DecidableEq S]

theorem topPairing_add_left (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (m : ℕ) (X X' Y : Cube S → SpaceP p n) :
    topPairing β Z m (X + X') Y = topPairing β Z m X Y + topPairing β Z m X' Y := by
  rw [topPairing, topPairing, topPairing, ← sum_add_distrib]
  refine sum_congr rfl fun ε _ => ?_
  rw [Pi.add_apply, levelPairing_add_left, zsmul_add]

theorem topPairing_add_right (β : LinearMap.BilinForm ℚ_[p] (SpaceP p n))
    (Z : Module.End ℚ_[p] (SpaceP p n)) (m : ℕ) (X Y Y' : Cube S → SpaceP p n) :
    topPairing β Z m X (Y + Y') = topPairing β Z m X Y + topPairing β Z m X Y' := by
  rw [topPairing, topPairing, topPairing, ← sum_add_distrib]
  refine sum_congr rfl fun ε _ => ?_
  rw [Pi.add_apply, levelPairing_add_right, zsmul_add]

theorem residueB_sub (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {X Y : Cube S → SpaceP p n} (hX : ∀ ε, X ε ∈ T) (hY : ∀ ε, Y ε ∈ T)
    (hnX : NormalisedB Z T X) (hnY : NormalisedB Z T Y) :
    residueB Z T (X - Y) = residueB Z T X - residueB Z T Y := by
  have hD : ∀ ε, (X - Y) ε ∈ T := fun ε => T.sub_mem (hX ε) (hY ε)
  have hnD : NormalisedB Z T (X - Y) := fun J => by
    rw [mobius_sub]
    exact (lamPowSet Z T J.card).sub_mem (hnX J) (hnY J)
  have := ((booleanCoefficients p n Z T S hZ hT).1 (X - Y) Y hD hY hnD hnY).2
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

set_option linter.deprecated false in
theorem residueB_high (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0) (hT : IsZStableLattice Z T)
    {m : ℕ} {X : Cube S → SpaceP p n} (hX : HighB Z T m X) {J : Finset S}
    (hJ : J.card + 2 ≤ m) : residueB Z T X J = 0 := by
  apply toResidue_eq_zero hT
  obtain ⟨y, hy, hyy⟩ := lamPowSet_mono hT (show J.card + 1 ≤ m - 1 by omega) (mobius_mem hX J)
  simp only [LinearMap.toAddMonoidHom_coe] at hyy
  rw [← hyy, pow_succ, Module.End.mul_apply, lamInv_pow_apply hZ]
  exact ⟨y, hy, by simp⟩

set_option linter.deprecated false in
set_option linter.unusedSectionVars false in
theorem cubeOperator_mem_lamPowSet (hZ : aeval Z (cyclotomic p ℚ_[p]) = 0)
    (hT : IsZStableLattice Z T) {A : Module.End ℚ_[p] (SpaceP p n)} (hA : ∀ x ∈ T, A x ∈ T)
    (hc : Commute A Z) (w : S → ℤ[X]) (ε : Cube S) {k : ℕ} {x : SpaceP p n}
    (hx : x ∈ lamPowSet Z T k) : cubeOperator Z A w ε x ∈ lamPowSet Z T k := by
  rw [cubeOperator, Module.End.mul_apply]
  exact commute_mem_lamPowSet hZ hA hc k (aeval_mem_lamPowSet hZ hT _ k hx)

set_option linter.deprecated false in
theorem replacementOdd : ReplacementOdd := by
  intro p _ n Z T β S _ _ m G A₀ B₀ hZ hT hβ hβT hm hcard hAB A w C C' Cl hA hc hmem hnorm
    hhigh hres
  have hC : ∀ g ε, C g ε ∈ T := fun g ε => (hmem g ε).1
  have hC' : ∀ g ε, C' g ε ∈ T := fun g ε => (hmem g ε).2.1
  have hCl : ∀ g ε, Cl g ε ∈ T := fun g ε => (hmem g ε).2.2
  have hDT : ∀ g ε, (C g - C' g) ε ∈ T := fun g ε => T.sub_mem (hC g ε) (hC' g ε)
  have hnD : ∀ g, NormalisedB Z T (C g - C' g) := fun g J => by
    rw [mobius_sub]
    exact (lamPowSet Z T J.card).sub_mem ((hnorm g).1 J) ((hnorm g).2.1 J)
  have hresD : ∀ g, residueB Z T (C g - C' g) = residueB Z T (C g) - residueB Z T (C' g) :=
    fun g => residueB_sub hZ hT (hC g) (hC' g) (hnorm g).1 (hnorm g).2.1
  refine ⟨fun g J hJ => ?_, fun g h => ?_⟩
  · by_cases hk : J.card + 2 ≤ m
    · have := residueB_high hZ hT (hhigh g).2 hk
      rw [hresD, Pi.sub_apply, sub_eq_zero] at this
      exact this
    · have hc1 : (univ \ J).card ≤ 1 := by
        have := card_compl_add J
        omega
      have hAB' : A₀ ∉ J ∨ B₀ ∉ J := by
        by_contra hcon
        push Not at hcon
        exact hJ (insert_subset hcon.1 (singleton_subset_iff.mpr hcon.2))
      rcases hAB' with hA0 | hB0
      · have e : univ \ J = {A₀} := by
          refine (eq_singleton_iff_unique_mem.mpr ⟨by simpa using hA0, fun x hx => ?_⟩)
          by_contra hxne
          have : ({x, A₀} : Finset S) ⊆ univ \ J := by
            refine insert_subset hx (singleton_subset_iff.mpr (by simpa using hA0))
          have := card_le_card this
          rw [card_pair hxne] at this
          omega
        have hJe : J = univ \ {A₀} := by rw [← e, Finset.sdiff_sdiff_eq_self (subset_univ J)]
        rw [hJe]
        exact (hres g).2
      · have e : univ \ J = {B₀} := by
          refine (eq_singleton_iff_unique_mem.mpr ⟨by simpa using hB0, fun x hx => ?_⟩)
          by_contra hxne
          have : ({x, B₀} : Finset S) ⊆ univ \ J := by
            refine insert_subset hx (singleton_subset_iff.mpr (by simpa using hB0))
          have := card_le_card this
          rw [card_pair hxne] at this
          omega
        have hJe : J = univ \ {B₀} := by rw [← e, Finset.sdiff_sdiff_eq_self (subset_univ J)]
        rw [hJe]
        exact (hres g).1
  · set ρ := cubeOperator Z (A g) (w g) with hρ
    have split1 : C g - Cl g = (C' g - Cl g) + (C g - C' g) := by abel
    have split2 : (fun ε => ρ ε (C h ε)) =
        (fun ε => ρ ε (C' h ε)) + (fun ε => ρ ε ((C h - C' h) ε)) := by
      funext ε
      rw [Pi.add_apply, ← map_add, Pi.sub_apply, add_sub_cancel]
    have hP : HighB Z T m (C' g - Cl g) := fun ε => by
      have e : (C' g - Cl g) ε = (C g - Cl g) ε - (C g - C' g) ε := by
        simp only [Pi.sub_apply]
        abel
      rw [e]
      exact (lamPowSet Z T (m - 1)).sub_mem ((hhigh g).1 ε) ((hhigh g).2 ε)
    have hY2 : HighB Z T m (fun ε => ρ ε ((C h - C' h) ε)) := fun ε =>
      cubeOperator_mem_lamPowSet hZ hT (hA g) (hc g) (w g) ε ((hhigh h).2 ε)
    have hBR := booleanExpansion p n Z T β S m hZ hT hβ hβT hm hcard
    have zero1 : topPairing β Z m (C' g - Cl g) (fun ε => ρ ε ((C h - C' h) ε)) = 0 :=
      (hBR _ _ (fun ε => T.sub_mem (hC' g ε) (hCl g ε))
        (fun ε => lamPowSet_le hT _ (hY2 ε))).1 hP hY2
    have hBC := (booleanCoefficients p n Z T S hZ hT).2 (A g) (w g) (hA g) (hc g) (C h) (hC h)
      (hnorm h).1
    have read := (hBR (C g - C' g) (fun ε => ρ ε (C h ε)) (hDT g) hBC.1).2 (hnD g)
      (hhigh g).2 hBC.2.1
    have hpart : highPart (m - 1) (residueB Z T (C g - C' g)) = residueB Z T (C g - C' g) := by
      funext J
      rw [highPart]
      split_ifs with hJ
      · rfl
      · exact (residueB_high hZ hT (hhigh g).2 (by omega)).symm
    rw [split1, topPairing_add_left, split2, topPairing_add_right, zero1, add_zero,
      ← split2, add_sub_cancel_left, read, hpart, hresD, hBC.2.2]

end B0199.Moment.Algebra
