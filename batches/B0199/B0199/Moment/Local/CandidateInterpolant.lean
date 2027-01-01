module

public import B0199.Moment.Local.NormalisedDensity

public section

namespace B0199.Moment.Local

open B0198.Arithmetic B0198.Twists B0198.Cohomology B0199.Cyclic NumberField B0199.Moment
open Finset

variable {D : Datum} {d : LowDatum D} {m : ℕ}

theorem chi_tameKernel (χ : PChar D.p D.F D.L) {q : PrimeIdeal D.F}
    (hq : (D.p : 𝓞 D.F) ∉ q.asIdeal) {n : Gal(D.L/D.F)} (hn : n ∈ tameKernel D.p D.F D.L q) :
    χ.1 n = 1 := by
  have hk := (mem_tameKernel D.p D.F D.L q n).mp hn
  have h := inertia_hom_vanishing D q hq (ZMod D.p) (fun g => Multiplicative.toAdd (χ.1 g))
    (χ.2.comp _) (fun g _ h _ => by rw [map_mul, toAdd_mul]) n hk.1
    (fun π y hπ hy => hk.2 1 π y hπ (by rw [pow_one]; exact hy))
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  exact h

theorem residue_congr {k : ℕ} {x y : SpaceP D.p D.n} (hx : x ∈ Lat D d.lattice)
    (hy : y ∈ Lat D d.lattice)
    (h : Cube.toResidue D d.lattice k x = Cube.toResidue D d.lattice k y) :
    x - y ∈ latPow D d.lattice k := by
  rw [toResidue_of_mem hx, toResidue_of_mem hy, mk_eq_mk_iff] at h
  exact h

theorem normalised_of_low (hm : 3 ≤ m) {X Y : Cube.BoolVal D m}
    (hX : ∀ ε, X ε ∈ Lat D d.lattice) (hY : ∀ ε, Y ε ∈ Lat D d.lattice)
    (hXY : ∀ ε, Cube.toResidue D d.lattice (m - 1) (X ε) =
      Cube.toResidue D d.lattice (m - 1) (Y ε))
    (hYn : Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) Y)
    (htop : Algebra.mobius X univ ∈ latPow D d.lattice m) :
    Algebra.NormalisedB D.Z (Cube.latSub D d.lattice) X := by
  intro J
  by_cases hJ : J = univ
  · subst hJ
    rw [card_univ, card_position hm]
    exact lamPowSet_iff.mpr htop
  · have hcard : J.card ≤ m - 1 := by
      have h1 := card_lt_card (ssubset_univ_iff.mpr hJ)
      rw [card_univ, card_position hm] at h1
      omega
    have h1 : Algebra.mobius X J =
        Algebra.mobius (fun ε => X ε - Y ε) J + Algebra.mobius Y J := by
      rw [Cube.mobius_sub]
      abel
    rw [h1]
    refine add_mem ?_ (hYn J)
    apply lamPowSet_iff.mpr
    exact latPow_mono D d.lattice hcard (lamPowSet_iff.mp (Cube.mobius_mem _ J _
      fun ε => lamPowSet_iff.mpr (residue_congr (hX ε) (hY ε) (hXY ε))))

theorem mobius_single {S M : Type} [Fintype S] [DecidableEq S] [AddCommGroup M]
    (ε1 : Algebra.Cube S) (v : M) :
    Algebra.mobius (Pi.single ε1 v) univ =
      ((-1 : ℤ) ^ (Fintype.card S - (Algebra.cornerSet ε1).card)) • v := by
  unfold Algebra.mobius
  rw [sum_eq_single ε1]
  · rw [Pi.single_eq_same, card_univ]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, smul_zero]
  · intro h
    exact absurd (mem_filter.mpr ⟨mem_univ ε1, subset_univ (Algebra.cornerSet ε1)⟩) h

end B0199.Moment.Local
