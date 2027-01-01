module

public import B0199.Moment.Main.CellRectangleAssembly
public import B0199.Moment.Main.PhaseSplit

@[expose] public section

noncomputable section

namespace B0199.Moment.Main

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField

variable {D : Datum}

theorem labelVector_eq (d : LowDatum D) (c : ZMod D.p) (s : Residue D d.lattice 1) :
    labelVector d c s = c.val • (s, (1 : ZMod D.p)) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  simp only [labelVector, Prod.smul_mk, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem crossTerm_eq (d : LowDatum D) (x y : PrimeIdeal D.F) (sx : Residue D d.lattice 1)
    (lx : Residue D d.lattice 1 →+ ZMod D.p) (c : ZMod D.p) (sy : Residue D d.lattice 1) :
    crossTerm d x y sx lx c sy =
      c * dualLift d sx lx (sectionExtended d y (sy, 1) (selPhi D x)) := by
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  unfold crossTerm
  rw [labelVector_eq, map_nsmul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

def FibreRectangleP : Prop :=
  ∀ (D : Datum) (d : LowDatum D), ∃ (n : ℕ) (E K : ℝ), 0 ≤ E ∧ 0 ≤ K ∧
  ∀ H : ℝ, 1 ≤ Real.log (Real.log H) →
  ∀ (li lj : Residue D d.lattice 1 × ZMod D.p →+ ZMod D.p)
    (mi mj : Residue D d.lattice 1 × ZMod D.p) (γi γj : ZMod D.p)
    (R Q : Finset (PrimeIdeal D.F)) (c₁ c₂ : ℤ) (u v : PrimeIdeal D.F → ℂ),
    Real.log (2 * (E + 1)) ≤
      Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂)) -
      Real.log (Real.log (Real.exp (Real.log (Real.log H) ^ 8) *
        (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁)) →
    (∀ p ∈ R, p ∉ enlargedSet D ∧ Ideal.absNorm p.asIdeal ≡ 1 [MOD D.p] ∧
      IsLargePrime H p ∧ cellIndex H p = c₁ ∧ extendedDualAction d (selPhi D p) li = li ∧
      extendedAction d (selPhi D p) mi = mi) →
    (∀ q ∈ Q, q ∉ enlargedSet D ∧ Ideal.absNorm q.asIdeal ≡ 1 [MOD D.p] ∧
      IsLargePrime H q ∧ cellIndex H q = c₂ ∧ primeNorm q ≤ H ∧
      extendedDualAction d (selPhi D q) lj = lj ∧ extendedAction d (selPhi D q) mj = mj) →
    (∀ q ∈ Q, ∀ q' ∈ Q, ∀ x ∈ residualField D d.lattice, selPhi D q x = selPhi D q' x) →
    (∃ k : Gal(D.L/D.F), γi * lj (extendedAction d k mi) +
      γj * (cyclotomicModP D k * li (extendedAction d k⁻¹ mj)) ≠ 0) →
    (∀ p, ‖u p‖ ≤ 1) → (∀ q, ‖v q‖ ≤ 1) →
    ‖∑ p ∈ R, ∑ q ∈ Q, u p * v q *
        (ZMod.stdAddChar (γi * lj (sectionExtended d p mi (selPhi D q)) +
          γj * sectionExtendedDual d p li (selPhi D q) mj) : ℂ)‖ ≤
      K * (Real.exp (Real.log (Real.log H) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁) *
        (Real.exp (Real.log (Real.log H) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₂) * (1 + Real.log H) ^ n /
        Real.sqrt (Real.exp (Real.log (Real.log H) ^ 8) *
          (1 + Real.exp (-Real.log (Real.log H) ^ 2)) ^ c₁)

def FibreRectangleConditional : Prop :=
  Arith.GaloisRectangleP → Arith.EnlargedSetSpec → Local.TameGeneratorP →
    Local.SectionFamiliesP → Means.RowCharactersP → FibreRectangleP

def CellRectangleOfFibre : Prop :=
  FibreRectangleP → Arith.GridDecompositionP → Arith.EnlargedSetSpec →
    Arith.LocalCocycleFiniteness → Local.TameGeneratorP → Local.SectionFamiliesP →
    Means.RowCharactersP → CellRectangleP

theorem cellRectangleConditional_of_fibre (hf : FibreRectangleConditional) (hc :
    CellRectangleOfFibre) :
    CellRectangleConditional :=
  fun hrect hgrid hbig hloc htg hsec hrow =>
    hc (hf hrect hbig htg hsec hrow) hgrid hbig hloc htg hsec hrow

theorem firstMomentConditional_of_fibre (hf : FibreRectangleConditional) (hc : CellRectangleOfFibre)
    :
    FirstMomentConditional :=
  firstMomentConditional_of_cellRectangle (cellRectangleConditional_of_fibre hf hc)

end B0199.Moment.Main
