module

public import B0199.Moment.Cube.MissingCornerCocycle
public import B0199.Moment.Cube.PrefixExistence

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

theorem cube_divisibility (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hbox : Algebra.BoxDivisibilityCore) (d : LowDatum D)
    {S : Type} [Fintype S] [DecidableEq S] {N : ℕ} (h1N : 1 ≤ N)
    (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) (hE : IsSeparatingSet d Z E)
    (χ : Cube S → PChar D.p D.F D.L) (η : S → Gal(D.L/D.F) → ZMod D.p)
    (hχ : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
      Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ i ∈ cornerSet ε, η i g)
    (c : Cube S → Gal(D.L/D.F) → Residue D d.lattice N)
    (hlc : ∀ ε, IsLocallyConstant (c ε))
    (hcoc : ∀ ε g h, c ε (g * h) = c ε g + twistedAct D d.lattice N (χ ε) g (c ε h))
    (hcol : ∀ ε g, residueMap D d.lattice h1N (c ε g) = d.column g)
    (hsep : ∀ g ∈ E, ∀ ε, c ε g = c (fun _ => false) g)
    (htau : ∀ q, q ∉ enlargedSet D → q ∉ Z → ∀ J : Finset S, 2 ≤ J.card →
      ∃ s ∈ J, ∀ ε b, c (Function.update ε s b) (selTau D q) = c ε (selTau D q)) :
    ∀ J : Finset S, J.card ≤ N → ∀ g,
      mobius (fun ε => residueLift D d.lattice (c ε g)) J ∈
        Algebra.lamPowSet D.Z (latSub D d.lattice) J.card := by
  classical
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  set T' := latSub D d.lattice
  let C : Cube S → Gal(D.L/D.F) → SpaceP D.p D.n := fun ε g =>
    residueLift D d.lattice (c ε g)
  have hC : ∀ ε g, C ε g ∈ Lat D d.lattice := fun ε g => residueLift_mem _
  let A : Gal(D.L/D.F) → Module.End ℚ_[D.p] (SpaceP D.p D.n) := fun g =>
    twistP D.p D.ρ D.Z (χ fun _ => false).1 g
  let w : Gal(D.L/D.F) → S → Polynomial ℤ := fun g i => stepPoly (η i g).val
  have hA : ∀ g, ∀ x ∈ T', A g x ∈ T' := fun g x hx =>
    lat_twist D d.lattice (χ fun _ => false).1 g x hx
  have hAZ : ∀ g, Commute (A g) D.Z := fun g =>
    (((Commute.refl D.Z).pow_left _).mul_left (D.commute g).symm)
  have hAρ : ∀ g, ∀ y ∈ Lat D d.lattice, InLamPow D d.lattice 1 (A g y - D.ρ g y) := by
    intro g y hy
    have e : A g y - D.ρ g y =
        (D.Z ^ (Multiplicative.toAdd ((χ fun _ => false).1 g)).val - 1) (D.ρ g y) := by
      simp only [A, twistP, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [e]
    exact Z_pow_sub_one_mem _ (lat_rho D d.lattice g y hy)
  have hcube : ∀ g ε, Algebra.cubeOperator D.Z (A g) (w g) ε = twistP D.p D.ρ D.Z (χ ε).1 g :=
    fun g ε => cubeOperator_eq_twist_of χ η hχ g ε
  have hCcoc : ∀ ε g h, C ε (g * h) - C ε g - Algebra.cubeOperator D.Z (A g) (w g) ε (C ε h) ∈
      Algebra.lamPowSet D.Z T' N := by
    intro ε g h
    rw [hcube, mem_lamPowSet_iff]
    have hth : twistP D.p D.ρ D.Z (χ ε).1 g (C ε h) ∈ Lat D d.lattice :=
      lat_twist D d.lattice _ g _ (hC ε h)
    rw [← toResidue_eq_zero_iff (sub_mem (sub_mem (hC ε (g * h)) (hC ε g)) hth),
      toResidue_sub (sub_mem (hC ε (g * h)) (hC ε g)) hth, toResidue_sub (hC ε _) (hC ε _)]
    simp only [C, toResidue_residueLift]
    rw [hcoc, toResidue_of_mem hth]
    have : twistedAct D d.lattice N (χ ε) g (c ε h) = Submodule.Quotient.mk ⟨_, hth⟩ := by
      conv_lhs => rw [← toResidue_residueLift (c ε h), toResidue_of_mem (hC ε h)]
      rfl
    rw [this]
    abel
  have hlow : ∀ ε g, InLamPow D d.lattice 1 (C ε g - C (fun _ => false) g) := by
    intro ε g
    rw [← toResidue_eq_iff (hC ε g) (hC _ g)]
    simp only [C, toResidue_residueLift_map h1N, hcol]
  have hconst : ∀ (X : Cube S → SpaceP D.p D.n) (J : Finset S), J.Nonempty →
      (∀ ε, X ε = X fun _ => false) → mobius X J = 0 := by
    intro X J hJ hX
    obtain ⟨s, hs⟩ := hJ
    exact mobius_eq_zero_of_indep X J s hs fun ε b => by rw [hX, hX ε]
  refine (hbox D.p D.n D.Z T' S Gal(D.L/D.F) N D.cyclotomic
    (latSub_isZStableLattice D d.lattice hstab)).2 A w C hA hAZ (fun ε g => hC ε g) hCcoc ?_ ?_
  · intro J hJ g
    have e : mobius (fun ε => C ε g) J =
        mobius (fun ε => C ε g - C (fun _ => false) g) J := by
      rw [mobius_sub, hconst (fun _ => C (fun _ => false) g) J hJ fun _ => rfl, sub_zero]
    rw [e]
    exact mobius_mem _ J _ fun ε => (mem_lamPowSet_iff 1 _).mpr (hlow ε g)
  · intro J j hj1 hjJ hjN hj hcj g
    let y : Gal(D.L/D.F) → SpaceP D.p D.n := fun g =>
      (Algebra.lamInv D.Z ^ j) (mobius (fun ε => C ε g) J)
    have hyj : ∀ g, InLamPow D d.lattice j (mobius (fun ε => C ε g) J) := fun g =>
      (mem_lamPowSet_iff j _).mp (hj g)
    have hy : ∀ g, y g ∈ Lat D d.lattice := fun g => by
      have := (hyj g).lamInv le_rfl
      rw [Nat.sub_self] at this
      exact this.mem
    let δ : Gal(D.L/D.F) → Residue D d.lattice 1 := fun g => toResidue D d.lattice 1 (y g)
    have hδc : ∀ g h, δ (g * h) = δ g + residueAct D d.lattice 1 g (δ h) := by
      intro g h
      have h1 := (mem_lamPowSet_iff 1 _).mp (hcj g h)
      have hAy : A g (y h) ∈ Lat D d.lattice := hA g _ (hy h)
      have e1 : toResidue D d.lattice 1 (y (g * h)) =
          toResidue D d.lattice 1 (y g) + toResidue D d.lattice 1 (A g (y h)) := by
        rw [← toResidue_add (hy g) hAy, toResidue_eq_iff (hy _) (add_mem (hy g) hAy),
          sub_add_eq_sub_sub]
        exact h1
      have e2 : toResidue D d.lattice 1 (A g (y h)) =
          residueAct D d.lattice 1 g (toResidue D d.lattice 1 (y h)) := by
        rw [toResidue_of_mem (hy h), residueAct_mk,
          toResidue_eq_iff hAy (lat_rho D d.lattice g _ (hy h)) |>.mpr (hAρ g _ (hy h)) |>.trans
            (toResidue_of_mem _)]
        rfl
      simp only [δ]
      rw [e1, e2]
    have hδ0 : δ = 0 := by
      refine hE.1 δ ?_ hδc ?_ ?_
      · exact (isLocallyConstant_pi c hlc).comp fun v => toResidue D d.lattice 1
          ((Algebra.lamInv D.Z ^ j) (mobius (fun ε => residueLift D d.lattice (v ε)) J))
      · intro q hq hqZ g hg
        refine tame_vanish_inertia hT hS hL D d q hq δ ?_ hδc ?_ g hg
        · exact (isLocallyConstant_pi c hlc).comp fun v => toResidue D d.lattice 1
            ((Algebra.lamInv D.Z ^ j) (mobius (fun ε => residueLift D d.lattice (v ε)) J))
        · obtain ⟨s, hs, hind⟩ := htau q hq hqZ J (by omega)
          have : mobius (fun ε => C ε (selTau D q)) J = 0 :=
            mobius_eq_zero_of_indep _ J s hs fun ε b => by simp only [C, hind]
          simp only [δ, y, this, map_zero]
          rw [toResidue_of_mem (zero_mem _)]
          rfl
      · intro g hg
        have : mobius (fun ε => C ε g) J = 0 :=
          hconst _ J (Finset.card_pos.mp (by omega)) fun ε => by simp only [C, hsep g hg]
        simp only [δ, y, this, map_zero]
        rw [toResidue_of_mem (zero_mem _)]
        rfl
    have h1 : InLamPow D d.lattice 1 (y g) := by
      rw [← toResidue_eq_zero_iff (hy g)]
      exact congrFun hδ0 g
    obtain ⟨u, hu, hue⟩ := h1
    rw [mem_lamPowSet_iff]
    refine ⟨u, hu, ?_⟩
    rw [← lam_pow_lamInv_pow (hyj g), pow_succ, mul_apply_eq_comp]
    exact congrArg _ (by simpa [y] using hue)

end B0199.Moment.Cube
