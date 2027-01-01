module

public import B0199.Moment.Cube.CornerComparison
public import B0199.Moment.Cube.PrefixUniqueness

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset
open B0199.Moment.Algebra (Cube cornerSet mobius)

variable {D : Datum}

attribute [local instance] residueOneModule

theorem isLocallyConstant_pi {X ι M : Type} [TopologicalSpace X] [Finite ι] (f : ι → X → M)
    (h : ∀ i, IsLocallyConstant (f i)) : IsLocallyConstant fun x i => f i x := by
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun v => ?_
  have e : (fun x i => f i x) ⁻¹' {v} = ⋂ i, f i ⁻¹' {v i} := by
    ext x
    simp [funext_iff]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (h i).isOpen_fiber (v i)

def stepPoly (a : ℕ) : Polynomial ℤ := ∑ j ∈ range a, Polynomial.X ^ j

theorem one_add_stepPoly (a : ℕ) : 1 + (Polynomial.X - 1) * stepPoly a = Polynomial.X ^ a := by
  rw [stepPoly, mul_geom_sum]
  ring

theorem stepPoly_eval_one (a : ℕ) : (stepPoly a).eval 1 = a := by
  rw [stepPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp

theorem cubeOperator_eq_twist {t : ℕ} (χ : Cube (Fin t) → PChar D.p D.F D.L)
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (hχ : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
      Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ i ∈ cornerSet ε, η i g)
    (g : Gal(D.L/D.F)) (ε : Cube (Fin t)) :
    Algebra.cubeOperator D.Z (twistP D.p D.ρ D.Z (χ fun _ => false).1 g)
      (fun i => stepPoly (η i g).val) ε = twistP D.p D.ρ D.Z (χ ε).1 g := by
  have hc : Commute D.Z (D.ρ g) := D.commute g
  have e1 : Polynomial.aeval D.Z (∏ i ∈ cornerSet ε, (1 + (Polynomial.X - 1) *
      stepPoly (η i g).val)) = D.Z ^ (∑ i ∈ cornerSet ε, (η i g).val) := by
    simp only [one_add_stepPoly, Finset.prod_pow_eq_pow_sum, map_pow, Polynomial.aeval_X]
  have e2 : Multiplicative.toAdd ((χ ε).1 g) =
      (((Multiplicative.toAdd ((χ fun _ => false).1 g)).val +
        ∑ i ∈ cornerSet ε, (η i g).val : ℕ) : ZMod D.p) := by
    rw [hχ]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [Algebra.cubeOperator, e1, twistP, twistP, e2, ZMod.val_natCast, Z_pow_mod, pow_add,
    mul_assoc, mul_assoc, ((hc.pow_left _).symm).eq]

theorem prefixProblem_exists (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hbox : Algebra.BoxDivisibilityCore)
    (hpu : Algebra.PrefixUniquenessAbstract) (d : LowDatum D) {t N : ℕ} (htN : t < N)
    (h2N : 2 ≤ N)
    (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) (hE : IsSeparatingSet d Z E)
    (P : Fin t → PrimeIdeal D.F × PrimeIdeal D.F)
    (χ : Cube (Fin t) → PChar D.p D.F D.L) (η : Fin t → Gal(D.L/D.F) → ZMod D.p)
    (hχ : ∀ ε g, Multiplicative.toAdd ((χ ε).1 g) =
      Multiplicative.toAdd ((χ fun _ => false).1 g) + ∑ i ∈ cornerSet ε, η i g)
    (c : Cube (Fin t) → Gal(D.L/D.F) → Residue D d.lattice N)
    (hlc : ∀ ε, IsLocallyConstant (c ε))
    (hcoc : ∀ ε g h, c ε (g * h) = c ε g + twistedAct D d.lattice N (χ ε) g (c ε h))
    (hcol : ∀ ε g, residueMap D d.lattice (show 1 ≤ N by omega) (c ε g) = d.column g)
    (hcolI : ∀ q, q ∉ enlargedSet D → ∀ g ∈ inertiaAt D q, d.column g = 0)
    (hsep : ∀ g ∈ E, ∀ ε, c ε g = c (fun _ => false) g)
    (htau : ∀ q, q ∉ enlargedSet D → q ∉ Z → ∀ J : Finset (Fin t), 2 ≤ J.card →
      ∃ s ∈ J, ∀ ε b, c (Function.update ε s b) (selTau D q) = c ε (selTau D q))
    (hpair : ∀ i, (P i).1 ∉ enlargedSet D ∧ (P i).1 ∉ Z ∧ (P i).2 ∉ enlargedSet D ∧
      (P i).2 ∉ Z ∧ ∀ ε, residueMap D d.lattice (h2N)
        (c ε (selTau D (P i).1)) = 0 ∧
      residueMap D d.lattice (h2N) (c ε (selTau D (P i).2)) = 0)
    (hinert : ∀ q, q ∉ enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
      ∀ g ∈ inertiaAt D q, ∀ ε, c ε g = c (fun _ => false) g) :
    ∃ f, PrefixProblemP d E P η f ∧
      ∀ g, (∀ ε, c ε g = c (fun _ => false) g) → d.column g = 0 → f g = 0 := by
  classical
  have hstab : IsStableLatticeP D.p D.ρ D.Z d.lattice := (hL D).1 _ d.1.1.2
  set T' := latSub D d.lattice
  let C : Cube (Fin t) → Gal(D.L/D.F) → SpaceP D.p D.n := fun ε g =>
    residueLift D d.lattice (c ε g)
  have hC : ∀ ε g, C ε g ∈ Lat D d.lattice := fun ε g => residueLift_mem _
  let A : Gal(D.L/D.F) → Module.End ℚ_[D.p] (SpaceP D.p D.n) := fun g =>
    twistP D.p D.ρ D.Z (χ fun _ => false).1 g
  let w : Gal(D.L/D.F) → Fin t → Polynomial ℤ := fun g i => stepPoly (η i g).val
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
    fun g ε => cubeOperator_eq_twist χ η hχ g ε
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
    simp only [C, toResidue_residueLift_map (show 1 ≤ N by omega), hcol]
  have hconst : ∀ (X : Cube (Fin t) → SpaceP D.p D.n) (J : Finset (Fin t)), J.Nonempty →
      (∀ ε, X ε = X fun _ => false) → mobius X J = 0 := by
    intro X J hJ hX
    obtain ⟨s, hs⟩ := hJ
    exact mobius_eq_zero_of_indep X J s hs fun ε b => by rw [hX, hX ε]
  have hlocC : ∀ J : Finset (Fin t), IsLocallyConstant fun g =>
      (Algebra.lamInv D.Z ^ J.card) (mobius (fun ε => C ε g) J) := by
    intro J
    exact (isLocallyConstant_pi c hlc).comp fun v =>
      (Algebra.lamInv D.Z ^ J.card) (mobius (fun ε => residueLift D d.lattice (v ε)) J)
  have hdiv : ∀ J : Finset (Fin t), J.card ≤ N → ∀ g,
      mobius (fun ε => C ε g) J ∈ Algebra.lamPowSet D.Z T' J.card := by
    refine (hbox D.p D.n D.Z T' (Fin t) Gal(D.L/D.F) N D.cyclotomic
      (latSub_isZStableLattice D d.lattice hstab)).2 A w C hA hAZ (fun ε g => hC ε g) hCcoc
      ?_ ?_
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
        · have := (isLocallyConstant_pi c hlc).comp fun v => toResidue D d.lattice 1
            ((Algebra.lamInv D.Z ^ j) (mobius (fun ε => residueLift D d.lattice (v ε)) J))
          exact this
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
  let f : Gal(D.L/D.F) → PrefixRingP D d.lattice t := fun g J =>
    toResidue D d.lattice 1 ((Algebra.lamInv D.Z ^ J.card) (mobius (fun ε => C ε g) J))
  have hcardJ : ∀ J : Finset (Fin t), J.card ≤ t := fun J => card_le_univ J |>.trans (by simp)
  have hfmem : ∀ J : Finset (Fin t), ∀ g,
      (Algebra.lamInv D.Z ^ J.card) (mobius (fun ε => C ε g) J) ∈ Lat D d.lattice := by
    intro J g
    have := ((mem_lamPowSet_iff _ _).mp (hdiv J (by have := hcardJ J; omega) g)).lamInv le_rfl
    rw [Nat.sub_self] at this
    exact this.mem
  have hzero : ∀ J : Finset (Fin t), ∀ g, mobius (fun ε => C ε g) J = 0 → f g J = 0 := by
    intro J g h
    simp only [f, h, map_zero]
    rw [toResidue_of_mem (zero_mem _)]
    rfl
  refine ⟨f, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (isLocallyConstant_pi c hlc).comp fun v J => toResidue D d.lattice 1
      ((Algebra.lamInv D.Z ^ J.card) (mobius (fun ε => residueLift D d.lattice (v ε)) J))
  · intro g h
    have hres := hpu.2 D.p D.n D.Z T' (Fin t) Gal(D.L/D.F) N D.cyclotomic
      (latSub_isZStableLattice D d.lattice hstab) A w C hA hAZ (fun ε g => hC ε g)
      (fun g J => hdiv J (by have := hcardJ J; omega) g) hCcoc g h
    funext J
    have hJ := hres J (by have := hcardJ J; omega)
    have hof : ∀ g (K : Finset (Fin t)),
        ofSpace (Algebra.residueB D.Z T' (fun ε => C ε g) K) = f g K := fun g K =>
      ofSpace_toResidue _
    rw [← hof, hJ, map_add, hof]
    simp only [Pi.add_apply, prefixActionP, Algebra.sqAct, map_sum, map_zsmul]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [ofSpace_residueOp (A g) (fun y hy => hA g y hy) g (hAρ g), hof]
    have hp : ((∏ i ∈ I, (w g i).eval 1 : ℤ)) = ((∏ i ∈ I, (η i g).val : ℕ) : ℤ) := by
      simp [w, stepPoly_eval_one]
    rw [hp, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod D.p),
      ← Nat.cast_smul_eq_nsmul (ZMod D.p) (∏ i ∈ I, η i g).val]
    congr 1
    push_cast
    simp only [ZMod.natCast_zmod_val]
  · intro g
    simp only [f, card_empty, pow_zero, one_apply_eq_self]
    rw [mobius_empty]
    simp only [C]
    rw [toResidue_residueLift_map (show 1 ≤ N by omega), hcol]
  · intro g hg J hJ
    exact hzero J g (hconst _ J (Finset.nonempty_iff_ne_empty.mpr hJ) fun ε => by
      simp only [C, hsep g hg])
  · intro q hq hne g hg
    funext J
    by_cases hJ : J = ∅
    · subst hJ
      simp only [f, card_empty, pow_zero, one_apply_eq_self]
      rw [mobius_empty]
      simp only [C]
      rw [toResidue_residueLift_map (show 1 ≤ N by omega), hcol,
        hcolI q hq g hg]
      rfl
    · exact hzero J g (hconst _ J (Finset.nonempty_iff_ne_empty.mpr hJ) fun ε => by
        simp only [C, hinert q hq hne g hg])
  · intro i J hJ
    have hJn : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    have key : ∀ q, q ∉ enlargedSet D → q ∉ Z →
        (∀ ε, residueMap D d.lattice (h2N) (c ε (selTau D q)) = 0) →
        f (selTau D q) J = 0 := by
      intro q hq hqZ h2
      by_cases hc2 : 2 ≤ J.card
      · obtain ⟨s, hs, hind⟩ := htau q hq hqZ J hc2
        exact hzero J _ (mobius_eq_zero_of_indep _ J s hs fun ε b => by simp only [C, hind])
      · have hc1 : J.card = 1 := by have := hJn.card_pos; omega
        have hm : InLamPow D d.lattice 2 (mobius (fun ε => C ε (selTau D q)) J) := by
          rw [← mem_lamPowSet_iff]
          refine mobius_mem _ J _ fun ε => (mem_lamPowSet_iff 2 _).mpr ?_
          rw [← toResidue_eq_zero_iff (hC ε _)]
          simp only [C, toResidue_residueLift_map (h2N), h2]
        have := hm.lamInv (show 1 ≤ 2 by omega)
        simp only [f, hc1]
        exact (toResidue_eq_zero_iff this.mem).mpr this
    exact ⟨key _ (hpair i).1 (hpair i).2.1 fun ε => ((hpair i).2.2.2.2 ε).1,
      key _ (hpair i).2.2.1 (hpair i).2.2.2.1 fun ε => ((hpair i).2.2.2.2 ε).2⟩
  · intro g hcg hcol0
    funext J
    by_cases hJ : J = ∅
    · subst hJ
      simp only [f, card_empty, pow_zero, one_apply_eq_self]
      rw [mobius_empty]
      simp only [C]
      rw [toResidue_residueLift_map (show 1 ≤ N by omega), hcol, hcol0]
      rfl
    · exact hzero J g (hconst _ J (Finset.nonempty_iff_ne_empty.mpr hJ) fun ε => by
        simp only [C, hcg ε])

end B0199.Moment.Cube
