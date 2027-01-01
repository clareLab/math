module

public import B0199.Moment.Cube.SeparatingSet
public import B0199.Moment.Algebra.Conditions

@[expose] public section

noncomputable section

namespace B0199.Moment.Cube

open B0198.Arithmetic B0198.Twists B0199.Cyclic B0199.Moment NumberField Finset

variable {D : Datum}

attribute [local instance] residueOneModule

theorem zmod_smul_eq_val_nsmul {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M]
    [Module (ZMod n) M] (a : ZMod n) (x : M) : a • x = a.val • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val]

theorem prefixProblem_unique (hT : Local.TameGeneratorP) (hS : Arith.EnlargedSetSpec)
    (hL : Main.LowLatticesSpec) (hpu : Algebra.PrefixUniquenessAbstract) (d : LowDatum D)
    {t : ℕ} (Z : Set (PrimeIdeal D.F)) (E : Set Gal(D.L/D.F)) (hE : IsSeparatingSet d Z E)
    (P : Fin t → PrimeIdeal D.F × PrimeIdeal D.F)
    (η : Fin t → Gal(D.L/D.F) → ZMod D.p) (f f' : Gal(D.L/D.F) → PrefixRingP D d.lattice t)
    (hf : PrefixProblemP d E P η f) (hf' : PrefixProblemP d E P η f') : f = f' := by
  classical
  have : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩
  let ρ : Gal(D.L/D.F) → Residue D d.lattice 1 →ₗ[ZMod D.p] Residue D d.lattice 1 := fun g =>
    (residueAct D d.lattice 1 g).toAddMonoidHom.toZModLinearMap D.p
  have hρ : ∀ g x, ρ g x = residueAct D d.lattice 1 g x := fun _ _ => rfl
  let W : Submodule (ZMod D.p) (Gal(D.L/D.F) → Residue D d.lattice 1) :=
    { carrier := {δ | IsLocallyConstant δ ∧ (∀ g ∈ E, δ g = 0) ∧
        (∀ q, q ∉ enlargedSet D → (∀ i, q ≠ (P i).1 ∧ q ≠ (P i).2) →
          ∀ g ∈ inertiaAt D q, δ g = 0) ∧
        ∀ i, δ (selTau D (P i).1) = 0 ∧ δ (selTau D (P i).2) = 0}
      add_mem' := fun {a b} ha hb =>
        ⟨ha.1.add hb.1, fun g hg => by simp [ha.2.1 g hg, hb.2.1 g hg],
          fun q hq hne g hg => by simp [ha.2.2.1 q hq hne g hg, hb.2.2.1 q hq hne g hg],
          fun i => by simp [(ha.2.2.2 i).1, (ha.2.2.2 i).2, (hb.2.2.2 i).1, (hb.2.2.2 i).2]⟩
      zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ => ⟨rfl, rfl⟩⟩
      smul_mem' := fun c a ha =>
        ⟨ha.1.comp fun x => c • x, fun g hg => by simp [ha.2.1 g hg],
          fun q hq hne g hg => by simp [ha.2.2.1 q hq hne g hg],
          fun i => by simp [(ha.2.2.2 i).1, (ha.2.2.2 i).2]⟩ }
  have hW : ∀ δ ∈ W, (∀ g h, δ (g * h) = δ g + ρ g (δ h)) → δ = 0 := by
    intro δ hδ hc
    have hc' : ∀ g h, δ (g * h) = δ g + residueAct D d.lattice 1 g (δ h) := hc
    refine hE.1 δ hδ.1 hc' (fun q hq _ g hg => ?_) hδ.2.1
    by_cases hx : ∃ i, q = (P i).1 ∨ q = (P i).2
    · obtain ⟨i, hi | hi⟩ := hx
      · subst hi
        exact tame_vanish_inertia hT hS hL D d _ hq δ hδ.1 hc' (hδ.2.2.2 i).1 g hg
      · subst hi
        exact tame_vanish_inertia hT hS hL D d _ hq δ hδ.1 hc' (hδ.2.2.2 i).2 g hg
    · simp only [not_exists, not_or] at hx
      exact hδ.2.2.1 q hq (fun i => hx i) g hg
  have hact : ∀ (F : Gal(D.L/D.F) → PrefixRingP D d.lattice t) g h,
      prefixActionP D d.lattice η g (F h) = Algebra.sqAct (ρ g) (fun i => η i g) (F h) := by
    intro F g h
    funext J
    simp only [prefixActionP, Algebra.sqAct, hρ]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [zmod_smul_eq_val_nsmul]
  have hmem : ∀ (F : Gal(D.L/D.F) → PrefixRingP D d.lattice t), PrefixProblemP d E P η F →
      ∀ J : Finset (Fin t), J.Nonempty → (fun g => F g J) ∈ W := by
    intro F hF J hJ
    refine ⟨hF.1.comp fun x => x J, fun g hg => hF.2.2.2.1 g hg J hJ.ne_empty,
      fun q hq hne g hg => ?_, fun i => hF.2.2.2.2.2 i J hJ.ne_empty⟩
    simp only
    rw [hF.2.2.2.2.1 q hq hne g hg]
    rfl
  exact hpu.1 Gal(D.L/D.F) (ZMod D.p) (Residue D d.lattice 1) (Fin t) ρ (fun g i => η i g) W hW
    f f' (fun g h => by rw [hf.2.1, hact]) (fun g h => by rw [hf'.2.1, hact])
    (fun g => by rw [hf.2.2.1, hf'.2.2.1]) fun J hJ => ⟨hmem f hf J hJ, hmem f' hf' J hJ⟩

end B0199.Moment.Cube
