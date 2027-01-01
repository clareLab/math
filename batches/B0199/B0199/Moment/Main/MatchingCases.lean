module

public import B0199.Moment.Main.MatchingSets
public import B0198.RamifiedCharacters.Core.SpanningSubsets

@[expose] public section

noncomputable section

namespace B0199.Moment

open B0198.Arithmetic B0198.Twists B0199.Cyclic NumberField Topology Filter

variable {D : Datum}

instance datumNeZero (D : Datum) : NeZero D.p := ⟨(Fact.out : D.p.Prime).ne_zero⟩

abbrev extendedMulAction (d : LowDatum D) :
    MulAction Gal(D.L/D.F) (Residue D d.lattice 1 × ZMod D.p) where
  smul := extendedAction d
  one_smul := extendedAction_one d
  mul_smul := extendedAction_mul d

theorem residuePair_p_smul (d : LowDatum D) (x : Residue D d.lattice 1 × ZMod D.p) :
    D.p • x = 0 := by
  rw [Prod.smul_def, residue_one_p_smul, Prod.ext_iff]
  exact ⟨rfl, by simp⟩

abbrev pairModule (d : LowDatum D) : Module (ZMod D.p) (Residue D d.lattice 1 × ZMod D.p) :=
  AddCommGroup.zmodModule (residuePair_p_smul d)

theorem orbitSpan_eq_top (d : LowDatum D) {ι : Type} (m : ι → Residue D d.lattice 1 × ZMod D.p)
    (S : Finset ι)
    (hS : AddSubgroup.closure {x | ∃ i ∈ (S : Set ι), ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (m i)} = ⊤) :
    @Algebra.orbitSpan (ZMod D.p) ι Gal(D.L/D.F) _ _ _ (pairModule d) m (extendedAction d) S =
      ⊤ := by
  let _ := pairModule d
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ AddSubgroup.closure {x | ∃ i ∈ (S : Set ι), ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (m i)} := by
    rw [hS]
    exact AddSubgroup.mem_top x
  refine AddSubgroup.closure_induction (fun y hy => ?_) (Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂) (fun _ _ h => Submodule.neg_mem _ h) hx
  obtain ⟨i, hi, σ, rfl⟩ := hy
  exact Submodule.subset_span ⟨i, hi, σ, rfl⟩

open scoped Classical in
theorem matchingOdd_applied (hmo : Algebra.MatchingOdd) (d : LowDatum D) {H Dstar : ℝ}
    {P : Finset (PrimeIdeal D.F)} {γ : PrimeIdeal D.F → ZMod D.p} (hγ : ∀ q : P, γ q.1 ≠ 0)
    (s : P → Residue D d.lattice 1) (S : Finset (LargePosition H P))
    (hS : AddSubgroup.closure {x | ∃ i ∈ (S : Set (LargePosition H P)), ∃ σ : Gal(D.L/D.F),
      x = extendedAction d σ (s i.1, 1)} = ⊤) :
    (∀ T : Finset (LargePosition H P),
      AddSubgroup.closure {x | ∃ i ∈ (T : Set (LargePosition H P)), ∃ σ : Gal(D.L/D.F),
        x = extendedAction d σ (s i.1, 1)} = ⊤ →
      (∀ j : LargePosition H P, (∀ i ∈ S, IsFarP H Dstar i.1.1 j.1.1) ∨
        (∀ i ∈ T, IsFarP H Dstar i.1.1 j.1.1)) →
      ((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card ≤
        Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) ^ (S.card + T.card)) ∧
    ∀ N : Finset (LargePosition H P),
      (∀ j : LargePosition H P, j ∉ N → ∀ i ∈ S, IsFarP H Dstar i.1.1 j.1.1) →
      ((dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s).card ≤
        Fintype.card (Residue D d.lattice 1 →+ ZMod D.p) ^ (S.card + N.card) := by
  classical
  let _ := pairModule d
  let m : LargePosition H P → Residue D d.lattice 1 × ZMod D.p := fun i => (s i.1, 1)
  let φ : LargePosition H P → (Residue D d.lattice 1 →+ ZMod D.p) →
      (Residue D d.lattice 1 × ZMod D.p) →ₗ[ZMod D.p] ZMod D.p :=
    fun i l => (dualLift d (s i.1) l).toZModLinearMap D.p
  have hφ : ∀ i, Function.Injective (φ i) := fun i =>
    (AddMonoidHom.toZModLinearMap_injective D.p).comp (dualLift_injective d (s i.1))
  have hγ' : ∀ i : LargePosition H P, γ i.1.1 ≠ 0 := fun i => hγ i.1
  have hΛ : ∀ a ∈ (dualTuples d H P).filter fun l => l ∈ matchingSet d H P γ Dstar s,
      ∀ i j, IsFarP H Dstar i.1.1 j.1.1 → ∀ g, Algebra.matchingForm m (extendedAction d)
        (cyclotomicModP D) (fun i => γ i.1.1) φ a i j g = 0 := by
    intro a ha i j hij g
    exact (Finset.mem_filter.1 ha).2 i j hij g
  have h := hmo m (extendedAction d) (cyclotomicModP D) (fun i => γ i.1.1) φ
    (fun i j => IsFarP H Dstar i.1.1 j.1.1) _ (cyclotomicModP_mul (D := D))
    (cyclotomicModP_one (D := D)) hγ' hφ hΛ
  have hspan := orbitSpan_eq_top d m S hS
  obtain ⟨hT, hN⟩ := h.2 S hspan
  exact ⟨fun T hTs hcov => (hT T (orbitSpan_eq_top d m T hTs) hcov).2, hN⟩

end B0199.Moment
