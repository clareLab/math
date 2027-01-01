module

public import B0198.Moment.Cube.Conditions
public import B0198.Moment.Cube.MonomialCoefficients
public import B0198.Moment.Cube.ResidueAction
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedLocalCondition

public section

noncomputable section

namespace B0198.Moment.Cube

open B0198.Arithmetic B0198.Twists B0198.Moment NumberField

theorem selTau_spec {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) (hp : (2 : 𝓞 F) ∉ p.asIdeal) :
    selTau L p ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ selTau L p y ≠ y := by
  obtain ⟨hP, hl⟩ := B0198.RamifiedCharacters.primeAbove_spec (L := L) p
  obtain ⟨⟨τ, hτ⟩, -⟩ :=
    B0198.RamifiedCharacters.inertia_generator F L p (primeAbove L p) hp hP hl
  exact Classical.epsilon_spec (p := fun τ : Gal(L/F) =>
    τ ∈ (primeAbove L p).inertia Gal(L/F) ∧
      ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ y ≠ y) ⟨τ.1, τ.2, hτ⟩

theorem monomialCoefficient_zero {k : ℕ} {M : Type} [AddCommGroup M] (I : Finset (Fin k)) :
    monomialCoefficient I (0 : (Fin k → ZMod 2) → M) = 0 := by
  simp [monomialCoefficient]

theorem prefix_cocycle_uniqueness : PrefixCocycleUniqueness := by
  intro D d Z E hE k P η f f' hf hf'
  have hT := lowLattice_stable d
  have key := eq_zero_of_crossed (M := Residue D d.lattice 1)
    (fun x => residue_add_self (D := D) (T := d.lattice) x) (residueHom hT 1) (fun g i => η i g)
    (fun g => f g - f' g) ?_
    (fun z => IsLocallyConstant z ∧ (∀ g ∈ tameGenerators D Z, z g = 0) ∧ ∀ g ∈ E, z g = 0)
    ?_ ?_
  · funext g
    exact sub_eq_zero.mp (key g)
  · intro g h e
    have e1 := congrFun (hf.2.1 g h) e
    have e2 := congrFun (hf'.2.1 g h) e
    simp only [Pi.add_apply, prefixAction] at e1 e2
    simp only [Pi.sub_apply, e1, e2, map_sub, residueHom_apply]
    abel
  · intro I
    refine ⟨hf.1.comp₂ hf'.1 (fun a b => monomialCoefficient I (a - b)), ?_, ?_⟩
    · rintro g ⟨q, hqS, -, hq2, rfl⟩
      have hzero : f (selTau D.L q) = 0 ∧ f' (selTau D.L q) = 0 := by
        by_cases hpre : ∃ i, q = (P i).1 ∨ q = (P i).2
        · obtain ⟨i, hi | hi⟩ := hpre
          · rw [hi]
            exact ⟨(hf.2.2.2.2.2 i).1, (hf'.2.2.2.2.2 i).1⟩
          · rw [hi]
            exact ⟨(hf.2.2.2.2.2 i).2, (hf'.2.2.2.2.2 i).2⟩
        · simp only [not_exists, not_or] at hpre
          have hin := (selTau_spec (L := D.L) q hq2).1
          exact ⟨hf.2.2.2.2.1 q hqS hpre _ hin, hf'.2.2.2.2.1 q hqS hpre _ hin⟩
      simp only [hzero.1, hzero.2, sub_self]
      exact monomialCoefficient_zero I
    · intro g hg
      have hz : ∀ e, e ≠ 0 → (f g - f' g) e = 0 := fun e he => by
        simp [hf.2.2.2.1 g hg e he, hf'.2.2.2.1 g hg e he]
      have hs : ∑ e, (f g - f' g) e = 0 := by
        simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf.2.2.1 g, hf'.2.2.1 g, sub_self]
      have h0 : (f g - f' g) 0 = 0 := by
        rw [← Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun e _ he => hz e he)]
        exact hs
      have hfg : f g - f' g = 0 := funext fun e => by
        by_cases he : e = 0
        · rw [he]
          exact h0
        · exact hz e he
      simp only [hfg]
      exact monomialCoefficient_zero I
  · rintro z hz ⟨hl, ht, hE'⟩ g
    rw [hE.1 z hl (fun g h => hz g h) ht hE']
    rfl

end B0198.Moment.Cube
