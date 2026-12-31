module

public import B0198.Realizations.Endomorphisms
public import B0198.Densities.Generating
public import B0198.Galois.Lattices
public import B0198.Galois.Frobenius

@[expose] public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic NumberField

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (A : AbelianRealization F L)

theorem weil_antisymm (hP : Polarisation A) (x y : Space (2 * A.dimension)) :
    A.weil x y = -A.weil y x := by
  have h := hP.1 (x + y)
  simp only [map_add, LinearMap.add_apply] at h
  rw [hP.1 x, hP.1 y] at h
  linear_combination h

theorem weil_eq_zero_right (hP : Polarisation A) {y : Space (2 * A.dimension)}
    (h : ∀ x, A.weil x y = 0) : y = 0 :=
  hP.2.1 y fun x => by rw [weil_antisymm A hP, h, neg_zero]

theorem endAction_injective (hF : Faltings A) : Function.Injective A.endAction := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra h0
  have := hF.2.2 1 (fun _ => u) (linearIndependent_unique_iff.mpr h0)
  exact linearIndependent_unique_iff.mp this hu

theorem rosati_rosati (hP : Polarisation A) (hF : Faltings A) (u : A.Endomorphisms) :
    A.rosati (A.rosati u) = u := by
  have key : ∀ x y, A.weil (A.endAction u x) y =
      A.weil (A.endAction (A.rosati (A.rosati u)) x) y := by
    intro x y
    rw [hP.2.2.2.2 u x y, weil_antisymm A hP, hP.2.2.2.2 (A.rosati u) y x, weil_antisymm A hP,
      neg_neg]
  apply endAction_injective A hF
  refine LinearMap.ext fun x => ?_
  have := hP.2.1 (A.endAction (A.rosati (A.rosati u)) x - A.endAction u x) fun y => by
    rw [map_sub, LinearMap.sub_apply, key, sub_self]
  exact sub_eq_zero.mp this

theorem weil_adjoint (hP : Polarisation A) (hF : Faltings A) (u : A.Endomorphisms)
    (x y : Space (2 * A.dimension)) :
    A.weil x (A.endAction u y) = A.weil (A.endAction (A.rosati u) x) y := by
  rw [hP.2.2.2.2 (A.rosati u) x y, rosati_rosati A hP hF]

theorem rosati_sub (hP : Polarisation A) (hF : Faltings A) (u u' : A.Endomorphisms) :
    A.rosati (u - u') = A.rosati u - A.rosati u' := by
  apply endAction_injective A hF
  refine LinearMap.ext fun y => ?_
  have := weil_eq_zero_right A hP (y := A.endAction (A.rosati (u - u')) y -
    A.endAction (A.rosati u - A.rosati u') y) fun x => by
    have h1 := hP.2.2.2.2 (u - u') x y
    have h2 := hP.2.2.2.2 u x y
    have h3 := hP.2.2.2.2 u' x y
    simp only [map_sub, LinearMap.sub_apply] at h1 ⊢
    rw [← h1, ← h2, ← h3]
    ring
  exact sub_eq_zero.mp this

theorem finiteDimensional_endomorphisms (hR : RosatiPositive A) :
    FiniteDimensional ℚ A.Endomorphisms := by
  by_contra h
  have hne : ¬∃ s : Finset A.Endomorphisms, Nonempty (Module.Basis s ℚ A.Endomorphisms) :=
    fun ⟨s, ⟨b⟩⟩ => h (Module.Finite.of_basis b)
  have h0 : LinearMap.trace ℚ A.Endomorphisms = 0 := by
    simp [LinearMap.trace, hne]
  have := hR 1 one_ne_zero
  rw [h0, LinearMap.zero_apply] at this
  exact lt_irrefl _ this

def skewForm (u : A.Endomorphisms) : LinearMap.BilinForm ℚ_[2] (Space (2 * A.dimension)) :=
  A.weil ∘ₗ A.endAction u

theorem skewForm_apply (u : A.Endomorphisms) (x y : Space (2 * A.dimension)) :
    skewForm A u x y = A.weil (A.endAction u x) y := rfl

theorem skewForm_symm (hP : Polarisation A) (hF : Faltings A) {u : A.Endomorphisms}
    (hu : A.rosati u = -u) (x y : Space (2 * A.dimension)) :
    skewForm A u x y = skewForm A u y x := by
  rw [skewForm_apply, skewForm_apply, weil_antisymm A hP (A.endAction u y), weil_adjoint A hP hF,
    hu, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, neg_neg]

theorem skewForm_ne_zero (hP : Polarisation A) (hF : Faltings A) {u : A.Endomorphisms}
    (hu : u ≠ 0) : skewForm A u ≠ 0 := by
  intro h
  apply hu
  apply endAction_injective A hF
  refine LinearMap.ext fun x => ?_
  have := hP.2.1 (A.endAction u x) fun y => by
    rw [← skewForm_apply, h, LinearMap.zero_apply, LinearMap.zero_apply]
  rw [this, map_zero, LinearMap.zero_apply]

theorem skewForm_cyclotomic (hA : Equivariance A) (hP : Polarisation A) (u : A.Endomorphisms) :
    IsCyclotomic L A.rep (skewForm A u) := by
  intro g x y
  rw [skewForm_apply, skewForm_apply,
    show A.endAction u (A.rep g x) = A.rep g (A.endAction u x) from LinearMap.congr_fun (hA u g) x,
    hP.2.2.1 g]

theorem skewForm_isotropic (hA : Equivariance A) (hK : KummerDescent A)
    (hI : KummerIsotropy A) (u : A.Endomorphisms) :
    Isotropic L A.rep A.badPrimes A.localKummer (skewForm A u) := by
  obtain ⟨T, hT, c, hc, hint, hcup⟩ := hI
  obtain ⟨m, hm⟩ := exists_pow_smul_mem T hT.1 (A.endAction u)
  have hR : (2 : ℚ_[2]) ^ m • A.endAction u ∈ endSpan A :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  refine ⟨T, hT, c * 2 ^ m, mul_ne_zero hc (pow_ne_zero _ two_ne_zero), fun x hx y hy => ?_, ?_⟩
  · have := hint _ (hm x hx) y hy
    rw [LinearMap.map_smul₂, smul_eq_mul] at this
    rw [skewForm_apply]
    convert this using 2
    ring
  · intro v hv ψ z w hz hw hcz hcw k hk
    let z' := cocycleMap (localTwist L A.rep v ψ) (localTwist L A.rep v ψ)
      ((2 : ℚ_[2]) ^ m • A.endAction u) (continuous_space _)
      (twist_intertwine (fun d x => endSpan_commute A hA hR d.1 x) ψ) z
    have hcz' : Submodule.Quotient.mk z' ∈ A.localKummer v ψ :=
      localKummer_endSpan A hA hK hR v ψ z z' (fun _ => rfl) hcz
    obtain ⟨b, hb, hbeq⟩ := hcup v hv ψ z' w (fun d => hm _ (hz d)) hw hcz' hcw k hk
    refine ⟨b, hb, fun g h => ?_⟩
    rw [← hbeq g h, skewForm_apply]
    congr 1
    change c * 2 ^ m * A.weil (A.endAction u (z.1 g)) _ =
      c * A.weil (((2 : ℚ_[2]) ^ m • A.endAction u) (z.1 g)) _
    rw [LinearMap.smul_apply, LinearMap.map_smul₂, smul_eq_mul]
    ring

theorem stable_localKummer (hA : Equivariance A) (hF : Faltings A) (hK : KummerDescent A) :
    Stable L A.rep A.localKummer := fun e he v ψ u w huw hu =>
  localKummer_endSpan A hA hK (mem_endSpan_of_commute A hF e.toLinearMap he) v ψ u w huw hu

variable {𝒜 : RealizationClass}

theorem skew_hypotheses (hE : SemisimpleAbelianHypotheses 𝒜) (hA : A ∈ 𝒜 F L)
    {u : A.Endomorphisms} (hu : A.rosati u = -u) (hu0 : u ≠ 0) :
    GeneratingHypotheses L A.rep A.badPrimes A.localKummer (skewForm A u) where
  continuous := hE.continuity F L A hA
  dyadic := (hE.neronOggShafarevich F L A hA).1
  semisimple := (hE.faltings F L A hA).1
  unramified := (hE.neronOggShafarevich F L A hA).2
  frobenius := noFrobeniusSigns_of_weilBound A (hE.weilBound F L A hA)
  stable := stable_localKummer A (hE.equivariance F L A hA) (hE.faltings F L A hA)
    (hE.kummerDescent F L A hA)
  ne_zero := skewForm_ne_zero A (hE.polarisation F L A hA) (hE.faltings F L A hA) hu0
  symm := skewForm_symm A (hE.polarisation F L A hA) (hE.faltings F L A hA) hu
  cyclotomic := skewForm_cyclotomic A (hE.equivariance F L A hA) (hE.polarisation F L A hA) u
  isotropic := skewForm_isotropic A (hE.equivariance F L A hA) (hE.kummerDescent F L A hA)
    (hE.kummerIsotropy F L A hA) u

theorem vanishes_points_of_rosati (hG : Statements.GeneratingClasses)
    (hE : SemisimpleAbelianHypotheses 𝒜)
    (hA : A ∈ 𝒜 F L) {u : A.Endomorphisms} (hu : A.rosati u ≠ u) :
    Vanishes Set.univ fun a => Module.finrank ℚ (A.Points a) := by
  have hP := hE.polarisation F L A hA
  have hF := hE.faltings F L A hA
  have hK := hE.kummerDescent F L A hA
  have := finiteDimensional_endomorphisms A (hE.rosatiPositive F L A hA)
  have hs : A.rosati (u - A.rosati u) = -(u - A.rosati u) := by
    rw [rosati_sub A hP hF, rosati_rosati A hP hF, neg_sub]
  have h0 : u - A.rosati u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hH := skew_hypotheses A hE hA hs h0
  refine vanishes_of_generating hG hH _ (fun a ha => ?_) (fun a => ?_)
  · have := hE.mordellWeil F L A hA a
    obtain ⟨P, hP0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).mp (Nat.pos_of_ne_zero ha)
    exact isGenerating_of_point A (hE.equivariance F L A hA) hF hK a P hP0
  · have := selmer_finiteDimensional hG hH a
    exact (finrank_points_le A hK (hE.mordellWeil F L A hA) a).trans (Nat.le_add_left _ _)

end B0198.Twists
