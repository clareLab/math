module

public import B0199.Cohomology.Maps
public import B0199.Algebra.Decomposition

@[expose] public section

noncomputable section

namespace B0199.Cyclic

open B0198.Arithmetic B0198.Twists NumberField

variable (p : ℕ) [Fact p.Prime]

section Family

variable {G : Type} {N : ℕ}

def actionFamily (ρ : G → Module.End ℚ_[p] (SpaceP p N)) (Z : Module.End ℚ_[p] (SpaceP p N)) :
    Option G → Module.End ℚ_[p] (SpaceP p N) :=
  fun o => o.elim Z ρ

variable {p}

theorem isStableUnder_actionFamily {ρ : G → Module.End ℚ_[p] (SpaceP p N)}
    {Z : Module.End ℚ_[p] (SpaceP p N)} {W : Submodule ℚ_[p] (SpaceP p N)} :
    IsStableUnder (actionFamily p ρ Z) W ↔ (∀ g, ∀ x ∈ W, ρ g x ∈ W) ∧ ∀ x ∈ W, Z x ∈ W :=
  ⟨fun h => ⟨fun g => h (some g), h none⟩, fun h o => by
    cases o with
    | none => exact h.2
    | some g => exact h.1 g⟩

theorem semisimpleP_iff [Group G] {ρ : Representation ℚ_[p] G (SpaceP p N)}
    {Z : Module.End ℚ_[p] (SpaceP p N)} :
    SemisimpleP p ρ Z ↔ IsSemisimpleUnder (actionFamily p (fun g => ρ g) Z) := by
  constructor
  · intro h W hW
    rw [isStableUnder_actionFamily] at hW
    obtain ⟨W', hc, h1, h2⟩ := h W hW.1 hW.2
    exact ⟨W', hc, isStableUnder_actionFamily.mpr ⟨h1, h2⟩⟩
  · intro h W h1 h2
    obtain ⟨W', hc, hW'⟩ := h W (isStableUnder_actionFamily.mpr ⟨h1, h2⟩)
    rw [isStableUnder_actionFamily] at hW'
    exact ⟨W', hc, hW'.1, hW'.2⟩

end Family

section Coordinates

variable {N : ℕ} (U : Submodule ℚ_[p] (SpaceP p N))

def coordinateEquiv : U ≃ₗ[ℚ_[p]] SpaceP p (Module.finrank ℚ_[p] U) :=
  LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun ℚ_[p]).symm

def inclusionP : SpaceP p (Module.finrank ℚ_[p] U) →ₗ[ℚ_[p]] SpaceP p N :=
  U.subtype ∘ₗ (coordinateEquiv p U).symm.toLinearMap

def retractionP (P : Module.End ℚ_[p] (SpaceP p N)) (hP : ∀ x, P x ∈ U) :
    SpaceP p N →ₗ[ℚ_[p]] SpaceP p (Module.finrank ℚ_[p] U) :=
  (coordinateEquiv p U).toLinearMap ∘ₗ LinearMap.codRestrict U P hP

variable {U}

theorem inclusionP_mem (y : SpaceP p (Module.finrank ℚ_[p] U)) : inclusionP p U y ∈ U :=
  ((coordinateEquiv p U).symm y).2

theorem inclusionP_injective : Function.Injective (inclusionP p U) :=
  Subtype.val_injective.comp (coordinateEquiv p U).symm.injective

theorem inclusionP_retractionP {P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (x : SpaceP p N) : inclusionP p U (retractionP p U P hP x) = P x := by
  simp [inclusionP, retractionP]

theorem retractionP_inclusionP {P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (hself : ∀ x ∈ U, P x = x) (y : SpaceP p (Module.finrank ℚ_[p] U)) :
    retractionP p U P hP (inclusionP p U y) = y := by
  apply inclusionP_injective p
  rw [inclusionP_retractionP, hself _ (inclusionP_mem p y)]

theorem exists_inclusionP_eq {x : SpaceP p N} (hx : x ∈ U) :
    ∃ y, inclusionP p U y = x :=
  ⟨coordinateEquiv p U ⟨x, hx⟩, by simp [inclusionP]⟩

variable {G : Type} [Group G]

def restrictRep (ρ : Representation ℚ_[p] G (SpaceP p N)) (P : Module.End ℚ_[p] (SpaceP p N))
    (hP : ∀ x, P x ∈ U) (hself : ∀ x ∈ U, P x = x) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) :
    Representation ℚ_[p] G (SpaceP p (Module.finrank ℚ_[p] U)) where
  toFun g := retractionP p U P hP ∘ₗ ρ g ∘ₗ inclusionP p U
  map_one' := LinearMap.ext fun y => by
    simp [retractionP_inclusionP p hP hself]
  map_mul' g h := LinearMap.ext fun y => by
    change retractionP p U P hP (ρ (g * h) (inclusionP p U y)) =
      retractionP p U P hP (ρ g (inclusionP p U (retractionP p U P hP
        (ρ h (inclusionP p U y)))))
    rw [inclusionP_retractionP, hself _ (hU h _ (inclusionP_mem p y)), map_mul,
      mul_apply_eq_comp]

def restrictOp (Z : Module.End ℚ_[p] (SpaceP p N)) (P : Module.End ℚ_[p] (SpaceP p N))
    (hP : ∀ x, P x ∈ U) : Module.End ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] U)) :=
  retractionP p U P hP ∘ₗ Z ∘ₗ inclusionP p U

theorem inclusionP_restrictOp {Z P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (hself : ∀ x ∈ U, P x = x) (hZ : ∀ x ∈ U, Z x ∈ U) (y : SpaceP p (Module.finrank ℚ_[p] U)) :
    inclusionP p U (restrictOp p Z P hP y) = Z (inclusionP p U y) := by
  simp only [restrictOp, LinearMap.coe_comp, Function.comp_apply]
  rw [inclusionP_retractionP, hself _ (hZ _ (inclusionP_mem p y))]

theorem retractionP_op {Z P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (hself : ∀ x ∈ U, P x = x) (hZ : ∀ x ∈ U, Z x ∈ U) (hPZ : ∀ x, P (Z x) = Z (P x))
    (x : SpaceP p N) :
    retractionP p U P hP (Z x) = restrictOp p Z P hP (retractionP p U P hP x) := by
  apply inclusionP_injective p
  rw [inclusionP_restrictOp p hP hself hZ, inclusionP_retractionP, inclusionP_retractionP, hPZ]

theorem inclusionP_restrictRep {ρ : Representation ℚ_[p] G (SpaceP p N)}
    {P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U) (hself : ∀ x ∈ U, P x = x)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (g : G) (y : SpaceP p (Module.finrank ℚ_[p] U)) :
    inclusionP p U (restrictRep p ρ P hP hself hU g y) = ρ g (inclusionP p U y) := by
  change inclusionP p U (retractionP p U P hP (ρ g (inclusionP p U y))) = _
  rw [inclusionP_retractionP, hself _ (hU g _ (inclusionP_mem p y))]

theorem retractionP_rep {ρ : Representation ℚ_[p] G (SpaceP p N)}
    {P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U) (hself : ∀ x ∈ U, P x = x)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hPρ : ∀ g x, P (ρ g x) = ρ g (P x)) (g : G)
    (x : SpaceP p N) :
    retractionP p U P hP (ρ g x) = restrictRep p ρ P hP hself hU g (retractionP p U P hP x) := by
  apply inclusionP_injective p
  rw [inclusionP_restrictRep p hP hself hU, inclusionP_retractionP, inclusionP_retractionP, hPρ]

theorem continuous_restrictRep [TopologicalSpace G] {ρ : Representation ℚ_[p] G (SpaceP p N)}
    {P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U) (hself : ∀ x ∈ U, P x = x)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hc : Continuous fun x : G × SpaceP p N => ρ x.1 x.2) :
    Continuous fun x : G × SpaceP p (Module.finrank ℚ_[p] U) =>
      restrictRep p ρ P hP hself hU x.1 x.2 :=
  (continuous_spaceP p (retractionP p U P hP)).comp (hc.comp (continuous_fst.prodMk
    ((continuous_spaceP p (inclusionP p U)).comp continuous_snd)))

theorem inclusionP_aeval {Z P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (hself : ∀ x ∈ U, P x = x) (hZ : ∀ x ∈ U, Z x ∈ U) (q : Polynomial ℚ_[p])
    (y : SpaceP p (Module.finrank ℚ_[p] U)) :
    inclusionP p U (Polynomial.aeval (restrictOp p Z P hP) q y) =
      Polynomial.aeval Z q (inclusionP p U y) := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    pow_intertwine p (inclusionP_restrictOp p hP hself hZ)]

theorem aeval_restrictOp_eq_zero {Z P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U)
    (hself : ∀ x ∈ U, P x = x) (hZ : ∀ x ∈ U, Z x ∈ U) {q : Polynomial ℚ_[p]}
    (hq : Polynomial.aeval Z q = 0) : Polynomial.aeval (restrictOp p Z P hP) q = 0 := by
  refine LinearMap.ext fun y => inclusionP_injective p ?_
  rw [inclusionP_aeval p hP hself hZ, hq, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem restrict_simple {ρ : Representation ℚ_[p] G (SpaceP p N)}
    {Z P : Module.End ℚ_[p] (SpaceP p N)} (hP : ∀ x, P x ∈ U) (hself : ∀ x ∈ U, P x = x)
    (hs : IsSimpleUnder (actionFamily p (fun g => ρ g) Z) U)
    (W : Submodule ℚ_[p] (SpaceP p (Module.finrank ℚ_[p] U)))
    (hW : ∀ g, ∀ y ∈ W, restrictRep p ρ P hP hself
      (fun g => (isStableUnder_actionFamily.mp hs.1).1 g) g y ∈ W)
    (hWZ : ∀ y ∈ W, restrictOp p Z P hP y ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hU := isStableUnder_actionFamily.mp hs.1
  have hst : IsStableUnder (actionFamily p (fun g => ρ g) Z) (W.map (inclusionP p U)) := by
    rw [isStableUnder_actionFamily]
    refine ⟨fun g x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, hW g y hy, inclusionP_restrictRep p hP hself hU.1 g y⟩
    · obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, hWZ y hy, inclusionP_restrictOp p hP hself hU.2 y⟩
  have hle : W.map (inclusionP p U) ≤ U := by
    rintro _ ⟨y, -, rfl⟩
    exact inclusionP_mem p y
  rcases hs.2.2 _ hle hst with h | h
  · left
    refine eq_bot_iff.mpr fun y hy => ?_
    have : inclusionP p U y ∈ W.map (inclusionP p U) := ⟨y, hy, rfl⟩
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    exact inclusionP_injective p (this.trans (map_zero _).symm)
  · right
    refine eq_top_iff.mpr fun y _ => ?_
    have : inclusionP p U y ∈ W.map (inclusionP p U) := by
      rw [h]
      exact inclusionP_mem p y
    obtain ⟨w, hw, he⟩ := this
    rwa [← inclusionP_injective p he]

end Coordinates

end B0199.Cyclic
