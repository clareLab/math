module

public import B0198.Moment.Local.Conditions
public import B0198.Cohomology.BinaryKummer
public import B0198.Cohomology.FieldLocalization

@[expose] public section

namespace B0198.Moment.Local

open B0198.Cohomology

noncomputable def binarySign (K : Type) [Field K] : ZMod 2 →+ binaryRoots K :=
  ZMod.lift 2 ⟨zmultiplesHom (binaryRoots K) (negativeUnit K), by
    change ((2 : ℕ) : ℤ) • negativeUnit K = 0
    rw [Nat.cast_ofNat, two_zsmul]
    exact binaryRoots_double _⟩

theorem binary_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem binarySign_one (K : Type) [Field K] : binarySign K 1 = negativeUnit K := by
  have e : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := Int.cast_one.symm
  rw [e, binarySign, ZMod.lift_coe]
  exact one_zsmul _

theorem binarySign_bijective (K : Type) [Field K] [CharZero K] :
    Function.Bijective (binarySign K) := by
  constructor
  · intro x y h
    rcases binary_cases x with rfl | rfl <;> rcases binary_cases y with rfl | rfl
    · rfl
    · rw [map_zero, binarySign_one] at h
      exact absurd h.symm (negativeUnit_ne_zero)
    · rw [map_zero, binarySign_one] at h
      exact absurd h (negativeUnit_ne_zero)
    · rfl
  · intro x
    rcases binaryRoots_cases x with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, binarySign_one K⟩

theorem centralCocycle_comp {G A B : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
    [AddCommGroup B] (φ : A →+ B) {c : G → G → A} (hc : CentralCocycle c) :
    CentralCocycle fun g h => φ (c g h) := by
  refine ⟨hc.1.comp φ, fun g h k => ?_⟩
  rw [← map_add, ← map_add, hc.2]

theorem centralBoundary_comp {G A B : Type} [Group G] [TopologicalSpace G] [AddCommGroup A]
    [AddCommGroup B] (φ : A →+ B) {c : G → G → A} (hc : CentralBoundary c) :
    CentralBoundary fun g h => φ (c g h) := by
  obtain ⟨b, hb, e⟩ := hc
  refine ⟨fun g => φ (b g), hb.comp φ, fun g h => ?_⟩
  show φ (b g) + φ (b h) - φ (b (g * h)) = φ (c g h)
  rw [← e, map_sub, map_add]

theorem centralBoundary_of_comp {G A B : Type} [Group G] [TopologicalSpace G]
    [AddCommGroup A] [AddCommGroup B] (φ : A ≃+ B) {c : G → G → A}
    (hc : CentralBoundary fun g h => φ (c g h)) : CentralBoundary c := by
  have h := centralBoundary_comp φ.symm.toAddMonoidHom hc
  simpa using h

theorem incl_binarySign {K k : Type} [Field K] [Field k]
    {f : AlgebraicClosure K →+* AlgebraicClosure k}
    {r : Localization (absoluteUnits K) (absoluteUnits k)} (hr : InducedBy r f) (x : ZMod 2) :
    r.incl (binarySign K x).val = (binarySign k x).val := by
  rcases binary_cases x with rfl | rfl
  · rw [map_zero, map_zero]
    exact map_zero _
  · rw [binarySign_one, binarySign_one]
    apply unitValue_injective
    rw [hr.2]
    change f (-1) = -1
    rw [map_neg, map_one]

theorem pull_rootCochain {K k : Type} [Field K] [Field k]
    {f : AlgebraicClosure K →+* AlgebraicClosure k}
    {r : Localization (absoluteUnits K) (absoluteUnits k)} (hr : InducedBy r f)
    (E : (absoluteUnits K).G → (absoluteUnits K).G → ZMod 2) :
    r.pull (rootCochain fun g h => binarySign K (E g h)) =
      rootCochain fun g h => binarySign k (E (r.res g) (r.res h)) := by
  funext g h
  exact incl_binarySign hr _

theorem rootCochain_double {K : Type} [Field K]
    (c : (absoluteUnits K).G → (absoluteUnits K).G → binaryRoots K) :
    rootCochain c + rootCochain c = 0 := by
  funext g h
  exact (c g h).property

end B0198.Moment.Local
