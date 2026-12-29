module

public import B0182.Nilspace.CoprimeOrbits
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace B0182

open B0058 MeasureTheory MeasurableSpace

variable {Γ Z : Type*} [AddCommGroup Γ] [AddAction Γ Z]

def orbitSaturation (H : AddSubgroup Γ) (U : Set Z) : Set Z :=
  {z | ∃ γ : H, γ.val +ᵥ z ∈ U}

theorem orbitSaturation_vadd (H : AddSubgroup Γ) (U : Set Z) (γ : Γ) (hγ : γ ∈ H) :
    (γ +ᵥ ·) ⁻¹' orbitSaturation H U = orbitSaturation H U := by
  ext z
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ + ⟨γ, hγ⟩, by rw [← add_vadd] at hδ; exact hδ⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨δ - ⟨γ, hγ⟩, ?_⟩
    change (δ.val - γ) +ᵥ γ +ᵥ z ∈ U
    rwa [← add_vadd, sub_add_cancel]

variable [TopologicalSpace Z] (hc : ∀ γ : Γ, Continuous fun x : Z => γ +ᵥ x)

include hc

theorem isOpen_orbitSaturation (H : AddSubgroup Γ) {U : Set Z} (hu : IsOpen U) :
    IsOpen (orbitSaturation H U) := by
  simp only [orbitSaturation, Set.ofPred_exists]
  exact isOpen_iUnion fun γ => hu.preimage (hc γ.val)

variable {M : MeasurableSpace Z} [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]
  [PolishSpace Z]
  {N : Nilspace Z} {k : ℕ} (he : ∀ n, N.cube n = dynamicalCubes Γ n) (hk : N.IsStep k)
  (H K : AddSubgroup Γ) {a b : ℕ} [NeZero a] [NeZero b]
  (hab : Nat.Coprime a b) (ha : ∀ γ ∈ H, a • γ = 0) (hb : ∀ γ ∈ K, b • γ = 0)

include he hk hab ha hb in
theorem measurableSet_of_orbitSaturation
    (hH : ∀ U : Set Z, IsOpen U → MeasurableSet[M] (orbitSaturation H U))
    (hK : ∀ U : Set Z, IsOpen U → MeasurableSet[M] (orbitSaturation K U))
    {A : Set Z} (hA : MeasurableSet A) : MeasurableSet[M] A := by
  classical
  obtain ⟨B, hb', -, hB⟩ := TopologicalSpace.exists_countable_basis Z
  have : Countable B := hb'
  let L : Bool → AddSubgroup Γ := fun t => if t then H else K
  let f := fun (x : Z) (p : Bool × B) => decide (x ∈ orbitSaturation (L p.1) p.2.val)
  have hf (m : MeasurableSpace Z)
      (h : ∀ t (U : B), MeasurableSet[m] (orbitSaturation (L t) U.val)) :
      Measurable[m] f := by
    refine Measurable.of_eval fun p => measurable_to_bool ?_
    simpa [f, Set.preimage] using h p.1 p.2
  have hm : Measurable[M] f := hf M fun t U => by
    cases t
    · exact hK U.val (hB.isOpen U.property)
    · exact hH U.val (hB.isOpen U.property)
  have hf' : Measurable f := hf _ fun t U =>
    (isOpen_orbitSaturation hc _ (hB.isOpen U.property)).measurableSet
  have hi : Function.Injective f := by
    intro x y h
    have hl (t : Bool) : y ∈ orbitClosure (L t) x := by
      refine mem_closure_iff.2 fun U hu hy => ?_
      obtain ⟨V, hv, hyv, hvu⟩ := hB.mem_nhds_iff.1 (hu.mem_nhds hy)
      have hy' : y ∈ orbitSaturation (L t) V := ⟨0, by simpa using hyv⟩
      have e := congrFun h (t, ⟨V, hv⟩)
      have hx : x ∈ orbitSaturation (L t) V := of_decide_eq_true (e.trans (decide_eq_true hy'))
      obtain ⟨γ, hγ⟩ := hx
      exact ⟨_, hvu hγ, γ, rfl⟩
    exact (eq_of_mem_orbitClosure_of_coprime hc he hk H x K hab ha hb (hl true) (hl false)).symm
  have hme := hf'.measurableEmbedding hi
  rw [← Set.preimage_image_eq A hi]
  exact hm (hme.measurableSet_image' hA)

end B0182
