module

public import B0198.RamifiedCharacters.Arithmetic.UnramifiedCohomologyBound
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Topology Filter

theorem finite_reduced_cocycles {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {n : ℕ} (σ : Gal(L/F) → (Fin n → ℚ_[2]) →ₗ[ℚ_[2]] (Fin n → ℚ_[2]))
    (σint : ∀ g x, (∀ i, ‖x i‖ ≤ 1) → ∀ i, ‖σ g x i‖ ≤ 1)
    (σmul : ∀ g h x, σ (g * h) x = σ g (σ h x)) (σone : ∀ x, σ 1 x = x)
    (σcont : ∀ x, Continuous fun g => σ g x) (A : Finset (PrimeIdeal F))
    (P : PrimeIdeal F → Ideal (𝓞 L)) (over : ∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal)
    (σtriv : ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), ∀ x, σ g x = x) :
    {r : Gal(L/F) → Fin n → ZMod (2 ^ 1) | IsLocallyConstant r ∧
      (∀ g h, r (g * h) = r g + reducedAction σ σint g (r h)) ∧
      ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), r g = 0}.Finite := by
  have two : ∀ t : ZMod (2 ^ 1), t + t = 0 := by decide
  classical
  let _ : TopologicalSpace (ZMod (2 ^ 1)) := ⊥
  have : DiscreteTopology (ZMod (2 ^ 1)) := ⟨rfl⟩
  let _ : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  have ρmul : ∀ g h y, reducedAction σ σint (g * h) y =
      reducedAction σ σint g (reducedAction σ σint h y) := fun g h y => by
    have hx := liftVector_integral y
    rw [← reduceVector_liftVector y, ← reduceVector_map σ σint (g * h) hx, σmul,
      reduceVector_map σ σint g (σint h _ hx), reduceVector_map σ σint h hx]
  have ρone : ∀ y, reducedAction σ σint 1 y = y := fun y => by
    rw [← reduceVector_liftVector y, ← reduceVector_map σ σint 1 (liftVector_integral y), σone]
  have ρtriv : ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), ∀ y,
      reducedAction σ σint g y = y := by
    intro p hp g hg y
    rw [← reduceVector_liftVector y, ← reduceVector_map σ σint g (liftVector_integral y),
      σtriv p hp g hg]
  let T := conjugates (absoluteInertia A P)
  have sub : {r : Gal(L/F) → Fin n → ZMod (2 ^ 1) | IsLocallyConstant r ∧
      (∀ g h, r (g * h) = r g + reducedAction σ σint g (r h)) ∧
      ∀ p, p ∉ A → ∀ g ∈ (P p).inertia Gal(L/F), r g = 0} ⊆
      (binaryCocycles (reducedAction σ σint) T : Set (Gal(L/F) → Fin n → ZMod (2 ^ 1))) := by
    rintro r ⟨hloc, hcoc, hz⟩
    refine ⟨hloc.continuous, hcoc, fun g => ?_, ?_⟩
    · funext i
      rw [Pi.smul_apply, Pi.zero_apply, two_nsmul]
      exact two (r g i)
    · rintro _ ⟨k, t, ⟨p, hp, ht⟩, rfl⟩
      have one : r 1 = 0 := by
        have h := hcoc 1 1
        rwa [mul_one, ρone, left_eq_add] at h
      rw [hcoc (k * t) k⁻¹, hcoc k t, hz p hp t ht, map_zero, add_zero, ρmul,
        ρtriv p hp t ht, ← hcoc k k⁻¹, mul_inv_cancel, one]
  have nhd : {g : Gal(L/F) | ∀ y, reducedAction σ σint g y = y} ∈ 𝓝 1 := by
    have each : ∀ y : Fin n → ZMod (2 ^ 1), ∀ᶠ g in 𝓝 (1 : Gal(L/F)),
        reducedAction σ σint g y = y := by
      intro y
      have ev := Filter.Tendsto.eventually ((σcont (liftVector y)).continuousAt (x := 1))
        (reduceVector_eventually (σint 1 _ (liftVector_integral y)))
      filter_upwards [ev] with g hg
      rw [← reduceVector_liftVector y, ← reduceVector_map σ σint g (liftVector_integral y),
        hg.2, σone]
    exact Filter.eventually_all.mpr each
  obtain ⟨E, fin, hE⟩ := (krullTopology_mem_nhds_one_iff F L _).mp nhd
  have : NumberField E := NumberField.of_module_finite F E
  have : Finite (Gal(L/F) ⧸ E.fixingSubgroup) := by
    apply E.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← E.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨S, -, reps⟩ := finite_transversal E.fixingSubgroup
  let Tq := (finite_primes_above (E := E) A).toFinset
  obtain ⟨Hfin, -⟩ := absolute_restriction F L E A P Tq Tq subset_rfl over
    (fun p hp q hq => (finite_primes_above (E := E) A).mem_toFinset.mpr ⟨p, hp, hq⟩)
  obtain ⟨cfin, -⟩ := character_bound 1 (reducedAction σ σint) T E.fixingSubgroup S
    (fun k v => hE k.property v) reps Hfin
  exact (Set.toFinite _).subset sub

end B0198.RamifiedCharacters
