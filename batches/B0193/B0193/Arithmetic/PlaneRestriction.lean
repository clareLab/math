module

public import B0193.Arithmetic.RestrictionGenerators
public import B0193.Arithmetic.PlaneCoordinates

public section

namespace B0193

private theorem additive_surjection_of_span {R M : Type} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Fin n → M) (hb : Submodule.span R (Set.range b) = ⊤) :
    ∃ a : (Fin n → R) →+ M, Function.Surjective a := by
  let L : (Fin n → R) →ₗ[R] M :=
    { toFun := fun x => ∑ i, x i • b i
      map_add' := fun x y => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ⟨L.toAddMonoidHom, show Function.Surjective L from ?_⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨Pi.single i 1, ?_⟩
  change ∑ j, (Pi.single i (1 : R) : Fin n → R) j • b j = b i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem plane_restriction : Statements.PlaneRestriction := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ b m q X Y j
  let G := Ω ≃ₐ[K] Ω
  let D := Multiplicative (ZMod (p ^ m))
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : T2Space (Multiplicative (PadicInt p)) := inferInstanceAs (T2Space (PadicInt p))
  have cq : Continuous q := (plane_reduction p m).1.comp
    (plane_coordinates p d G π cπ sπ b).1
  have cJ : IsClosed (q.ker : Set G) := isClosed_eq cq (continuous_const (y := 1))
  let δ := (MonoidHom.snd (Multiplicative (PadicInt p)) D).comp q
  have cδ : Continuous δ := continuous_snd.comp cq
  have h : π.ker ≤ q.ker := by
    intro g hg
    unfold q
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have hz : planeCoordinates π b g = 1 := by
      simp [planeCoordinates, MonoidHom.mem_ker.mp hg]
    rw [hz, map_one]
  have hJ (g : G) : g ∈ q.ker ↔ b.coord 0 (π g).toAdd = 0 ∧ δ g = 1 := by
    change q g = 1 ↔ (q g).1 = 1 ∧ (q g).2 = 1
    exact Prod.ext_iff
  have hℓ : b.coord 0 ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun he (b 0)
    simp [Module.Basis.coord_apply] at hz
  obtain ⟨f, cf, cl, hf, H⟩ := restriction_generators p (d + 2) K Ω π cπ sπ D δ cδ
    (b.coord 0) hℓ q.ker cJ h hJ
  refine ⟨h, f, cf, cl, hf, ?_, ?_⟩
  · intro g hg x
    let a := QuotientGroup.mk' (unramifiedKernel K Ω p q.ker)
    let t : q.ker := ⟨g, hg⟩
    let i := Subgroup.inclusion h
    have he : i (MulAut.conjNormal g x) = t * i x * t⁻¹ := Subtype.ext rfl
    unfold j
    rw [hf, hf]
    apply congrArg Additive.ofMul
    change a (i (MulAut.conjNormal g x)) = a (i x)
    rw [he, map_mul, map_mul, map_inv, mul_comm (a t), mul_inv_cancel_right]
  · obtain ⟨_, _, _, μ, cμ, _⟩ := unramified_module p K Ω q.ker cJ
    let : Module (PadicInt p) Y := μ
    let D₀ := Submodule.span (PadicInt p) ((fun x : q.ker =>
      (Additive.ofMul (QuotientGroup.mk x) : Y)) '' {x : q.ker | π x.val = 1})
    obtain ⟨hr, _, u, hu⟩ := H μ cμ
    have he : f.range = D₀.toAddSubgroup := SetLike.coe_injective hr
    suffices ∀ Z : AddSubgroup Y, Z = D₀.toAddSubgroup →
        ∃ a : (Fin (d + 1) → PadicInt p) →+ (Y ⧸ Z), Function.Surjective a from this _ he
    rintro Z rfl
    have hs := additive_surjection_of_span u hu
    exact hs

end B0193
