module

public import B0193.Arithmetic.UnramifiedFiniteGeneration
public import B0193.Algebra.LatticeCriterion
public import B0193.Algebra.QuotientStabilization

public section

namespace B0193

open scoped MvPowerSeries.WithPiTopology

private theorem finite_trace_quotient {R X A : Type} [CommRing R] [AddCommGroup X]
    [Module R X] (D L : Submodule R X) (P : Module.End R X)
    (hD : D ≤ L) (hL : L ≤ D ⊔ LinearMap.range P)
    (j : A → X) (sj : Function.Surjective j) (t : A → X ⧸ L)
    (ht : ∀ a, L.mkQ (P (j a)) = t a) :
    Finite ((X ⧸ L) ⧸ AddSubgroup.closure (Set.range t)) ↔
      Finite (X ⧸ (D ⊔ LinearMap.range P)) := by
  let Z := D ⊔ LinearMap.range P
  let f := L.mkQ.toAddMonoidHom
  have hk : f.ker ≤ Z.toAddSubgroup := fun _ hx =>
    hL ((Submodule.Quotient.mk_eq_zero L).mp hx)
  obtain ⟨e, _⟩ := quotient_restriction_equiv Z.toAddSubgroup f L.mkQ_surjective hk
  have he : AddSubgroup.closure (Set.range t) = Z.toAddSubgroup.map f := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨P (j a), (show LinearMap.range P ≤ Z from le_sup_right)
        (LinearMap.mem_range_self P _), ht a⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show x ∈ Z from hx)
      obtain ⟨y, rfl⟩ := hb
      obtain ⟨z, rfl⟩ := sj y
      have hz : f a = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (hD ha)
      rw [map_add, hz, zero_add]
      exact AddSubgroup.subset_closure ⟨z, (ht z).symm⟩
  rw [he]
  constructor
  · intro hx
    exact Finite.of_equiv _ e.symm.toEquiv
  · intro hx
    let : Finite (X ⧸ Z.toAddSubgroup) := hx
    exact Finite.of_equiv _ e.toEquiv

private theorem finite_unramified_trace {p d : ℕ} [Fact p.Prime] {K Ω : Type}
    [Field K] [Field Ω] [Algebra K Ω]
    (π : (Ω ≃ₐ[K] Ω) →* Multiplicative (Fin (d + 2) → PadicInt p))
    (sπ : Function.Surjective π)
    [Module (PadicInt p) (unramifiedModule K Ω p π.ker)]
    [ContinuousSMul (PadicInt p) (unramifiedModule K Ω p π.ker)]
    (ρ : Multiplicative (Fin (d + 2) → PadicInt p) →*
      Module.End (PadicInt p) (unramifiedModule K Ω p π.ker))
    (u : Fin d → Fin (d + 2) → PadicInt p) (h : Fin (d + 2) → PadicInt p)
    (m : ℕ) (τ : Ω ≃ₐ[K] Ω) (hτ : π τ = .ofAdd ((p ^ m) • h)) :
    let X := unramifiedModule K Ω p π.ker
    let j := fun x : π.ker => (Additive.ofMul (QuotientGroup.mk x) : X)
    let U := Submodule.span (PadicInt p) (Set.range u ∪ {(p ^ (m + 1)) • h})
    (∀ g x, ρ (π g) (j x) = j (MulAut.conjNormal g x)) →
    IsClosed (cyclotomicRelations p ρ u h m : Set X) →
    (Finite (coinvariantTraceCokernel p p π (latticePreimage π U) τ) ↔
      Finite (X ⧸ cyclotomicRelations p ρ u h m)) := by
  intro X j U act closed
  let J := latticePreimage π U
  let D := actionDifferences p ρ U
  let L := unramifiedDifferences p π J
  let P := ∑ i ∈ Finset.range p, ρ (.ofAdd h) ^ (p ^ m * i)
  have sj : Function.Surjective j := Additive.ofMul.surjective.comp
    (QuotientGroup.mk'_surjective (unramifiedKernel K Ω p π.ker))
  have eq : L = D.topologicalClosure := by
    unfold L D unramifiedDifferences actionDifferences
    dsimp only
    apply congrArg Submodule.topologicalClosure
    apply congrArg (Submodule.span (PadicInt p))
    ext z
    constructor
    · rintro ⟨g, x, rfl⟩
      exact ⟨(π g.val).toAdd, g.property, j x,
        congrArg (fun y => y - j x) (act g.val x)⟩
    · rintro ⟨v, hv, y, rfl⟩
      obtain ⟨g, hg⟩ := sπ (.ofAdd v)
      obtain ⟨x, rfl⟩ := sj y
      have hg' : g ∈ J := by
        change (π g).toAdd ∈ U
        rw [hg]
        exact hv
      refine ⟨⟨g, hg'⟩, x, ?_⟩
      exact congrArg (fun w => w - j x) ((congrArg (fun a => ρ a (j x)) hg.symm).trans
        (act g x))
  have hd : D ≤ L := by
    rw [eq]
    exact Submodule.le_topologicalClosure D
  have hl : L ≤ D ⊔ LinearMap.range P := by
    rw [eq]
    exact closure_minimal (show D ≤ D ⊔ LinearMap.range P from le_sup_left) closed
  let t := fun x : π.ker => ∑ i ∈ Finset.range p, L.mkQ (j (MulAut.conjNormal (τ ^ i) x))
  refine finite_trace_quotient D L P hd hl j sj t ?_
  intro x
  unfold t P
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg L.mkQ ?_
  have hi := act (τ ^ i) x
  rw [map_pow, hτ, ofAdd_nsmul, map_pow, map_pow, ← pow_mul] at hi
  exact hi

theorem unramified_cyclotomic_criterion : Statements.UnramifiedCyclotomicCriterion := by
  intro p d hp K Ω _ _ _ _ _ π cπ sπ X j V R
  let G := Ω ≃ₐ[K] Ω
  let H := π.ker
  let D := Multiplicative V
  let : T2Space D := inferInstanceAs (T2Space V)
  have hc : IsClosed (H : Set G) := (isClosed_singleton (x := (1 : D))).preimage cπ
  obtain ⟨cx, tx, _⟩ := unramified_module p K Ω H hc
  let : CompactSpace X := cx
  let : T2Space X := tx
  obtain ⟨ν, cν, μ, ⟨cμ, ha, hi, fg⟩, _⟩ :=
    unramified_finite_generation p (d + 2) K Ω π cπ sπ
  let : Module (PadicInt p) X := ν
  let : ContinuousSMul (PadicInt p) X := cν
  let : Module R X := μ
  let : ContinuousSMul R X := cμ
  let : Module.Finite R X := fg
  let : IsScalarTower (PadicInt p) R X := IsScalarTower.of_algebraMap_smul ha
  refine ⟨ν, cν, μ, ?_⟩
  intro F
  refine ⟨cμ, ha, hi, fg, ?_⟩
  let N := (unramifiedKernel K Ω p H).map H.subtype
  obtain ⟨hn, hN, q, cq, sq, hq, ⟨e, ce, _, he⟩, _⟩ :=
    unramified_extension p K Ω D π cπ sπ
  let : N.Normal := hn
  let : IsClosed (N : Set G) := hN
  let f := QuotientGroup.mk' N
  obtain ⟨ρ, ⟨cρ, hρ⟩, _⟩ := kernel_conjugation p (G ⧸ N) D X q cq sq e ce
  have ca : Continuous (fun z : V × X => ρ (.ofAdd z.1) z.2) :=
    cρ.comp ((continuous_ofAdd.comp continuous_fst).prodMk continuous_snd)
  have act (g : G) (x : H) : ρ (π g) (j x) = j (MulAut.conjNormal g x) := by
    have hg : q (f g) = π g := DFunLike.congr_fun hq g
    apply Multiplicative.ofAdd.injective
    apply e.injective
    apply Subtype.ext
    rw [← hg]
    refine (hρ (f g) (j x)).trans ?_
    change f g * (e (QuotientGroup.mk x)).val * (f g)⁻¹ =
      (e (QuotientGroup.mk (MulAut.conjNormal g x))).val
    rw [he, he]
    exact (show f (g * x.val * g⁻¹) = f g * f x.val * (f g)⁻¹ by
      rw [map_mul, map_mul, map_inv]).symm
  have gen (i : Fin (d + 2)) (x : X) :
      ρ (.ofAdd (Pi.single i 1)) x = (1 + MvPowerSeries.X i : R) • x := by
    obtain ⟨g, hg⟩ := sπ (.ofAdd (Pi.single i 1))
    have sj : Function.Surjective j := Additive.ofMul.surjective.comp
      (QuotientGroup.mk'_surjective (unramifiedKernel K Ω p H))
    obtain ⟨y, rfl⟩ := sj x
    have hy := act g y
    rw [hg] at hy
    exact hy.trans (hi i g hg y).symm
  have compare (u : Fin d → V) (h : V) (m : ℕ) (τ : G)
      (hτ : π τ = .ofAdd ((p ^ m) • h)) :
      F u h m τ ↔ Finite (X ⧸ cyclotomicRelations p ρ u h m) := by
    have hs := lattice_scalars p (d + 2) X ρ ca gen
    choose r _hr hr using fun i => hs (u i)
    obtain ⟨t, _, ht⟩ := hs h
    exact finite_unramified_trace π sπ ρ u h m τ hτ act
      (cyclotomic_relations p d X ρ ca gen u h r t hr ht m).1
  obtain ⟨h₁, h₂⟩ := lattice_criterion p d X ρ ca gen
  constructor
  · rw [h₁]
    constructor
    · rintro ⟨u, h, m, hf⟩
      obtain ⟨τ, hτ⟩ := sπ (.ofAdd ((p ^ m) • h))
      exact ⟨u, h, m, τ, hτ, (compare u h m τ hτ).mpr hf⟩
    · rintro ⟨u, h, m, τ, hτ, hf⟩
      exact ⟨u, h, m, (compare u h m τ hτ).mp hf⟩
  · rw [h₂]
    constructor
    · rintro ⟨b, hb, m₀, hm⟩
      exact ⟨b, hb, m₀, fun m h τ hτ => (compare _ _ m τ hτ).mpr (hm m h)⟩
    · rintro ⟨b, hb, m₀, hm⟩
      refine ⟨b, hb, m₀, fun m h => ?_⟩
      obtain ⟨τ, hτ⟩ := sπ (.ofAdd ((p ^ m) • b 1))
      exact (compare _ _ m τ hτ).mp (hm m h τ hτ)

end B0193
