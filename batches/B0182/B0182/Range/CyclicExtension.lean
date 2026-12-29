module

public import B0182.Range.PolynomialFibers
public import B0182.Reduction.PrimePower

@[expose] public section

namespace B0182

open B0058 MeasureTheory MeasurableSpace

theorem abramovCyclicExtension : AbramovCyclicExtension := by
  intro p r k hp _ hk hkp Γ _ _ ht t hg X _ _ μ hsys herg hord
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := hsys.standardBorelSpace
  have := hsys.isProbabilityMeasure
  have := hsys.measurableConstVAdd
  have : Nonempty X := ⟨(ae_of_all μ fun _ => trivial).exists.choose⟩
  let ν : ProbabilityMeasure X := ⟨μ, inferInstance⟩
  have : VAddInvariantMeasure Γ X ν := hsys.vaddInvariantMeasure
  obtain ⟨E, hfin, hE, hcover⟩ := exists_exhaustion_of_torsion ht
  let : ∀ n, Fintype (E n) := fun n => @Fintype.ofFinite _ (hfin n)
  obtain ⟨π, σ, hπ, hσ, hi, he, hcoord, hs⟩ :=
    exists_equivariant_cornerSupport ν E hE hcover hord
  let Z := cornerSupport Γ ν (k + 1)
  have hc := continuous_vadd_cornerSupport (Γ := Γ) ν (k + 1)
  have hu := eq_of_mem_support_cubeImage ν E hE hcover herg π hπ hcoord
  dsimp only at hu
  rw [support_map_cubeImage ν hπ he hc hs] at hu
  obtain ⟨z, hd⟩ := exists_denseRange_vadd_of_full_support herg hπ he hs
  let N : Nilspace Z :=
    { cube := dynamicalCubes Γ
      comp_mem := fun _ hφ _ hmem => comp_mem_dynamicalCubes _ hφ hmem
      ergodic := mem_dynamicalCubes_one herg hπ he hs
      corner_completion := fun _ c h =>
        dynamicalCornerCompletion_of_unique_completion hc hu hd c h }
  have eq : ∀ n, N.cube n = dynamicalCubes Γ n := fun _ => rfl
  let L := nsmulAddMonoidHom (α := Γ) p
  let H := L.ker
  let K := L.range
  have hH : ∀ a ∈ H, p • a = 0 := fun _ h => h
  obtain ⟨P, Q, hP, hQ, hsep⟩ :=
    exists_separating_pair hc eq (show N.IsStep k from hu) H hd t hg hH hkp
      (by omega) (ht t)
  have hsep' : ∀ γ ∈ K, ∀ x : Z, P (γ +ᵥ x) = P x → Q (γ +ᵥ x) = Q x → γ +ᵥ x = x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := hg a
    have e : L a = (p * n) • t := by
      change p • a = _
      rwa [smul_sub, sub_eq_zero, ← mul_smul] at hn
    rw [e]
    exact hsep _
  have hK : HasAbramovProperty (Γ ⧸ K) k := by
    refine hasAbramovProperty_of_prime hp ?_ hkp
    intro g
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K g
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact ⟨x, rfl⟩
  let G := invariantSets K μ ∪ {s | ∃ R, Statements.IsPolynomial Γ μ k R ∧
    ∃ a : UnitAddCircle, s = R ⁻¹' {a}}
  refine isAbramov_of_forall_integral_mul_conj_eq_zero fun u hu C hC horth => ?_
  refine ae_eq_zero_of_generateFrom (P := {R | Statements.IsPolynomial Γ μ k R})
    (G := G) (fun R hR => hR.1) (isPolynomial_zero k)
    (fun U hU R hR => ?_) hu hC horth (fun A hA => ?_) (fun A hA ε hε => ?_) ?_
  · show Statements.IsPolynomial Γ μ k (U - R)
    rw [show U - R = fun x => U x + -R x from funext fun _ => sub_eq_add_neg _ _]
    exact isPolynomial_add hU (isPolynomial_neg hR)
  · rcases hA with h | ⟨R, hR, a, rfl⟩
    · exact h.1
    · exact hR.1 (measurableSet_singleton a)
  · rcases hA with h | ⟨R, hR, a, rfl⟩
    · exact exists_approx_of_quotient ht hsys herg hord K hK h hε
    · exact exists_approx_of_isPolynomial hR a hε
  · intro B hB
    refine ⟨π ⁻¹' (σ ⁻¹' B), generateFrom_of_separating_pair hc K hP hQ hsep' hπ he _
      (hσ hB), ?_⟩
    filter_upwards [hi] with x hx
    change x ∈ B ↔ σ (π x) ∈ B
    rw [hx]

theorem abramovBoundedExponent : Statements.AbramovBoundedExponent :=
  abramovBoundedExponent_of_cyclicExtension abramovCyclicExtension

theorem strongInverseFamilies : Statements.StrongInverseFamilies :=
  strongInverseFamilies_of_cyclicExtension abramovCyclicExtension

end B0182
