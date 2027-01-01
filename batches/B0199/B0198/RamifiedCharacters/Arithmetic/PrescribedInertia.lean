module

public import B0198.RamifiedCharacters.Arithmetic.AuxiliaryPrimes
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRestriction
public import B0198.RamifiedCharacters.Arithmetic.InertiaGenerator
public import B0198.RamifiedCharacters.Arithmetic.SplitPrimeTransfer
public import B0198.RamifiedCharacters.Descent.OpenSubgroupTransfer
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Homeomorph.Lemmas

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField Multiplicative
open scoped Pointwise

theorem inertia_character_value {F L : Type} [Field F] [NumberField F] [Field L]
    [Algebra F L] [IsAlgClosure F L] (p : PrimeIdeal F) (P : Ideal (𝓞 L))
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal)
    (τ : P.inertia Gal(L/F)) (mov : ∃ a : F, ∃ y : L, y ^ 2 = algebraMap F L a ∧ τ.val y ≠ y)
    (v : P.inertia Gal(L/F) → Binary) (add : ∀ g h, v (g * h) = v g + v h)
    (cont : IsLocallyConstant v) (nz : ∃ g, v g ≠ 0) : v τ = 1 := by
  let I := P.inertia Gal(L/F)
  let A := Multiplicative Binary
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let π : I →* A :=
    { toFun := fun g => ofAdd (v g)
      map_one' := congrArg ofAdd (show v 1 = 0 by simpa using (add 1 1).symm)
      map_mul' := fun g h => congrArg ofAdd (add g h) }
  have cp : Continuous π := (cont.comp ofAdd).continuous
  have hp : IsPGroup 2 A := fun x => ⟨1, (by decide : ∀ b : Multiplicative Binary,
    b ^ (2 ^ (1 : ℕ)) = 1) x⟩
  obtain ⟨g, hg⟩ := nz
  apply (binary_eq _ _).mpr
  refine iff_of_false (fun h => hg ?_) one_ne_zero
  have e := (inertia_generator F L p P odd prime lies).2 τ mov A π cp hp g
  have eq : π τ = 1 := congrArg ofAdd h
  rw [eq, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at e
  exact congrArg toAdd e

theorem prescribed_inertia : Statements.PrescribedInertia := by
  classical
  intro F L _ _ _ _ _ K _
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let f (s : PrimeIdeal K) : PrimeIdeal F := ⟨s.asIdeal.under (𝓞 F), inferInstance,
    Ideal.IsIntegral.under_ne_bot _ s.ne_bot⟩
  have hf (s : PrimeIdeal K) : s.asIdeal.LiesOver (f s).asIdeal := ⟨rfl⟩
  obtain ⟨S, bound, aux⟩ := auxiliary_primes K L f
  refine ⟨S, bound, ?_⟩
  intro p P odd out prime lies τ mov E _ _ i dec M _ _ _ _ _ t fixed unram
  let q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : P.LiesOver q.asIdeal := ⟨rfl⟩
  have qp : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P q.asIdeal _
  have fq : f q = p := same_prime q.asIdeal _ _
  have oq : (2 : 𝓞 K) ∉ q.asIdeal := by
    rwa [Ideal.mem_of_liesOver q.asIdeal p.asIdeal, map_ofNat] at odd
  have nq : f q ∉ S := by rwa [fq]
  obtain ⟨χ, spec⟩ := aux q oq nq
  have single := decomposition_restriction F L K E i q P prime hq dec
  let I := P.inertia Gal(L/F)
  have sub : I ≤ K.fixingSubgroup := by
    intro g hg
    apply (single g).mp
    have hs := Ideal.inertia_le_stabilizer P hg
    rwa [MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ hs)]
  let e := K.fixingSubgroupEquiv
  have ce : Continuous e := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := e.symm.toEquiv) (continuous_restriction K)
  let v (g : I) := χ.val (e ⟨g.val, sub g.property⟩)
  have vt : v τ = 1 := by
    apply inertia_character_value p P odd prime lies τ mov
    · intro g h
      change χ.val (e (⟨g.val, sub g.property⟩ * ⟨h.val, sub h.property⟩)) = _
      rw [map_mul, χ.property.2.1]
    · have cv : Continuous v := (χ.property.1.comp ce).comp
        (continuous_subtype_val.subtype_mk fun g : I => sub g.property)
      exact (IsLocallyConstant.of_discrete (id : Binary → Binary)).comp_continuous cv
    obtain ⟨g, hg, ne⟩ := (spec q P oq nq prime hq).mpr rfl
    refine ⟨⟨(e.symm g).val, hg⟩, ?_⟩
    change χ.val (e (e.symm g)) ≠ 0
    rwa [e.apply_symm_apply]
  let z (g : Gal(L/F)) := if h : g ∈ K.fixingSubgroup then χ.val (e ⟨g, h⟩) • t else 0
  have ze (g : Gal(L/F)) (h : g ∈ K.fixingSubgroup) : z g = χ.val (e ⟨g, h⟩) • t :=
    dite_eq_left h
  have cz : Continuous (fun g : K.fixingSubgroup => z g) := by
    simp only [ze _ (Subtype.property _)]
    exact (continuous_of_discreteTopology (f := fun b : Binary => b • t)).comp
      (χ.property.1.comp ce)
  have mul (g) (hg : g ∈ K.fixingSubgroup) (h) (hh : h ∈ K.fixingSubgroup) :
      z (g * h) = z g + g • z h := by
    rw [ze _ (K.fixingSubgroup.mul_mem hg hh), ze g hg, ze h hh]
    change χ.val (e (⟨g, hg⟩ * ⟨h, hh⟩)) • t = _
    rw [map_mul, χ.property.2.1, add_smul]
    generalize χ.val (e ⟨h, hh⟩) = b
    have cases : b = 0 ∨ b = 1 := (by decide : ∀ x : Binary, x = 0 ∨ x = 1) b
    rcases cases with rfl | rfl <;> simp [fixed g hg]
  have : Finite (Gal(L/F) ⧸ K.fixingSubgroup) := by
    apply K.fixingSubgroup.index_ne_zero_iff_finite.mp
    rw [← K.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  obtain ⟨c, cc, mc, atH, rest⟩ :=
    open_subgroup_transfer K.fixingSubgroup z K.fixingSubgroup_isOpen cz mul
  have support (r : PrimeIdeal F) (hr : (2 : 𝓞 F) ∉ r.asIdeal) (nr : r ∉ S)
      (Q : Ideal (𝓞 L)) (pr : Q.IsPrime) (over : Q.LiesOver r.asIdeal)
      (u : Gal(L/F)) (hu : u ∈ Q.inertia Gal(L/F)) (g : Gal(L/F))
      (mem : g⁻¹ * u * g ∈ K.fixingSubgroup) (nz : z (g⁻¹ * u * g) ≠ 0) :
      r = p ∧ (g⁻¹ • Q).LiesOver q.asIdeal := by
    let W := g⁻¹ • Q
    have hw : W.IsPrime := pr.smul _
    have wo : W.LiesOver r.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have fix : g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) x :=
        RingOfIntegers.ext (g.commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver Q r.asIdeal x
    let s : PrimeIdeal K := ⟨W.under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot r.ne_bot _⟩
    have hs : s.asIdeal.LiesOver r.asIdeal := Ideal.LiesOver.tower_bot W s.asIdeal _
    have os : (2 : 𝓞 K) ∉ s.asIdeal := by
      rwa [Ideal.mem_of_liesOver s.asIdeal r.asIdeal, map_ofNat] at hr
    have fs : f s = r := same_prime s.asIdeal _ _
    have hi : g⁻¹ * u * g ∈ W.inertia Gal(L/F) := by
      unfold W
      rw [Ideal.inertia_smul]
      exact ⟨u, hu, by simp⟩
    have eq : s = q := by
      apply (spec s W os (by rwa [fs]) hw ⟨rfl⟩).mp
      refine ⟨e ⟨_, mem⟩, hi, fun hv => nz ?_⟩
      rw [ze _ mem, hv, zero_smul]
    exact ⟨fs.symm.trans ((congrArg f eq).trans fq),
      eq ▸ (show W.LiesOver s.asIdeal from ⟨rfl⟩)⟩
  refine ⟨c, cc, mc, ?_, ?_⟩
  · have vanish (u) (hu : u ∈ I) (g) (ng : g ∉ K.fixingSubgroup)
        (mem : g⁻¹ * u * g ∈ K.fixingSubgroup) : z (g⁻¹ * u * g) = 0 := by
      by_contra nz
      exact ng ((single g).mp (support p odd out P prime lies u hu g mem nz).2)
    obtain ⟨b, hb⟩ := atH I sub vanish
    rw [hb _ τ.property, unram _ τ.property, sub_self, add_zero, ze _ (sub τ.property)]
    exact (congrArg (fun x : Binary => x • t) vt).trans (one_smul _ _)
  intro r hr nr ne Q pr over
  apply rest
  intro u hu g mem
  by_contra nz
  exact ne (support r hr nr Q pr over u hu g mem nz).1

end B0198.RamifiedCharacters
