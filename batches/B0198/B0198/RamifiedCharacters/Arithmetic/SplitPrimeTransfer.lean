module

public import B0198.RamifiedCharacters.Descent.ContinuousTransfer
public import B0198.RamifiedCharacters.Arithmetic.IdealPairCharacter
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Homeomorph.Lemmas

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField IsDedekindDomain
open scoped Pointwise

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]

theorem same_prime {E : Type} [Field E] [Algebra F E]
    (P : Ideal (𝓞 E)) (p r : PrimeIdeal F)
    [P.LiesOver p.asIdeal] [P.LiesOver r.asIdeal] : p = r := by
  apply HeightOneSpectrum.ext
  ext x
  rw [Ideal.mem_of_liesOver P p.asIdeal, Ideal.mem_of_liesOver P r.asIdeal]

omit [NumberField F] in
theorem split_prime_restriction (K : IntermediateField F L) [NumberField K]
    [IsGalois F K] (q : PrimeIdeal K) (P : Ideal (𝓞 L)) [P.LiesOver q.asIdeal]
    (split : ∀ σ : Gal(K/F), σ • q.asIdeal = q.asIdeal → σ = 1)
    (g : Gal(L/F)) (hg : (g⁻¹ • P).LiesOver q.asIdeal) :
    AlgEquiv.restrictNormalHom K g = 1 := by
  rw [← inv_eq_one, ← map_inv]
  apply split
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    Ideal.mem_of_liesOver P q.asIdeal]
  have e : algebraMap (𝓞 K) (𝓞 L) (AlgEquiv.restrictNormalHom K g • x) =
      g • algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K g x.val)
  rw [e, Ideal.mem_of_liesOver (g⁻¹ • P) q.asIdeal,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]

theorem split_prime_transfer : Statements.SplitPrimeTransfer := by
  classical
  intro F L _ _ _ _ _ _ _ K _ _ p q ne odd above split cl M _ _ _ _ _ t fixed
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  have oq (i : Bool) : (2 : 𝓞 K) ∉ (q i).asIdeal := by
    have := above i
    have h := odd i
    rwa [Ideal.mem_of_liesOver (q i).asIdeal (p i).asIdeal, map_ofNat] at h
  have nq : q false ≠ q true := by
    intro eq
    have h := above false
    rw [eq] at h
    have := above true
    exact ne (same_prime (q true).asIdeal _ _)
  obtain ⟨χ, spec⟩ := prime_pair_character K L (q false) (q true) (oq _) (oq _) nq cl
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) K
  have ker : π.ker = K.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      exact (AlgEquiv.restrictNormalHom_apply K g ⟨x, hx⟩).symm.trans
        (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩))
    intro h
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((AlgEquiv.restrictNormalHom_apply K g x).trans (h x.val x.property))
  let e := K.fixingSubgroupEquiv
  let z (g : Gal(L/F)) := if h : g ∈ K.fixingSubgroup then χ.val (e ⟨g, h⟩) • t else 0
  have ze (g : Gal(L/F)) (h : g ∈ K.fixingSubgroup) : z g = χ.val (e ⟨g, h⟩) • t :=
    dite_eq_left h
  have ce : Continuous e := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := e.symm.toEquiv) (continuous_restriction K)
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
  obtain ⟨c, cc, mc, atH, rest⟩ := continuous_transfer π K.fixingSubgroup z
    (AlgEquiv.restrictNormalHom_surjective L) ker K.fixingSubgroup_isOpen cz mul
  have support (r : PrimeIdeal F) (hr : (2 : 𝓞 F) ∉ r.asIdeal)
      (P : Ideal (𝓞 L)) (prime : P.IsPrime) (lies : P.LiesOver r.asIdeal)
      (u : Gal(L/F)) (hu : u ∈ P.inertia Gal(L/F)) (g : Gal(L/F))
      (nz : z (g⁻¹ * u * g) ≠ 0) : ∃ i, r = p i ∧ (g⁻¹ • P).LiesOver (q i).asIdeal := by
    let W := g⁻¹ • P
    have hw : W.IsPrime := prime.smul _
    have wo : W.LiesOver r.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      have fix : g • algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) x :=
        RingOfIntegers.ext (g.commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver P r.asIdeal x
    let s : PrimeIdeal K := ⟨W.under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot r.ne_bot _⟩
    have hs : s.asIdeal.LiesOver r.asIdeal := Ideal.LiesOver.tower_bot W s.asIdeal _
    have os : (2 : 𝓞 K) ∉ s.asIdeal := by
      rwa [Ideal.mem_of_liesOver s.asIdeal r.asIdeal, map_ofNat] at hr
    have mem : g⁻¹ * u * g ∈ K.fixingSubgroup := by
      by_contra hn
      exact nz (dite_eq_right hn)
    have hi : g⁻¹ * u * g ∈ W.inertia Gal(L/F) := by
      unfold W
      rw [Ideal.inertia_smul]
      exact ⟨u, hu, by simp⟩
    have ram : ∃ v ∈ W.inertia Gal(L/K), χ.val v ≠ 0 := by
      refine ⟨e ⟨_, mem⟩, hi, fun hv => nz ?_⟩
      rw [ze _ mem, hv, zero_smul]
    have pair : ∃ i, s = q i := by
      rcases (spec s W os hw ⟨rfl⟩).mp ram with h | h
      · exact ⟨false, h⟩
      exact ⟨true, h⟩
    obtain ⟨i, eq⟩ := pair
    have hiq := above i
    rw [eq] at hs
    exact ⟨i, same_prime (q i).asIdeal _ _, eq ▸ (show W.LiesOver s.asIdeal from ⟨rfl⟩)⟩
  refine ⟨χ, c, cc, mc, ?_, ?_⟩
  · intro i P prime lies
    refine ⟨(spec _ _ (oq i) prime lies).mpr (by cases i <;> simp), ?_⟩
    intro u hu
    have fix : u ∈ K.fixingSubgroup := by
      rw [← ker, MonoidHom.mem_ker]
      apply split_prime_restriction K (q i) P (split i)
      have h := Ideal.inertia_le_stabilizer P hu
      rwa [MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ h)]
    refine ⟨fix, (atH u fix ?_).trans (ze u fix)⟩
    intro g hg
    by_contra nz
    have := above i
    obtain ⟨j, eq, hj⟩ := support (p i) (odd i) P prime
      (Ideal.LiesOver.trans P (q i).asIdeal (p i).asIdeal) u hu g nz
    have ij : i = j := by
      cases i <;> cases j
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    subst j
    exact hg (split_prime_restriction K (q i) P (split i) g hj)
  intro r hr other P prime lies
  apply rest
  intro u hu _ g
  by_contra nz
  obtain ⟨i, eq, _⟩ := support r hr P prime lies u hu g nz
  exact other i eq

end B0198.RamifiedCharacters
