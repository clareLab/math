module

public import B0198.RamifiedCharacters.Arithmetic.PrescribedInertia
public import B0198.RamifiedCharacters.Arithmetic.QuadraticKummer
public import B0198.RamifiedCharacters.Arithmetic.InertiaDivisibility
public import B0198.RamifiedCharacters.Arithmetic.UnramifiedSquareRoot
public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

namespace B0198.Moment.Local

open B0198.Arithmetic B0198.RamifiedCharacters NumberField IntermediateField IsDedekindDomain
open scoped Pointwise

theorem under_ne_of_liesOver {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (S : Finset (PrimeIdeal F))
    (s : PrimeIdeal K) (r : PrimeIdeal F) (h : s.asIdeal.LiesOver r.asIdeal) (hr : r ∉ S) :
    ∀ u ∈ S, s.asIdeal.under (𝓞 F) ≠ u.asIdeal := by
  intro u hu he
  have e : r = u := HeightOneSpectrum.ext (h.over.trans he)
  exact hr (e ▸ hu)

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]

omit [NumberField F] in
theorem mem_fixingSubgroup_of_liesOver (K : IntermediateField F L) [NumberField K]
    (P : Ideal (𝓞 L)) (prime : P.IsPrime) (q : PrimeIdeal K) (hq : P.LiesOver q.asIdeal)
    (hD : MulAction.stabilizer Gal(L/F) P ≤ K.fixingSubgroup) (g : Gal(L/F))
    (hg : (g⁻¹ • P).LiesOver q.asIdeal) : g ∈ K.fixingSubgroup := by
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨h, hh⟩ := absolute_prime_conjugacy K L q P (g⁻¹ • P) prime hq (prime.smul _) hg
  let h' := K.fixingSubgroupEquiv.symm h
  have e : h'.val • P = g⁻¹ • P := by
    rw [← hh]
    rfl
  have hs : g * h'.val ∈ MulAction.stabilizer Gal(L/F) P := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, e, smul_inv_smul]
  have h2 := K.fixingSubgroup.mul_mem (hD hs) (K.fixingSubgroup.inv_mem h'.property)
  simpa using h2

theorem prescribed_inertia_cocycle (K : IntermediateField F L) [FiniteDimensional F K]
    [NumberField K] (S : Finset (PrimeIdeal F)) (p : PrimeIdeal F) (P : Ideal (𝓞 L))
    (prime : P.IsPrime) (lies : P.LiesOver p.asIdeal) (odd : (2 : 𝓞 F) ∉ p.asIdeal)
    (out : p ∉ S) (hD : MulAction.stabilizer Gal(L/F) P ≤ K.fixingSubgroup)
    (τ : Gal(L/F)) (hτ : τ ∈ P.inertia Gal(L/F))
    (mov : ∃ b : F, ∃ y : L, y ^ 2 = algebraMap F L b ∧ τ y ≠ y) (a : Kˣ)
    (ha : ∀ r : PrimeIdeal K, (∀ s ∈ S, r.asIdeal.under (𝓞 F) ≠ s.asIdeal) →
      ord r a = if r.asIdeal = P.under (𝓞 K) then 1 else 0)
    {U : Type} [AddCommGroup U] [Module (ZMod 2) U] [DistribMulAction Gal(L/F) U] (t : U)
    (fixed : ∀ g ∈ K.fixingSubgroup, g • t = t)
    (unram : ∀ g ∈ P.inertia Gal(L/F), ∀ x : U, g • x = x) :
    ∃ c : Gal(L/F) → U, IsLocallyConstant c ∧ (∀ g h, c (g * h) = c g + g • c h) ∧
      c τ = t ∧
      (∀ r : PrimeIdeal F, (2 : 𝓞 F) ∉ r.asIdeal → r ∉ S → r ≠ p →
        ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.LiesOver r.asIdeal →
          ∃ b : U, ∀ g ∈ Q.inertia Gal(L/F), c g = g • b - b) ∧
      ∀ V : Subgroup Gal(L/F), (∀ y : L, y ^ 2 = algebraMap K L a.val →
        ∀ u ∈ V, ∀ g : Gal(L/F), g⁻¹ * u * g ∈ K.fixingSubgroup → (g⁻¹ * u * g) y = y) →
        ∃ b : U, ∀ u ∈ V, c u = u • b - b := by
  classical
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  let : TopologicalSpace U := ⊥
  have : DiscreteTopology U := ⟨rfl⟩
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  obtain ⟨χ, w, hw, eqw⟩ := character_of_root (L := L) a
  let q : PrimeIdeal K := ⟨P.under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : P.LiesOver q.asIdeal := ⟨rfl⟩
  have qp : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P q.asIdeal _
  have ram : ∃ g ∈ P.inertia Gal(L/K), χ.val g ≠ 0 := by
    by_contra h
    push Not at h
    have d := inertia_divisibility K L q P prime hq 2 (by decide) a w hw
      fun g hg => (eqw g).mpr (h g hg)
    have e := ha q (under_ne_of_liesOver S q p qp out)
    rw [ite_eq_left rfl] at e
    rw [e] at d
    norm_num at d
  let I := P.inertia Gal(L/F)
  have sub : I ≤ K.fixingSubgroup := fun g hg => hD (Ideal.inertia_le_stabilizer P hg)
  let e := K.fixingSubgroupEquiv
  have ce : Continuous e := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := e.symm.toEquiv) (continuous_restriction K)
  let v (g : I) := χ.val (e ⟨g.val, sub g.property⟩)
  have vt : v ⟨τ, hτ⟩ = 1 := by
    apply inertia_character_value p P odd prime lies ⟨τ, hτ⟩ mov
    · intro g h
      change χ.val (e (⟨g.val, sub g.property⟩ * ⟨h.val, sub h.property⟩)) = _
      rw [map_mul, χ.property.2.1]
    · have cv : Continuous v := (χ.property.1.comp ce).comp
        (continuous_subtype_val.subtype_mk fun g : I => sub g.property)
      exact (IsLocallyConstant.of_discrete (id : Binary → Binary)).comp_continuous cv
    obtain ⟨g, hg, ne⟩ := ram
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
    have hw' : W.IsPrime := pr.smul _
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
    have hi : g⁻¹ * u * g ∈ W.inertia Gal(L/F) := by
      unfold W
      rw [Ideal.inertia_smul]
      exact ⟨u, hu, by simp⟩
    have eq : s = q := by
      by_contra ne
      apply nz
      have o := ha s (under_ne_of_liesOver S s r hs nr)
      replace o := o.trans (ite_eq_right_iff.mpr fun h => absurd (HeightOneSpectrum.ext h) ne)
      have fz := unramified_square_root K L s W os hw' ⟨rfl⟩ a (by rw [o]; exact dvd_zero 2)
        w hw (e ⟨_, mem⟩) hi
      rw [ze _ mem, (eqw _).mp fz, zero_smul]
    have hqr : q.asIdeal.LiesOver r.asIdeal := eq ▸ hs
    exact ⟨HeightOneSpectrum.ext (hqr.over.trans qp.over.symm),
      eq ▸ (show W.LiesOver s.asIdeal from ⟨rfl⟩)⟩
  refine ⟨c, (IsLocallyConstant.iff_continuous c).mpr cc, mc, ?_, ?_, ?_⟩
  · have vanish (u) (hu : u ∈ I) (g) (ng : g ∉ K.fixingSubgroup)
        (mem : g⁻¹ * u * g ∈ K.fixingSubgroup) : z (g⁻¹ * u * g) = 0 := by
      by_contra nz
      exact ng (mem_fixingSubgroup_of_liesOver K P prime q hq hD g
        (support p odd out P prime lies u hu g mem nz).2)
    obtain ⟨b, hb⟩ := atH I sub vanish
    rw [hb _ hτ, unram _ hτ, sub_self, add_zero, ze _ (sub hτ)]
    exact (congrArg (fun x : Binary => x • t) vt).trans (one_smul _ _)
  · intro r hr nr ne Q pr over
    apply rest
    intro u hu g mem
    by_contra nz
    exact ne (support r hr nr Q pr over u hu g mem nz).1
  · intro V hV
    apply rest
    intro u hu g mem
    rw [ze _ mem, (eqw _).mp (hV w hw u hu g mem), zero_smul]

end B0198.Moment.Local
