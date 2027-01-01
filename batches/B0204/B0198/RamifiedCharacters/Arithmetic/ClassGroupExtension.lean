module

public import B0198.RamifiedCharacters.Arithmetic.ClassGroupPowers
public import B0198.RamifiedCharacters.Arithmetic.RestrictedKummer
public import B0198.RamifiedCharacters.Arithmetic.AbsoluteRestriction
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Homeomorph.Lemmas

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
  (K : IntermediateField F L) [NumberField K]
  (T : Finset (PrimeIdeal F)) (P : PrimeIdeal F → Ideal (𝓞 L))

omit [IsAlgClosure F L] in
theorem inertia_restriction [IsGalois F K]
    (over : ∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal)
    (unr : ∀ p : PrimeIdeal F, p ∉ T → ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal →
      q.asIdeal.inertia Gal(K/F) = ⊥) :
    absoluteInertia T P ⊆ (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) K).ker := by
  rintro g ⟨p, hp, hi⟩
  obtain ⟨prime, lies⟩ := over p
  let q : PrimeIdeal K := ⟨(P p).under (𝓞 K), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
  have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot (P p) q.asIdeal _
  have mem : AlgEquiv.restrictNormalHom K g ∈ q.asIdeal.inertia Gal(K/F) := by
    refine Ideal.mem_inertia.mpr fun x => ?_
    have he : algebraMap (𝓞 K) (𝓞 L) (AlgEquiv.restrictNormalHom K g • x) =
        g • algebraMap (𝓞 K) (𝓞 L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K g x.val)
    change _ ∈ (P p).under (𝓞 K)
    rw [Ideal.mem_under, map_sub, he]
    exact Ideal.mem_inertia.mp hi _
  rw [unr p hp q hq] at mem
  exact mem

set_option linter.concreteInstances false in
variable [TopologicalSpace Binary] [DiscreteTopology Binary] in
theorem square_class_character_injection
    (over : ∀ p, (P p).IsPrime ∧ (P p).LiesOver p.asIdeal)
    (odd : ∀ p, p ∉ T → (2 : 𝓞 F) ∉ p.asIdeal)
    (U : Finset (PrimeIdeal K))
    (above : ∀ p : PrimeIdeal F, p ∉ T → ∀ q : PrimeIdeal K, q.asIdeal.LiesOver p.asIdeal →
      q ∉ U) :
    Nonempty (powerClasses K 2 U ↪ binaryCharacters
      (Subtype.val ⁻¹' conjugates (absoluteInertia T P) : Set K.fixingSubgroup)) := by
  have : IsAlgClosure K L :=
    ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
  let H := binaryCharacters (Subtype.val ⁻¹' conjugates (absoluteInertia T P) :
    Set K.fixingSubgroup)
  obtain ⟨e, spec⟩ := quadratic_kummer K L (by norm_num)
  let c (a : powerClasses K 2 U) := e.symm a.val
  let r := K.fixingSubgroupEquiv
  have con : Continuous r := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := r.symm.toEquiv) (continuous_restriction K)
  have kill (a : powerClasses K 2 U) (g : K.fixingSubgroup)
      (hg : g.val ∈ conjugates (absoluteInertia T P)) : (c a).val (r g) = 0 := by
    obtain ⟨s, t, ⟨p, hp, hi⟩, he⟩ := hg
    obtain ⟨prime, lies⟩ := over p
    have hs := prime.smul s
    have ho : (s • P p).LiesOver p.asIdeal := by
      constructor
      ext x
      rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have fix : s⁻¹ • algebraMap (𝓞 F) (𝓞 L) x = algebraMap (𝓞 F) (𝓞 L) x :=
        RingOfIntegers.ext ((s⁻¹).commutes x.val)
      rw [fix]
      exact Ideal.mem_of_liesOver (P p) p.asIdeal x
    let q : PrimeIdeal K := ⟨(s • P p).under (𝓞 K), inferInstance,
      Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot _⟩
    have hq : q.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot (s • P p) q.asIdeal _
    have h2 := odd p hp
    rw [Ideal.mem_of_liesOver q.asIdeal p.asIdeal, map_ofNat] at h2
    have hin : g.val ∈ (s • P p).inertia Gal(L/F) := by
      rw [Ideal.inertia_smul]
      exact ⟨t, hi, he.symm⟩
    obtain ⟨x, hx, hv⟩ := a.property
    obtain ⟨z, hz, eq⟩ := (spec (c a) x).mp ((e.apply_symm_apply a.val).trans hx.symm)
    exact (eq (r g)).mp (unramified_square_root K L q (s • P p) h2 hs ⟨rfl⟩ x
      (by simpa using hv q (above p hp q hq)) z hz (r g) hin)
  let f (a : powerClasses K 2 U) : H :=
    ⟨fun g => (c a).val (r g), (c a).property.1.comp con,
      fun g h => by simp only [map_mul, (c a).property.2.1], kill a⟩
  refine ⟨⟨f, ?_⟩⟩
  intro a b h
  apply Subtype.ext
  apply e.symm.injective
  apply Subtype.ext
  funext g
  obtain ⟨t, rfl⟩ := r.surjective g
  exact congrFun (congrArg (fun z : H => z.val) h) t

theorem class_group_extension_bound : Statements.ClassGroupExtensionBound := by
  intro F L _ _ _ _ _ S T sub odd K _ _ hp unr U above G m N
  let : TopologicalSpace Binary := ⊥
  have : DiscreteTopology Binary := ⟨rfl⟩
  have pick (p : PrimeIdeal F) : ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver p.asIdeal := by
    obtain ⟨P, prime, lies⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 L)))
    exact ⟨P, prime, lies⟩
  choose P over using pick
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) K
  have hk : π.ker = K.fixingSubgroup := by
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
  have b := absolute_schreier_bound F L S T P sub over Gal(K/F) π hp
    (AlgEquiv.restrictNormalHom_surjective L) (InfiniteGalois.restrictNormalHom_continuous K)
    (inertia_restriction K T P over unr)
  rw [hk, IsGalois.card_aut_eq_finrank] at b
  obtain ⟨fin, bound⟩ := b
  obtain ⟨i⟩ := square_class_character_injection K T P over odd U above
  have : Finite (powerClasses K 2 U) := Finite.of_injective i i.injective
  let j (a : powerClasses K 2 ∅) : powerClasses K 2 U :=
    ⟨a.val, by
      obtain ⟨x, hx, hv⟩ := a.property
      exact ⟨x, hx, fun p _ => hv p (Finset.notMem_empty _)⟩⟩
  have inj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : powerClasses K 2 U => z.val) h)
  exact ⟨(class_group_power_bound K 2 (by decide)).trans (Nat.card_le_card_of_injective j inj),
    (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective i i.injective)).trans bound⟩

end B0198.RamifiedCharacters
