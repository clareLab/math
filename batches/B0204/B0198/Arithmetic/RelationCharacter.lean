module

public import B0198.Arithmetic.NormRelationRestriction

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {a : Kˣ} {S T : Finset (PrimeIdeal K)} {V : Finset (Place K)}

noncomputable def relationCharacter (a : Kˣ) (V : Finset (Place K)) :
    Kˣ →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (∑ v ∈ V, hilbertSymbol a x v)
  map_one' := by
    simp [hilbertSymbol, localNorm_one]
  map_mul' x y := by simp [hilbertSymbol_mul, sum_add_distrib]

noncomputable def rayKernel (S : Finset (PrimeIdeal K)) : Subgroup Kˣ :=
  (localSquareClasses S).ker ⊔ sUnits S

theorem normRelation.ker (h : normRelation a S V) :
    rayKernel S ≤ (relationCharacter a V).ker := by
  refine sup_le ?_ ?_
  · intro x hx
    have hu := (localNormSubgroup_mem a S x).mp (localSquareClasses_ker a S hx)
    exact congrArg Multiplicative.ofAdd (sum_eq_zero fun v hv => hu v (h.1 hv))
  · intro x hx
    exact congrArg Multiplicative.ofAdd (h.2.2 x ((mem_sUnits S x).mp hx))

theorem normRelation.nontrivial (h : normRelation a S V) : relationCharacter a V ≠ 1 := by
  intro e
  obtain ⟨p, hp⟩ := h.2.1
  obtain ⟨b, hb⟩ := hilbertSymbol_single a S p
  have he := hilbertSymbol_subset a S h.1 b p hb
  rw [ite_eq_left hp] at he
  exact one_ne_zero (he.symm.trans (congrArg Multiplicative.toAdd (DFunLike.congr_fun e b)))

theorem exists_localCharacter (hc : outsidePrincipal S)
    {f : Kˣ →* Multiplicative (ZMod 2)} (hf : rayKernel S ≤ f.ker) :
    ∃ χ : LocalCharacter S, ∀ b : Kˣ,
      χ (localQuotient S (QuotientGroup.mk b)) = f b := by
  let g := (cosetHom (localUnits S)).comp (localSquareClasses S)
  have hg : Function.Surjective g :=
    (cosetHom_surjective _).comp (localSquareClasses_surjective S)
  have hk : g.ker ≤ f.ker := by
    intro x hx
    apply hf
    have ht : localSquareClasses S x ∈ localUnits S :=
      (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨u, hu⟩ := (mem_localUnits hc _).mp ht
    change localSquareClasses S u.val = _ at hu
    apply Subgroup.mem_sup.mpr
    refine ⟨x / u.val, ?_, u.val, u.property, div_mul_cancel _ _⟩
    rw [MonoidHom.mem_ker, map_div, hu]
    exact div_self' (localSquareClasses S x)
  refine ⟨g.liftOfSurjective hg ⟨f, hk⟩, fun x => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem exists_relation_ray (hc : outsidePrincipal S) (h : normRelation a S V) :
    ∃ χ : RayCharacter K, χ.Nonprincipal ∧ χ.Quadratic ∧
      ∀ p : PrimeIdeal K, χ.value p.asIdeal = -1 → p ∉ S ∧
        ∀ x : Kˣ, (∀ q : PrimeIdeal K, q ∉ S → ord q x = if q = p then 1 else 0) →
          relationCharacter a V x ≠ 1 := by
  obtain ⟨χ, he⟩ := exists_localCharacter hc h.ker
  have hn : χ ≠ 1 := by
    intro e
    apply h.nontrivial
    exact MonoidHom.ext fun x => by rw [← he, e]; rfl
  refine ⟨localCharacterRay hc χ, localCharacterRay_nonprincipal hc χ hn,
    localCharacterRay_quadratic hc χ, ?_⟩
  intro p hp
  let I := supportIdeal ({p} : Finset (PrimeIdeal K))
  have hi : I.val = p.asIdeal := by simp [I, supportIdeal]
  rw [← hi] at hp
  have hm : IsCoprime I.val (rayModulus S) := by
    by_contra ht
    rw [(localCharacterRay hc χ).vanishes I ht] at hp
    norm_num at hp
  refine ⟨?_, fun x hx hx' => ?_⟩
  · intro ht
    rw [hi] at hm
    exact p.prime.not_isUnit (hm.isUnit_of_dvd
      ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans (dvd_prod_of_mem _ ht)))
  · have hu : rayLocalization hc I = localQuotient S (QuotientGroup.mk x) := by
      apply localQuotient_of_generator hc I x
      intro q hq
      rw [hx q hq, hi, prime_multiplicity]
      split <;> simp
    rw [localCharacterRay_value hc χ I hm, hu, he, hx'] at hp
    norm_num [signValue] at hp

end B0198.Arithmetic
