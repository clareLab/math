module

public import B0193.Arithmetic.OrdinaryIntersection
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Abelianization.Defs

public section

namespace B0193

private theorem primary_quotient (p : ℕ) [hp : Fact p.Prime] {G D : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommGroup D] [Finite D]
    (S : Set G) (f : G →* D) (hf : Function.Surjective f) (ho : IsOpen (f.ker : Set G))
    (hs : S ⊆ f.ker) :
    let P := CommGroup.primaryComponent D p
    f.ker ≤ abelianProPKernel p S ↔
      ∃! e : G ⧸ abelianProPKernel p S ≃* P,
        ∀ g : G, f g ∈ P → (e (QuotientGroup.mk g)).val = f g := by
  intro P
  let N := abelianProPKernel p S
  let q := QuotientGroup.mk' N
  constructor
  · intro hn
    obtain ⟨a, m, hm, ha⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := D)).ne' p hp.out.ne_one
    have hc : m.Coprime p := (hp.out.coprime_iff_not_dvd.mpr hm).symm
    let u := (powMonoidHom (α := D) m).comp f
    have hu : f.ker ≤ u.ker := by
      intro g hg
      change f g ^ m = 1
      rw [MonoidHom.mem_ker.mp hg, one_pow]
    have hpow (x : D) : (x ^ m) ^ p ^ a = 1 := by
      rw [← pow_mul, mul_comm, ← ha, pow_card_eq_one']
    have hk : N ≤ u.ker := by
      intro x hx
      refine Subgroup.mem_iInf.mp hx ⟨u.ker, Subgroup.isOpen_mono hu ho,
        Group.Abelianization.commutator_le_ker u, fun _ h => hu (hs h), a, fun g => ?_⟩
      rw [MonoidHom.mem_ker, map_pow]
      exact hpow (f g)
    have hq : f.ker ≤ q.ker := by
      rw [QuotientGroup.ker_mk']
      exact hn
    let b := f.liftOfSurjective hf ⟨q, hq⟩
    have hb (g : G) : b (f g) = q g :=
      f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) ⟨q, hq⟩ g
    let c := b.comp P.subtype
    have hi : Function.Injective c := by
      apply (injective_iff_map_eq_one c).mpr
      rintro ⟨y, hy⟩ h
      obtain ⟨g, rfl⟩ := hf y
      change b (f g) = 1 at h
      rw [hb] at h
      have hgm : f g ^ m = 1 := MonoidHom.mem_ker.mp (hk ((QuotientGroup.eq_one_iff g).mp h))
      obtain ⟨n, he⟩ := CommGroup.mem_primaryComponent.mp hy
      obtain ⟨k, hkg⟩ := exists_pow_eq_self_of_coprime
        ((hc.pow_right n).coprime_dvd_right (orderOf_dvd_of_pow_eq_one he))
      exact Subtype.ext (hkg.symm.trans (by rw [hgm, one_pow]; rfl))
    obtain ⟨n, he⟩ := (abelian_pro_p_quotient p G S).2.2.2.2 N
      (Subgroup.isOpen_mono hn ho) (Set.Subset.refl _)
    have hj : Function.Surjective c := by
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
      have hg : (q g) ^ p ^ n = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (he g)
      obtain ⟨k, hkg⟩ := exists_pow_eq_self_of_coprime
        ((hc.pow_right n).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hg))
      have ht : f g ^ m ∈ P := CommGroup.mem_primaryComponent.mpr ⟨a, hpow _⟩
      refine ⟨⟨(f g ^ m) ^ k, P.pow_mem ht k⟩, ?_⟩
      change b ((f g ^ m) ^ k) = q g
      rw [map_pow, map_pow, hb, hkg]
    let e := MulEquiv.ofBijective c ⟨hi, hj⟩
    refine ⟨e.symm, ?_, ?_⟩
    · intro g hg
      have h : e.symm (q g) = ⟨f g, hg⟩ := e.symm_apply_eq.mpr (hb g).symm
      exact congrArg Subtype.val h
    · intro d hd
      apply MulEquiv.ext
      intro x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      obtain ⟨g, hg⟩ := hf y.val
      have hy : e y = q g := by
        change b y.val = _
        rw [← hg, hb]
      rw [hy]
      exact Subtype.ext ((hd g (hg.symm ▸ y.property)).trans hg)
  · rintro ⟨e, he, _⟩ g hg
    have h : f g = 1 := MonoidHom.mem_ker.mp hg
    apply (QuotientGroup.eq_one_iff g).mp
    apply e.injective
    rw [map_one]
    exact Subtype.ext ((he g (by rw [h]; exact P.one_mem)).trans h)

theorem ordinary_primary_component : Statements.OrdinaryPrimaryComponent := by
  intro p hp K Ω _ _ _ _ _ E _ _ _ hr G D f P
  let : CommGroup D :=
    { (inferInstance : Group D) with mul_comm := isMulCommutative_iff.mp inferInstance }
  have hf : Function.Surjective f := AlgEquiv.restrictNormalHom_surjective Ω
  have hk : f.ker = E.fixingSubgroup := E.restrictNormalHom_ker
  have ho : IsOpen (f.ker : Set G) := hk.symm ▸ E.fixingSubgroup_isOpen
  have hs : ordinaryRelations K Ω ⊆ f.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply hr
    rw [← (ordinary_relations_restriction K Ω E).2]
    exact ⟨g, hg, rfl⟩
  refine Iff.trans ?_ (primary_quotient p _ f hf ho hs)
  rw [hk, ordinary_intersection p K Ω]
  constructor
  · intro h
    exact le_iInf fun i => IntermediateField.fixingSubgroup_le (h i.val i.property)
  · intro h L hL
    have hle : E.fixingSubgroup ≤ L.fixingSubgroup :=
      fun _ hx => Subgroup.mem_iInf.mp (h hx) ⟨L, hL⟩
    exact (InfiniteGalois.fixedField_fixingSubgroup E) ▸
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ L).mpr hle

end B0193
