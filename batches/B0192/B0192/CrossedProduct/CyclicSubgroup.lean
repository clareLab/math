module

public import B0192.CrossedProduct.RankTwist
public import B0192.Hughes.CyclicQuotient
public import B0192.LocallyIndicable.Basic

@[expose] public section

namespace B0192

theorem kernelSubgroup_eq_bot_of_isCyclic {G : Type*} [Group G] {P : Subgroup G}
    [IsCyclic P] {β : P →* Multiplicative ℤ} (hb : Function.Surjective β) :
    kernelSubgroup β = ⊥ := by
  obtain ⟨x, hx⟩ := exists_zpow_surjective P
  have hn : (β x).toAdd ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := hb (Multiplicative.ofAdd 1)
    obtain ⟨m, rfl⟩ := hx y
    have hh := congrArg Multiplicative.toAdd hy
    rw [map_zpow, toAdd_zpow, hz, smul_zero, toAdd_ofAdd] at hh
    exact zero_ne_one hh
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨m, rfl⟩ := hx y
  have hh := congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp hy)
  rw [map_zpow, toAdd_zpow, smul_eq_mul, toAdd_one] at hh
  change P.subtype (x ^ m) ∈ ⊥
  rw [(mul_eq_zero.mp hh).resolve_right hn, zpow_zero, map_one]
  exact Subgroup.one_mem _

namespace CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {L : Subgroup G} {D : DivRep (X.sub L)}

theorem unitClosure_bot_le :
    unitClosure (X.degree L) (X.unitHom D) ⊥ ≤ (D.map.comp (X.restrictCoeff L)).fieldRange := by
  refine Subfield.closure_le.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  exact RingHom.mem_fieldRange.mpr ⟨_, (X.unitHom_eq_scalar D ⟨u, hu⟩).symm⟩

theorem exists_fg_unitClosure {M : Subgroup L} {κ : Type*} [Fintype κ]
    (v : κ → unitClosure (X.degree L) (X.unitHom D) M) :
    ∃ P : Subgroup L, P ≤ M ∧ P.FG ∧
      ∀ a, (v a).val ∈ unitClosure (X.degree L) (X.unitHom D) P := by
  have hm := Subgroup.map_subtype_le M
  have he := X.unitClosure_eq_coefficientField D hm
  rw [show (M.map L.subtype).subgroupOf L = M from
    Subgroup.comap_map_eq_self_of_injective L.subtype_injective _] at he
  let c (a) : X.coefficientField D (M.map L.subtype) := ⟨(v a).val, he.le (v a).2⟩
  obtain ⟨B, hb, hf, hh⟩ := X.exists_fg_coefficients D hm c Finset.univ
  have hl := hb.trans hm
  have hg : (B.subgroupOf L).FG := by
    have := hf
    exact IsMulFG.of_surjective (Subgroup.subgroupOfEquivOfLe hl).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hl).symm.surjective
  refine ⟨B.subgroupOf L, ?_, hg, fun a => ?_⟩
  · intro x hx
    obtain ⟨y, hy, heq⟩ := hb (Subgroup.mem_subgroupOf.mp hx)
    exact (show y = x from Subtype.ext heq) ▸ hy
  rw [X.unitClosure_eq_coefficientField D hl]
  exact hh a (Finset.mem_univ _)

theorem exists_skewLaurentPolynomial_of_isCyclic (hd : X.IsHughesFree L D)
    {M P : Subgroup L} (hp : P ≤ M) (hf : P.FG) [IsCyclic P] (hn : P ≠ ⊥) :
    ∃ (E : Type u) (_ : DivisionRing E) (σ : RingAut E)
      (f : SkewLaurentPolynomial E σ →+* D.D), Function.Injective f ∧
      Set.range f ⊆ Set.range (X.subgroupMap D M) ∧
      unitClosure (X.degree L) (X.unitHom D) P ≤ Subfield.closure (Set.range f) := by
  obtain ⟨β, hb⟩ := hd.1 P hn hf
  obtain ⟨x, hx⟩ := hb (Multiplicative.ofAdd 1)
  obtain ⟨t, ht⟩ := X.degree_surjective L x
  have ht' : X.degree L t ∈ P := ht.symm ▸ x.2
  have hi := X.isFinitelyPowerIndependent_of_isHughesFree hd P hn hf β hb
  obtain ⟨σ, f, hinj, he, hc⟩ := hi.exists_laurentPolynomial ht'
    ((congrArg β (show (⟨X.degree L t, ht'⟩ : P) = x from Subtype.ext ht)).trans hx)
  refine ⟨_, _, σ, f, hinj, ?_, hc⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨s, hs⟩ := X.exists_subgroupMap_preimage D M
  refine SkewLaurentPolynomial.induction (P := fun p => f p ∈ Set.range (X.subgroupMap D M))
    p ?_ ?_ ?_
  · exact ⟨0, by rw [map_zero, map_zero]⟩
  · intro a j
    have h : a.val ∈ unitClosure (X.degree L) (X.unitHom D) ⊥ := by
      rw [← kernelSubgroup_eq_bot_of_isCyclic hb]
      exact a.2
    obtain ⟨k, hk⟩ := RingHom.mem_fieldRange.mp (unitClosure_bot_le h)
    have htj : X.degree L (t ^ j) ∈ M := by rw [map_zpow]; exact M.zpow_mem (hp ht') _
    refine ⟨X.restrictCoeff _ k * s (t ^ j), ?_⟩
    rw [map_mul, he, hs _ htj]
    exact congrArg (· * _) hk
  · rintro a b ⟨r, hr⟩ ⟨t, ht⟩
    exact ⟨r + t, by rw [map_add, hr, ht, map_add]⟩

end CrossedProduct

end B0192
