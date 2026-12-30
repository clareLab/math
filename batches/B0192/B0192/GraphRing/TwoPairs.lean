module

public import B0192.GraphRing.FactorInclusion
public import B0192.GraphRing.FreeProduct
public import B0192.Tree.PermutationAction

@[expose] public section

namespace B0192

universe u

open Monoid.Coprod

variable {A B C : Type u} [Group A] [Group B] [Group C]

def fourSyllables (a c : A) (b d : B) : Monoid.Coprod A B :=
  inl a * inr b * (inl c * inr d)

theorem mem_normalClosure_of_inclusion {i : C →* A} (hi : Function.Injective i)
    (w x : Monoid.Coprod C B) (hf : HasFactorInjections (coprodMap i (MonoidHom.id B) w))
    (hx : coprodMap i (MonoidHom.id B) x ∈
      Subgroup.normalClosure {coprodMap i (MonoidHom.id B) w}) :
    x ∈ Subgroup.normalClosure {w} := by
  let f := coprodMap i (MonoidHom.id B)
  let q := relatorProjection (f w)
  have he : q (f w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hk : Subgroup.normalClosure {w} ≤ (q.comp f).ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr he)
  let p := QuotientGroup.lift _ (q.comp f) hk
  have hw : HasFactorInjections w := by
    constructor
    · intro a b hab
      apply hi
      apply hf.1
      exact congrArg p hab
    intro a b hab
    apply hf.2
    exact congrArg p hab
  obtain ⟨_, ⟨t, ht, hg⟩, _⟩ := hw.map_left i hi
  apply (QuotientGroup.eq_one_iff _).mp
  apply ht
  change t (relatorProjection w x) = t 1
  rw [hg, map_one]
  exact (QuotientGroup.eq_one_iff _).mpr hx

theorem mem_zpowers_of_cyclic_factor [IsCyclic A] (a c : A) (b d : B)
    (h : inl a * inr b ∈ Subgroup.normalClosure {fourSyllables a c b d}) :
    a ∈ Subgroup.zpowers (a * c) := by
  let _ : CommGroup A := IsCyclic.commGroup
  let p : Monoid.Coprod A B →* A := lift (MonoidHom.id A) 1
  have hp (x : A) (y : B) : p (inl x * inr y) = x := by simp [p]
  have he : Subgroup.normalClosure {fourSyllables a c b d} ≤
      (Subgroup.zpowers (a * c)).comap p := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change p (fourSyllables a c b d) ∈ Subgroup.zpowers (a * c)
    rw [fourSyllables, map_mul, hp, hp]
    exact Subgroup.mem_zpowers _
  have hh : p (inl a * inr b) ∈ Subgroup.zpowers (a * c) := he h
  rwa [hp] at hh

theorem not_mem_zpowers_consecutive (hA : IsLocallyIndicable A)
    {g : A} (hg : g ≠ 1) (m : ℤ) (hm : m ≠ 0) (hn : m + 1 ≠ 0) :
    g ^ m ∉ Subgroup.zpowers (g ^ m * g ^ (m + 1)) := by
  intro h
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← zpow_add, ← zpow_mul] at hk
  have he : Multiplicative.ofAdd ((m + (m + 1)) * k) = Multiplicative.ofAdd m :=
    injective_zpowersHom_of_locallyIndicable hA hg hk
  have he := Multiplicative.ofAdd.injective he
  have hle := Int.natAbs_le_of_dvd_ne_zero (show m + (m + 1) ∣ m from ⟨k, he.symm⟩) hm
  omega

end B0192
