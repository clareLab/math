module

public import B0192.Tree.CyclicLength
public import B0192.Tree.FiniteAlphabet
public import B0192.Tree.PresentationIntersection
public import B0192.Tree.RelatorEquiv

public section

namespace B0192

open Monoid.Coprod
open FreeGroup (IsCyclicallyReduced)

universe u

variable {ι : Type u} [DecidableEq ι]

theorem freeOn_of_factor_injections
    (h : ∀ (A B : Type u) [Group A] [Group B] (w : Monoid.Coprod A B),
      IsLocallyIndicable A → IsLocallyIndicable B → IsMixed w → ¬ IsProperPower w →
      HasFactorInjections w)
    (w : FreeGroup ι) (hw : IsCyclicallyReduced w.toWord)
    (a : ι) (ha : ∃ t, (a, t) ∈ w.toWord) : FreeOn {w} {a}ᶜ := by
  have hn : w ≠ 1 := by
    obtain ⟨t, ht⟩ := ha
    intro he
    simp [he] at ht
  obtain ⟨v, n, _, _, hv, hp⟩ := exists_nonpower_root hn
  let A := letterSubgroup ({a} : Set ι)
  let B := letterSubgroup ({a} : Set ι)ᶜ
  obtain ⟨e, he, hf, _⟩ := (isAmalgam_letterSubgroup {a}).exists_coprod_equiv
  let u := e.symm v
  have heq : e u = v := e.apply_symm_apply _
  have hx (x : B) : omitGenerator a x.val = x.val := by
    apply eq_on_letters (S := ({a} : Set ι)ᶜ) (g := MonoidHom.id _) _ x.val x.2
    intro i hi
    rw [omitGenerator_of, ite_eq_right (show i ≠ a from hi)]
    rfl
  have hB (x : B) : ¬ IsConj u (inr x) := by
    intro hc
    have hh := e.toMonoidHom.map_isConj hc
    change IsConj (e u) (e _) at hh
    rw [heq, hf] at hh
    apply not_isConj_of_occurs hw a ha (hx (x ^ n))
    rw [hv]
    exact hh.pow n
  intro y hy ht
  have ht' : y ∈ Subgroup.normalClosure {v} := by
    refine Subgroup.normalClosure_le_normal (s := {w}) ?_ ht
    rw [Set.singleton_subset_iff, hv]
    exact Subgroup.pow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton v)) n
  by_cases hA : ∃ x : A, IsConj u (inl x)
  · obtain ⟨x, hc⟩ := hA
    have hh := e.toMonoidHom.map_isConj hc
    change IsConj (e u) (e _) at hh
    rw [heq, he] at hh
    rw [normalClosure_eq_of_isConj hh] at ht'
    have hm : A ≤ (omitGenerator a).ker := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, omitGenerator_of, ite_eq_left (show i = a from hi)]
    have he' : Subgroup.normalClosure {x.val} ≤ (omitGenerator a).ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr (hm x.2))
    exact (hx ⟨y, hy⟩).symm.trans (MonoidHom.mem_ker.mp (he' ht'))
  have hl := isHereditarilyHughesFreeEmbeddable_freeGroup ι
  have hi := (h A B u (hl A).1 (hl B).1 ⟨fun x hc => hA ⟨x, hc⟩, hB⟩ (by
    rintro ⟨z, m, hm, hz⟩
    exact hp (e z) m hm (by rw [← heq, hz, map_pow]))).2
  obtain ⟨d, _, hd, _⟩ := exists_equiv_relator e u
  let x : B := ⟨y, hy⟩
  have hz : relatorProjection u (inr x) = 1 := by
    apply d.injective
    rw [map_one, relatorProjection, hd, hf]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [heq]
    exact ht'
  have hi' : Function.Injective ((relatorProjection u).comp
      (inr : B →* Monoid.Coprod A B)) := hi
  have hx' : x = 1 := by
    apply hi'
    rw [map_one]
    exact hz
  exact congrArg Subtype.val hx'

end B0192
